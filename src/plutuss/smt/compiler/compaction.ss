;;; Outcome compaction at symbolic CEK join points.
;;;
;;; This is the executable port of Moist.SMT.UPLC.Compaction.  It merges only
;;; first-order values with the same native SMT representation; closures,
;;; delays, partial builtins, pairs, and constructors remain separate.
(library (plutuss smt compiler compaction)
  (export compact-symbolic-outcomes)
  (import (chezscheme)
          (plutuss smt syntax)
          (plutuss smt compiler value))

  (define compact-kinds
    '(integer bool unit bytes string data constant-list data-list
      pair-data-list array value dynamic))

  (define (compact-kind value)
    (case (sym-value-tag value)
      ((dynamic) 'dynamic)
      ((constant)
       (case (sym-constant-tag (vector-ref value 1))
         ((integer) 'integer)
         ((bool) 'bool)
         ((unit) 'unit)
         ((bytes) 'bytes)
         ((string) 'string)
         ((data) 'data)
         ((constant-list) 'constant-list)
         ((data-list) 'data-list)
         ((pair-data-list) 'pair-data-list)
         ((array) 'array)
         ((value) 'value)
         (else #f)))
      (else #f)))

  (define (encode-kind kind value)
    (and (eq? (compact-kind value) kind)
         (case kind
           ((dynamic) (vector-ref value 1))
           ((unit) smt-true)
           (else (vector-ref (vector-ref value 1) 1)))))

  (define (decode-kind kind expression builtin-type)
    (case kind
      ((integer) (sym-value-constant (sym-constant-integer expression)))
      ((bool) (sym-value-constant (sym-constant-bool expression)))
      ((unit) (sym-value-constant sym-constant-unit))
      ((bytes) (sym-value-constant (sym-constant-bytes expression)))
      ((string) (sym-value-constant (sym-constant-string expression)))
      ((data) (sym-value-constant (sym-constant-data expression)))
      ((constant-list)
       (sym-value-constant
        (sym-constant-list expression length-unknown builtin-type)))
      ((data-list)
       (sym-value-constant (sym-constant-data-list expression)))
      ((pair-data-list)
       (sym-value-constant (sym-constant-pair-data-list expression)))
      ((array)
       (sym-value-constant (sym-constant-array expression builtin-type)))
      ((value) (sym-value-constant (sym-constant-value expression)))
      ((dynamic) (sym-value-dynamic expression builtin-type))
      (else
       (assertion-violation 'decode-kind "unknown compact kind" kind))))

  (define (encoded-successes kind outcomes)
    (let loop ((remaining outcomes) (result '()))
      (if (null? remaining)
          (reverse result)
          (let ((outcome (car remaining)))
            (if (eq? (outcome-tag outcome) 'ok)
                (let ((encoded (encode-kind kind (outcome-value outcome))))
                  (loop (cdr remaining)
                        (if encoded
                            (cons (cons (outcome-path outcome) encoded) result)
                            result)))
                (loop (cdr remaining) result))))))

  (define (merge-encoded-successes successes)
    (if (null? successes)
        #f
        (let ((rest (merge-encoded-successes (cdr successes)))
              (path (caar successes))
              (value (cdar successes)))
          (if (not rest)
              (cons path value)
              (let ((rest-path (car rest)) (rest-value (cdr rest)))
                (cons (smt-smart-or path rest-path)
                      (smt-smart-ite path value rest-value)))))))

  ;; (path value hint)
  (define (compact-builtin-type kind value)
    (case kind
      ((constant-list) (vector-ref (vector-ref value 1) 3))
      ((array) (vector-ref (vector-ref value 1) 2))
      ((dynamic) (symbolic-value-builtin-type value))
      (else #f)))

  (define (typed-success-types kind outcomes)
    (let loop ((remaining outcomes) (result '()))
      (if (null? remaining)
          (reverse result)
          (let ((outcome (car remaining)))
            (if (and (eq? (outcome-tag outcome) 'ok)
                     (eq? (compact-kind (outcome-value outcome)) kind))
                (let ((type
                       (compact-builtin-type kind (outcome-value outcome))))
                  (loop (cdr remaining)
                        (if (member type result) result (cons type result))))
                (loop (cdr remaining) result))))))

  (define (encoded-successes-of-type kind builtin-type outcomes)
    (let loop ((remaining outcomes) (result '()))
      (if (null? remaining)
          (reverse result)
          (let ((outcome (car remaining)))
            (if (and
                 (eq? (outcome-tag outcome) 'ok)
                 (eq? (compact-kind (outcome-value outcome)) kind)
                 (equal?
                  (compact-builtin-type kind (outcome-value outcome))
                  builtin-type))
                (let ((encoded
                       (encode-kind kind (outcome-value outcome))))
                  (loop (cdr remaining)
                        (if encoded
                            (cons (cons (outcome-path outcome) encoded)
                                  result)
                            result)))
                (loop (cdr remaining) result))))))

  (define (encoded-constant-list-successes outcomes builtin-type)
    (let loop ((remaining outcomes) (result '()))
      (if (null? remaining)
          (reverse result)
          (let ((outcome (car remaining)))
            (if (and (eq? (outcome-tag outcome) 'ok)
                     (eq? (compact-kind (outcome-value outcome))
                          'constant-list)
                     (equal?
                      (compact-builtin-type
                       'constant-list (outcome-value outcome))
                      builtin-type))
                (let ((constant (vector-ref (outcome-value outcome) 1)))
                  (loop (cdr remaining)
                        (cons (vector (outcome-path outcome)
                                      (vector-ref constant 1)
                                      (vector-ref constant 2))
                              result)))
                (loop (cdr remaining) result))))))

  (define (join-hints condition yes no)
    (if (and (eq? (length-hint-tag yes) 'exact)
             (eq? (length-hint-tag no) 'exact)
             (= (length-hint-value yes) (length-hint-value no)))
        (length-exact (length-hint-value yes))
        length-unknown))

  (define (merge-constant-list-successes successes)
    (if (null? successes)
        #f
        (let* ((current (car successes))
               (rest (merge-constant-list-successes (cdr successes))))
          (if (not rest)
              current
              (let ((path (vector-ref current 0))
                    (value (vector-ref current 1))
                    (hint (vector-ref current 2))
                    (rest-path (vector-ref rest 0))
                    (rest-value (vector-ref rest 1))
                    (rest-hint (vector-ref rest 2)))
                (if (or (eq? value rest-value)
                        (smt-same-atom? value rest-value))
                    (vector (smt-smart-or path rest-path)
                            value hint)
                    (vector (smt-smart-or path rest-path)
                            (smt-ite path value rest-value)
                            (join-hints path hint rest-hint))))))))

  (define (merged-typed-kind-outcomes kind outcomes)
    (append-map
     (lambda (builtin-type)
       (let ((merged
              (merge-encoded-successes
               (encoded-successes-of-type kind builtin-type outcomes))))
         (if merged
             (list
              (outcome-ok
               (car merged)
               (decode-kind kind (cdr merged) builtin-type)))
             '())))
     (typed-success-types kind outcomes)))

  (define (merged-kind-outcome kind outcomes)
    (cond
     ((eq? kind 'constant-list)
      (append-map
       (lambda (builtin-type)
         (let ((merged
                (merge-constant-list-successes
                 (encoded-constant-list-successes
                  outcomes builtin-type))))
           (if merged
               (list
                (outcome-ok
                 (vector-ref merged 0)
                 (sym-value-constant
                  (sym-constant-list
                   (vector-ref merged 1) (vector-ref merged 2)
                   builtin-type))))
               '())))
       (typed-success-types kind outcomes)))
     ((memq kind '(array dynamic))
      (merged-typed-kind-outcomes kind outcomes))
     (else
      (let ((merged
             (merge-encoded-successes
              (encoded-successes kind outcomes))))
        (if merged
            (list (outcome-ok (car merged)
                              (decode-kind kind (cdr merged) #f)))
            '())))))

  (define (append-map procedure values)
    (if (null? values) '()
        (append (procedure (car values))
                (append-map procedure (cdr values)))))

  (define (non-encoded-successes outcomes)
    (let loop ((remaining outcomes) (result '()))
      (if (null? remaining)
          (reverse result)
          (let ((outcome (car remaining)))
            (loop
             (cdr remaining)
             (if (and (eq? (outcome-tag outcome) 'ok)
                      (not (compact-kind (outcome-value outcome))))
                 (cons outcome result)
                 result))))))

  (define (paths-with-tag tag outcomes)
    (let loop ((remaining outcomes) (result '()))
      (if (null? remaining)
          (reverse result)
          (let ((outcome (car remaining)))
            (loop (cdr remaining)
                  (if (eq? (outcome-tag outcome) tag)
                      (cons (outcome-path outcome) result)
                      result))))))

  (define (merged-error-outcome outcomes)
    (let ((paths (paths-with-tag 'error outcomes)))
      (if (null? paths) '() (list (outcome-error (smt-any paths))))))

  (define (merged-timeout-outcome outcomes)
    (let ((paths (paths-with-tag 'timeout outcomes)))
      (if (null? paths) '() (list (outcome-timeout (smt-any paths))))))

  (define (prune-false-outcomes outcomes)
    (filter (lambda (outcome) (not (smt-false? (outcome-path outcome))))
            outcomes))

  (define (compact-symbolic-outcomes outcomes)
    (let ((live (prune-false-outcomes outcomes)))
      (append
       (append-map (lambda (kind) (merged-kind-outcome kind live))
                   compact-kinds)
       (non-encoded-successes live)
       (merged-error-outcome live)
       (merged-timeout-outcome live)))))
