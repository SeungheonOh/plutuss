;;; Cardano text-envelope -> decoded Flat UPLC helpers for the experiment.
(library (cip143 artifact)
  (export text-envelope-flat text-envelope-program)
  (import (chezscheme) (plutuss))

  (define (read-text path)
    (call-with-input-file path get-string-all))

  (define (string-index-from text needle start)
    (let ((limit (- (string-length text) (string-length needle))))
      (let loop ((index start))
        (cond
         ((> index limit) #f)
         ((string=? needle
                    (substring text index (+ index (string-length needle))))
          index)
         (else (loop (+ index 1)))))))

  (define (text-envelope-cbor path)
    (let* ((text (read-text path))
           (marker-index (string-index-from text "\"cborHex\"" 0))
           (colon-index
            (and marker-index (string-index-from text ":" marker-index)))
           (open-index
            (and colon-index (string-index-from text "\"" colon-index)))
           (close-index
            (and open-index
                 (string-index-from text "\"" (+ open-index 1)))))
      (unless (and open-index close-index)
        (error 'text-envelope-cbor "missing cborHex string" path))
      (hex->bytevector (substring text (+ open-index 1) close-index))))

  (define (text-envelope-flat path)
    ;; Applied and unapplied repository artifacts use different numbers of
    ;; CBOR byte-string wrappers.  Peel until the Flat version prefix.
    (let loop ((bytes (text-envelope-cbor path)))
      (if (and (> (bytevector-length bytes) 0)
               (= (bitwise-arithmetic-shift-right
                   (bytevector-u8-ref bytes 0) 5)
                  2))
          (let ((decoded (cbor-decode bytes)))
            (unless (and (pair? decoded) (eq? (car decoded) 'B)
                         (pair? (cdr decoded))
                         (bytevector? (cadr decoded)))
              (error 'text-envelope-flat
                     "invalid CBOR byte-string wrapper" path))
            (loop (cadr decoded)))
          bytes)))

  (define (text-envelope-program path)
    (call-with-values
     (lambda () (flat-decode-program (text-envelope-flat path)))
     (lambda (version term) (cons version term)))))
