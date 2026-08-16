;;; Demand-selected structural SMT-LIB prelude.
;;;
;;; Prelude commands are Scheme S-expressions from
;;; (plutuss smt compiler prelude-forms).  This module never parses or stores
;;; SMT-LIB source text.  It ports Moist.SMT.UPLC.Prelude's named section
;;; order and conservative 100000-node dependency scan.
(library (plutuss smt compiler prelude)
  (export
   compiler-prelude-section-order
   compiler-prelude-section-forms compiler-prelude-section-commands
   compiler-core-prelude-forms compiler-core-prelude-commands
   compiler-full-prelude-forms compiler-full-prelude-commands
   compiler-prelude-needs
   compiler-prelude-forms-for-assertions
   compiler-prelude-commands-for-assertions)
  (import (chezscheme)
          (plutuss smt syntax)
          (plutuss smt compiler prelude-forms))

  ;;; ---- Named structural sections --------------------------------------

  (define private-compiler-prelude-section-order
    '(bytes-core
      string-core
      datatype-core
      crypto-defaults
      integer-division-support
      bytes-validation
      string-validation
      data-validation
      data-bounds
      integer-division-body
      bytes-ordering
      list
      utf8
      advanced-bytes
      exp-mod
      value
      native-recursion))

  (define private-compiler-prelude-forms
    (fresh-compiler-prelude-forms))

  (define (copy-prelude-datum datum)
    (cond
     ((pair? datum)
      (cons (copy-prelude-datum (car datum))
            (copy-prelude-datum (cdr datum))))
     ((vector? datum)
      (list->vector (map copy-prelude-datum (vector->list datum))))
     ((bytevector? datum)
      (let* ((length (bytevector-length datum))
             (copy (make-bytevector length)))
        (bytevector-copy! datum 0 copy 0 length)
        copy))
     ((string? datum) (string-copy datum))
     (else datum)))

  (define (fresh-section-order)
    (append private-compiler-prelude-section-order '()))
  (define-syntax compiler-prelude-section-order
    (identifier-syntax (fresh-section-order)))

  ;; The keys are exported identifiers of structural commands, not offsets
  ;; into a text blob.  Reordering a command therefore cannot silently move it
  ;; to another dependency family.  New commands fail closed below until they
  ;; are deliberately classified.
  (define section-command-keys
    '((bytes-core Bytes)
      (string-core UString)
      (datatype-core G1 G2 MlResult datatype-declaration)
      (crypto-defaults g1_default g2_default ml_default)
      (integer-division-support same_sign abs_int)
      (bytes-validation
       bytes_valid_at bytes_valid bytes_valid_bounded_at bytes_valid_bounded)
      (string-validation unicode_scalar ustring_valid_at ustring_valid)
      (data-validation data-validation-group)
      (data-bounds data-bounds-group)
      (integer-division-body uplc_tdiv uplc_tmod uplc_div uplc_mod)
      (bytes-ordering bytes_lt_at bytes_lt bytes_le)
      (value
       value_qty_valid value_token_map_valid value_outer_map_valid
       value_data_valid value_token_union_defined value_outer_union_defined
       value_token_union value_outer_union value_union_data
       value_token_nonnegative value_outer_nonnegative value_token_lookup
       value_outer_lookup value_token_contains value_outer_contains
       value_contains_data value_token_put value_outer_put value_insert_data)
      (list vlist_length dlist_length vlist_drop dlist_drop vlist_index
       dplist_length dplist_drop vlist_pair_data vlist_to_dplist)
      (utf8
       utf8_cont valid_utf8_at valid_utf8 utf8_encode_scalar
       uplc_encodeUtf8_at uplc_encodeUtf8 utf8_decode_scalar utf8_width
       uplc_decodeUtf8_at uplc_decodeUtf8)
      (advanced-bytes
       uplc_pow_nat uplc_pow2 uplc_byte_bit uplc_byte_and uplc_byte_or
       uplc_byte_xor uplc_byte_binop uplc_bitwise_go uplc_bitwise
       uplc_andByteString uplc_orByteString uplc_xorByteString
       uplc_complement_go uplc_complementByteString uplc_readBit
       uplc_readBit_defined uplc_set_bit uplc_writeBits_defined_go
       uplc_writeBits_go uplc_writeBits_defined uplc_writeBits
       uplc_replicateByte uplc_replicateByte_defined
       uplc_bytes_to_int_be_go uplc_bytes_to_int_le_go
       uplc_byteStringToInteger uplc_nat_byte_length uplc_int_fixed_be_go
       uplc_reverse_go uplc_integerToByteString_defined
       uplc_integerToByteString uplc_shiftByteString uplc_rotateByteString
       uplc_popcount_byte uplc_countSetBits_go uplc_countSetBits
       uplc_findFirstSetBit_go uplc_findFirstSetBit)
      (exp-mod
       uplc_gcd uplc_inverse_coeff_go uplc_normalize_mod uplc_mod_inverse
       uplc_mod_pow_go uplc_mod_pow uplc_expModInteger_defined
       uplc_expModInteger)
      (native-recursion
       native-recursion-datatype native_fuel_vlist native_fuel_dlist
       native_fuel_dplist)))

  (define (prelude-form-key form)
    (unless (and (list? form) (pair? form) (symbol? (car form)))
      (assertion-violation 'prelude-form-key
                           "malformed structural prelude command" form))
    (case (car form)
      ((declare-datatypes)
       (if (and (pair? (cdr form))
                (equal? (cadr form)
                        '((NativeRecResult 0) (NativeFuel 0))))
           'native-recursion-datatype
           'datatype-declaration))
      ((define-funs-rec)
       (let ((first-name
              (and (pair? (cdr form))
                   (pair? (cadr form))
                   (pair? (caadr form))
                   (caaadr form))))
         (case first-name
           ((data_valid) 'data-validation-group)
           ((data_bounded) 'data-bounds-group)
           (else
            (assertion-violation
             'prelude-form-key
             "unreviewed mutually recursive prelude group" form)))))
      ((define-sort declare-sort declare-const define-fun define-fun-rec)
       (unless (and (pair? (cdr form)) (symbol? (cadr form)))
         (assertion-violation 'prelude-form-key
                              "prelude command has no symbolic name" form))
       (cadr form))
      (else
       (assertion-violation 'prelude-form-key
                            "unreviewed prelude command kind" form))))

  (define (section-for-key key)
    (let loop ((sections section-command-keys) (found #f))
      (if (null? sections)
          found
          (let* ((entry (car sections))
                 (present? (memq key (cdr entry))))
            (when (and present? found)
              (assertion-violation 'section-for-key
                                   "prelude command belongs to two sections"
                                   key found (car entry)))
            (loop (cdr sections) (if present? (car entry) found))))))

  (define (section-for-form form)
    (let* ((key (prelude-form-key form))
           (section (section-for-key key)))
      (unless section
        (assertion-violation 'section-for-form
                             "unclassified prelude command" key form))
      section))

  (define (validate-section-manifest!)
    ;; Every manifest key must name exactly one actual command.  Together with
    ;; section-for-form's fail-closed check this establishes a bijection.
    (for-each
     (lambda (entry)
       (for-each
        (lambda (key)
          (let ((count
                 (length
                  (filter (lambda (form)
                            (eq? (prelude-form-key form) key))
                          private-compiler-prelude-forms))))
            (unless (= count 1)
              (assertion-violation 'validate-section-manifest!
                                   "manifest key must identify one command"
                                   key count))))
        (cdr entry)))
     section-command-keys)
    (for-each section-for-form private-compiler-prelude-forms))

  (define section-manifest-validated
    (begin (validate-section-manifest!) #t))

  (define (known-section? section)
    (and (memq section private-compiler-prelude-section-order) #t))

  (define (private-prelude-section-forms section)
    (filter (lambda (form) (eq? (section-for-form form) section))
            private-compiler-prelude-forms))

  (define (compiler-prelude-section-forms section)
    (unless (known-section? section)
      (assertion-violation 'compiler-prelude-section-forms
                           "unknown prelude section" section))
    (copy-prelude-datum (private-prelude-section-forms section)))

  (define (compiler-prelude-section-commands section)
    (map smt-form (compiler-prelude-section-forms section)))

  (define private-compiler-core-prelude-forms
    (append (private-prelude-section-forms 'bytes-core)
            (private-prelude-section-forms 'string-core)
            (private-prelude-section-forms 'datatype-core)
            (private-prelude-section-forms 'crypto-defaults)))

  (define (fresh-core-prelude-forms)
    (copy-prelude-datum private-compiler-core-prelude-forms))
  (define (fresh-core-prelude-commands)
    (map smt-form (fresh-core-prelude-forms)))
  (define (private-ordered-prelude-forms)
    (fold-left
     (lambda (forms section)
       (append forms (private-prelude-section-forms section)))
     '() private-compiler-prelude-section-order))
  (define (fresh-full-prelude-forms)
    (copy-prelude-datum (private-ordered-prelude-forms)))
  (define (fresh-full-prelude-commands)
    (map smt-form (fresh-full-prelude-forms)))

  (define-syntax compiler-core-prelude-forms
    (identifier-syntax (fresh-core-prelude-forms)))
  (define-syntax compiler-core-prelude-commands
    (identifier-syntax (fresh-core-prelude-commands)))
  (define-syntax compiler-full-prelude-forms
    (identifier-syntax (fresh-full-prelude-forms)))
  (define-syntax compiler-full-prelude-commands
    (identifier-syntax (fresh-full-prelude-commands)))

  ;;; ---- Demand analysis -------------------------------------------------

  (define bytes-validation-names
    '("bytes_valid_at" "bytes_valid"
      "bytes_valid_bounded_at" "bytes_valid_bounded"))

  (define string-validation-names
    '("unicode_scalar" "ustring_valid_at" "ustring_valid"))

  (define data-validation-names
    '("data_valid" "dlist_valid" "dplist_valid" "val_valid"
      "vlist_valid" "const_val_valid" "const_vlist_valid"))

  (define data-bounds-names
    '("data_bounded" "dlist_bounded" "dplist_bounded"))

  (define integer-division-names
    '("same_sign" "abs_int" "uplc_tdiv" "uplc_tmod" "uplc_div"
      "uplc_mod"))

  (define bytes-ordering-names
    '("bytes_lt_at" "bytes_lt" "bytes_le"))

  (define list-names
    '("vlist_length" "dlist_length" "vlist_drop" "dlist_drop"
      "vlist_index" "dplist_length" "dplist_drop" "vlist_pair_data"
      "vlist_to_dplist"))

  (define (list-need name)
    (and (string-member? name list-names) (string->symbol name)))

  (define value-names
    '("value_qty_valid" "value_token_map_valid" "value_outer_map_valid"
      "value_data_valid" "value_token_union_defined"
      "value_outer_union_defined" "value_token_union" "value_outer_union"
      "value_union_data" "value_token_nonnegative"
      "value_outer_nonnegative" "value_token_lookup" "value_outer_lookup"
      "value_token_contains" "value_outer_contains" "value_contains_data"
      "value_token_put" "value_outer_put" "value_insert_data"))

  (define utf8-names
    '("utf8_cont" "valid_utf8_at" "valid_utf8" "utf8_encode_scalar"
      "uplc_encodeUtf8_at" "uplc_encodeUtf8" "utf8_decode_scalar"
      "utf8_width" "uplc_decodeUtf8_at" "uplc_decodeUtf8"))

  (define advanced-bytes-names
    '("uplc_pow_nat" "uplc_pow2" "uplc_byte_bit" "uplc_byte_and"
      "uplc_byte_or" "uplc_byte_xor" "uplc_byte_binop"
      "uplc_bitwise_go" "uplc_bitwise" "uplc_andByteString"
      "uplc_orByteString" "uplc_xorByteString" "uplc_complement_go"
      "uplc_complementByteString" "uplc_readBit" "uplc_readBit_defined"
      "uplc_set_bit" "uplc_writeBits_defined_go" "uplc_writeBits_go"
      "uplc_writeBits_defined" "uplc_writeBits" "uplc_replicateByte"
      "uplc_replicateByte_defined" "uplc_bytes_to_int_be_go"
      "uplc_bytes_to_int_le_go" "uplc_byteStringToInteger"
      "uplc_nat_byte_length" "uplc_int_fixed_be_go" "uplc_reverse_go"
      "uplc_integerToByteString_defined" "uplc_integerToByteString"
      "uplc_shiftByteString" "uplc_rotateByteString" "uplc_popcount_byte"
      "uplc_countSetBits_go" "uplc_countSetBits"
      "uplc_findFirstSetBit_go" "uplc_findFirstSetBit"))

  (define exp-mod-names
    '("uplc_gcd" "uplc_inverse_coeff_go" "uplc_normalize_mod"
      "uplc_mod_inverse" "uplc_mod_pow_go" "uplc_mod_pow"
      "uplc_expModInteger_defined" "uplc_expModInteger"))

  (define datatype-constructors
    '("DConstr" "DMap" "DList" "DI" "DB" "DNil" "DCons" "DPNil"
      "DPCons" "VInt" "VBytes" "VString" "VBool" "VUnit" "VList"
      "VDataList" "VPairDataList" "VPair" "VPairData" "VData" "VArray"
      "VG1" "VG2" "VMlResult" "VConstr" "VNil" "VCons"))

  (define native-recursion-constructors
    '("NativeOk" "NativeError" "NativeTimeout"
      "NativeFuelZ" "NativeFuelS"))

  (define datatype-core-names
    (append
     datatype-constructors
     '("dataConstrTag" "dataConstrFields" "dataMapEntries"
       "dataListItems" "dataInt" "dataBytes" "dhead" "dtail" "dpKey"
       "dpValue" "dpTail" "unVInt" "unVBytes" "unVString" "unVBool"
       "unVList" "unVDataList" "unVPairDataList" "vfst" "vsnd" "pdfst"
       "pdsnd" "unVData" "unVArray" "unVG1" "unVG2" "unVMlResult"
       "vConstrTag" "vConstrFields" "vhead" "vtail")))

  (define crypto-default-names
    '("g1_default" "g2_default" "ml_default"))

  (define native-recursion-names
    (append
     native-recursion-constructors
     '("nativeValue" "nativeFuelPred" "native_fuel_vlist"
       "native_fuel_dlist" "native_fuel_dplist")))

  (define coreless-names
    '("not" "and" "or" "=>" "=" "+" "-" "*" "div" "mod"
      "<" "<=" ">" ">=" "seq.++" "seq.unit" "seq.len" "seq.nth"
      "seq.extract"))

  (define all-needs
    '(bytes-core string-core full-core crypto-defaults
      bytes-validation string-validation
      data-validation data-bounds
      integer-division bytes-ordering list utf8
      value advanced-bytes exp-mod native-recursion))

  (define (string-member? value values)
    (exists (lambda (candidate) (string=? value candidate)) values))

  (define (string-prefix? prefix value)
    (let ((prefix-length (string-length prefix)))
      (and (<= prefix-length (string-length value))
           (string=? prefix (substring value 0 prefix-length)))))

  (define (needs-union left right)
    (fold-left (lambda (result item)
                 (if (memq item result) result (append result (list item))))
               left right))

  (define (datatype-tester-name? name)
    (exists (lambda (constructor)
              (string=? name
                        (string-append "(_ is " constructor ")")))
            datatype-constructors))

  (define (native-recursion-tester-name? name)
    (exists (lambda (constructor)
              (string=? name
                        (string-append "(_ is " constructor ")")))
            native-recursion-constructors))

  (define (needs-of-name name)
    (cond
     ((string-member? name bytes-validation-names)
      '(bytes-core bytes-validation))
     ((string-member? name string-validation-names)
      '(string-core string-validation))
     ((string-member? name data-validation-names)
      '(bytes-core string-core full-core bytes-validation
        string-validation data-validation))
     ((string-member? name data-bounds-names)
      '(bytes-core full-core bytes-validation data-bounds))
     ((string-member? name integer-division-names)
      '(integer-division))
     ((string-member? name bytes-ordering-names)
      '(bytes-core bytes-ordering))
     ((list-need name)
      => (lambda (need) (list 'full-core need)))
     ((string-member? name value-names)
      '(bytes-core full-core bytes-ordering value))
     ((string-member? name utf8-names)
      '(bytes-core string-core utf8))
     ((string-member? name advanced-bytes-names)
      '(full-core advanced-bytes))
     ((string-member? name exp-mod-names)
      '(exp-mod))
     ((or (string-member? name native-recursion-names)
          (native-recursion-tester-name? name))
      '(full-core native-recursion))
     ((or (string-member? name coreless-names)
          (string-prefix? "$u$" name)
          (string-prefix? "$rec$" name))
      '())
     ((string-member? name crypto-default-names)
      '(full-core crypto-defaults))
     ((or (string-member? name datatype-core-names)
          (datatype-tester-name? name))
      '(full-core))
     (else all-needs)))

  (define (needs-of-symbol-name name)
    ;; An application head names an operation and must fail closed when it is
    ;; unknown.  A bare symbol, however, is normally a user declaration or a
    ;; let-bound variable and has no prelude dependency of its own.  Treating
    ;; every such variable as an unknown operation caused every non-ground
    ;; query to select the full prelude.
    (cond
     ((string-member? name crypto-default-names)
      '(full-core crypto-defaults))
     ((or (string-member? name native-recursion-constructors)
          (native-recursion-tester-name? name))
      '(full-core native-recursion))
     ((or (string-member? name datatype-core-names)
          (string-member? name datatype-constructors)
          (datatype-tester-name? name))
      '(full-core))
     (else '())))

  (define (direct-needs expression)
    (unless (smt-expr? expression)
      ;; Invalid compiler IR must never produce an under-specified prelude.
      (assertion-violation 'compiler-prelude-needs
                           "expected an SMT expression" expression))
    (case (smt-expr-tag expression)
      ((sym)
       (let ((name (vector-ref expression 1)))
         (cond ((string=? name "(as seq.empty Bytes)") '(bytes-core))
               ((string=? name "(as seq.empty UString)") '(string-core))
               (else (needs-of-symbol-name name)))))
      ((app) (needs-of-name (vector-ref expression 1)))
      ((bytes) '(bytes-core))
      ((string) '(string-core))
      ((data-lit data-list-lit data-pair-list-lit const-list-lit)
       '(full-core))
      ((int bool ite let) '())
      (else all-needs)))

  (define (expression-children expression)
    (case (smt-expr-tag expression)
      ((app) (vector-ref expression 2))
      ((ite) (list (vector-ref expression 1)
                   (vector-ref expression 2)
                   (vector-ref expression 3)))
      ((let) (list (vector-ref expression 2)
                   (vector-ref expression 3)))
      (else '())))

  (define (compiler-prelude-needs expressions)
    ;; Compiler expressions are DAGs.  Counting every incoming edge as a new
    ;; visit made large, heavily shared queries exhaust the old 100000-step
    ;; fallback and conservatively select the entire prelude.  Besides being
    ;; needlessly expensive, that pulled native-recursion and unrelated
    ;; builtin definitions into otherwise fully unrolled queries.
    ;;
    ;; Visit each expression node once.  The identity table also makes this
    ;; traversal terminate defensively if malformed internal IR contains a
    ;; cycle; checked input validation remains responsible for rejecting such
    ;; IR before this compiler-only pass.
    (let ((visited (make-eq-hashtable)))
      (let scan ((work expressions) (needs '()))
        (cond
         ((null? work) needs)
         ((hashtable-ref visited (car work) #f)
          (scan (cdr work) needs))
         (else
          (let ((expression (car work)))
            (hashtable-set! visited expression #t)
            (scan (append (expression-children expression) (cdr work))
                  (needs-union needs (direct-needs expression)))))))))

  (define (section-needed? needs section)
    (case section
      ((bytes-core) (or (memq 'bytes-core needs) (memq 'full-core needs)))
      ((string-core) (or (memq 'string-core needs) (memq 'full-core needs)))
      ((datatype-core) (memq 'full-core needs))
      ((crypto-defaults) (memq 'crypto-defaults needs))
      ((integer-division-support integer-division-body)
       (memq 'integer-division needs))
      ((bytes-validation) (memq 'bytes-validation needs))
      ((string-validation) (memq 'string-validation needs))
      ((data-validation) (memq 'data-validation needs))
      ((data-bounds) (memq 'data-bounds needs))
      ((bytes-ordering) (memq 'bytes-ordering needs))
      ((value) (memq 'value needs))
      ((list)
       (or (memq 'list needs)
           (exists (lambda (name)
                     (memq (string->symbol name) needs))
                   list-names)))
      ((utf8) (memq 'utf8 needs))
      ((advanced-bytes) (memq 'advanced-bytes needs))
      ((exp-mod) (memq 'exp-mod needs))
      ((native-recursion) (memq 'native-recursion needs))
      (else
       (assertion-violation 'section-needed?
                            "unknown prelude section" section))))

  (define (compiler-prelude-forms-for-assertions assertions)
    (let ((needs (compiler-prelude-needs assertions)))
      (fold-left
       (lambda (forms section)
         (if (section-needed? needs section)
             (append forms
                     (copy-prelude-datum
                      (let ((section-forms
                             (private-prelude-section-forms section)))
                        (if (and (eq? section 'list)
                                 (not (memq 'list needs)))
                            (filter
                             (lambda (form)
                               (memq (prelude-form-key form) needs))
                             section-forms)
                            section-forms))))
             forms))
       '() private-compiler-prelude-section-order)))

  (define (compiler-prelude-commands-for-assertions assertions)
    (map smt-form (compiler-prelude-forms-for-assertions assertions))))
