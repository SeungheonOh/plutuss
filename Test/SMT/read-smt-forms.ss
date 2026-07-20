(import (chezscheme))

;; Development helper: turn a stream of SMT-LIB commands into one ordinary
;; Scheme list.  The checked-in compiler prelude contains the resulting forms
;; directly; it never parses an opaque prelude string at runtime.
(let loop ((forms '()))
  (let ((form (read)))
    (if (eof-object? form)
        (begin (write (reverse forms)) (newline))
        (loop (cons form forms)))))
