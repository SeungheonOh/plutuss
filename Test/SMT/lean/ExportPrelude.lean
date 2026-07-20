import Moist.SMT.Compiler.UPLC.Prelude
import Moist.SMT.Render

open Moist.SMT
open Moist.SMT.UPLC

def main : IO Unit :=
  IO.print (Script.render ⟨prelude⟩)
