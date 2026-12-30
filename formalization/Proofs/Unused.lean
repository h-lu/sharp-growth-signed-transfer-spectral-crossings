module

public meta import Lean

/-!
The anonymous binder in a constant function has a generated name containing
the module and two indices. Lean.Expr.equal compares even those names.
This notation expands to an ordinary lambda with the recorded unused binder.
It has no access to a theorem, its type or a proof. Only the two numeric
parts of the binder name are supplied at each occurrence.
-/
public section
open Lean in
macro "unusedAt " k:num h:num " => " b:term : term => do
  let n := Name.num (.str (.str (.num `x.«_@».Support k.getNat) "_hygCtx") "_hyg") h.getNat
  let i := mkIdent n
  `(fun $i:ident => $b)
