import SimplicialHoTT.Interpretation.FrontendUnivalence
open SynthLean SimplicialHoTT.Expanded
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
partial def exportExpr : Expr Lean.Name → String
  | .ax _ _ => panic! "axiom"
  | .bvar i => s!"(bvar {i})"
  | .pi i j a b => s!"(pi {i} {j} {exportExpr a} {exportExpr b})"
  | .lam i j a b => s!"(lam {i} {j} {exportExpr a} {exportExpr b})"
  | .app i j b t u => s!"(app {i} {j} {exportExpr b} {exportExpr t} {exportExpr u})"
  | .sigma i j a b => s!"(sigma {i} {j} {exportExpr a} {exportExpr b})"
  | .pair i j b t u => s!"(pair {i} {j} {exportExpr b} {exportExpr t} {exportExpr u})"
  | .Id i a t u => s!"(Id {i} {exportExpr a} {exportExpr t} {exportExpr u})"
  | .refl i t => s!"(refl {i} {exportExpr t})"
  | .idRec i j t m r u h =>
    s!"(idRec {i} {j} {exportExpr t} {exportExpr m} {exportExpr r} {exportExpr u} {exportExpr h})"
  | .univ i => s!"(univ {i})"
  | .el a => s!"(el {exportExpr a})"
  | .code a => s!"(code {exportExpr a})"
  | _ => panic! "unsupported"

#eval IO.println (exportExpr (univalenceType raw))
