import HoTTLean.Syntax.Basic

/-!
# Frontend expansions for function extensionality

The four expressions are checked against HoTTLean's original frontend by
definitional equality in ExactFunext.lean. The checked axiom's value records
the axiom reference. Its type is the target of an independent construction.
-/

open SynthLean

namespace SimplicialHoTT.Funext

/-- A subexpression of `happlyType`, `happlyTerm` and `funextType`, shared to keep the trees small.
-/
def piece0 : Expr Lean.Name :=
  .pi 0 0 (.el (.bvar 1)) (.el (.app 0 1 (.univ 0) (.bvar 1) (.bvar 0)))

/-- A subexpression of `happlyType`, `happlyTerm` and `funextType`, shared to keep the trees small.
-/
def piece1 : Expr Lean.Name :=
  .pi 0 0 (.el (.bvar 2)) (.el (.app 0 1 (.univ 0) (.bvar 2) (.bvar 0)))

/-- A subexpression of `happlyType`, `happlyTerm` and `funextType`, shared to keep the trees small.
-/
def piece2 : Expr Lean.Name :=
  .pi 0 0 (.el (.bvar 4)) (.el (.app 0 1 (.univ 0) (.bvar 4) (.bvar 0)))

/-- A subexpression of `happlyType`, `happlyTerm` and `funextType`, shared to keep the trees small.
-/
def piece3 : Expr Lean.Name :=
  .lam 0 1 (.el (.bvar 1)) (.code (.Id 0 (.el (.bvar 2)) (.bvar 1) (.bvar 0)))

/-- A subexpression of `happlyType`, `happlyTerm` and `funextType`, shared to keep the trees small.
-/
def piece4 : Expr Lean.Name :=
  .pi 0 0 (.el (.bvar 3)) (.el (.app 0 1 (.univ 0) (.bvar 3) (.bvar 0)))

/-- A subexpression of `happlyType`, `happlyTerm` and `funextType`, shared to keep the trees small.
-/
def piece5 : Expr Lean.Name :=
  .app 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.lam 1 1 (.univ 0) (.lam 0 1 (.el (.bvar 0)) piece3)) (.code piece4)

/-- A subexpression of `happlyType`, `happlyTerm` and `funextType`, shared to keep the trees small.
-/
def piece6 : Expr Lean.Name :=
  .app 0 1 (.univ 0) (.app 0 1 (.pi 0 1 piece2 (.univ 0)) piece5 (.bvar 1)) (.bvar 0)

/-- A subexpression of `happlyType` and `funextType`, shared to keep the trees small. -/
def piece7 : Expr Lean.Name :=
  .app 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.lam 1 1 (.univ 0) (.lam 0 1 (.el (.bvar 0)) piece3)) (.app 0 1 (.univ 0) (.bvar 4) (.bvar 0))

/-- A subexpression of `happlyType`, `happlyTerm` and `funextType`, shared to keep the trees small.
-/
def piece8 : Expr Lean.Name :=
  .app 0 0 (.el (.app 0 1 (.univ 0) (.bvar 5) (.bvar 0))) (.bvar 3) (.bvar 0)

/-- A subexpression of `happlyType` and `funextType`, shared to keep the trees small. -/
def piece9 : Expr Lean.Name :=
  .app 0 1 (.pi 0 1 (.el (.app 0 1 (.univ 0) (.bvar 5) (.bvar 1))) (.univ 0)) piece7 piece8

/-- A subexpression of `happlyType` and `funextType`, shared to keep the trees small. -/
def piece10 : Expr Lean.Name :=
  .app 0 0 (.el (.app 0 1 (.univ 0) (.bvar 5) (.bvar 0))) (.bvar 2) (.bvar 0)

/-- A subexpression of `happlyType` and `funextType`, shared to keep the trees small. -/
def piece11 : Expr Lean.Name :=
  .pi 0 0 (.el piece6) (.pi 0 0 (.el (.bvar 4)) (.el (.app 0 1 (.univ 0) piece9 piece10)))

/-- A subexpression of `happlyType` and `funextType`, shared to keep the trees small. -/
def piece12 : Expr Lean.Name :=
  .pi 1 0 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) (.pi 0 0 piece0 (.pi 0 0 piece1 piece11))

/-- The elaborated type of HoTTLean's `HoTT0.happly` (`test/hott0.lean`): a path between two
functions gives a path between their values at each argument. -/
def happlyType : Expr Lean.Name :=
  .pi 1 1 (.univ 0) piece12

/-- A subexpression of `happlyTerm`, shared to keep the trees small. -/
def piece14 : Expr Lean.Name :=
  .app 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.lam 1 1 (.univ 0) (.lam 0 1 (.el (.bvar 0)) piece3)) (.app 0 1 (.univ 0) (.bvar 6) (.bvar 2))

/-- A subexpression of `happlyTerm`, shared to keep the trees small. -/
def piece15 : Expr Lean.Name :=
  .app 0 0 (.el (.app 0 1 (.univ 0) (.bvar 7) (.bvar 0))) (.bvar 5) (.bvar 2)

/-- A subexpression of `happlyTerm`, shared to keep the trees small. -/
def piece16 : Expr Lean.Name :=
  .app 0 1 (.pi 0 1 (.el (.app 0 1 (.univ 0) (.bvar 7) (.bvar 3))) (.univ 0)) piece14 piece15

/-- A subexpression of `happlyTerm`, shared to keep the trees small. -/
def piece17 : Expr Lean.Name :=
  .app 0 0 (.el (.app 0 1 (.univ 0) (.bvar 7) (.bvar 0))) (.bvar 1) (.bvar 2)

/-- A subexpression of `happlyTerm`, shared to keep the trees small. -/
def piece18 : Expr Lean.Name :=
  .app 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.lam 1 1 (.univ 0) (.lam 0 1 (.el (.bvar 0)) piece3)) (.app 0 1 (.univ 0) (.bvar 5) (.bvar 1))

/-- A subexpression of `happlyTerm`, shared to keep the trees small. -/
def piece19 : Expr Lean.Name :=
  .app 0 1 (.pi 0 1 (.el (.app 0 1 (.univ 0) (.bvar 6) (.bvar 2))) (.univ 0)) piece18 (.bvar 0)

/-- A subexpression of `happlyTerm`, shared to keep the trees small. -/
def piece20 : Expr Lean.Name :=
  .app 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.lam 1 1 (.univ 0) (.lam 0 1 (.el (.bvar 0)) piece3)) (.bvar 1)

/-- A subexpression of `happlyTerm`, shared to keep the trees small. -/
def piece21 : Expr Lean.Name :=
  .app 0 1 (.univ 0) (.app 0 1 (.pi 0 1 (.el (.bvar 2)) (.univ 0)) piece20 (.bvar 0)) (.bvar 0)

/-- A subexpression of `happlyTerm`, shared to keep the trees small. -/
def piece22 : Expr Lean.Name :=
  .app 1 0 (.pi 0 0 (.el (.bvar 0)) (.el piece21)) (.lam 1 0 (.univ 0) (.lam 0 0 (.el (.bvar 0)) (.refl 0 (.bvar 0)))) (.app 0 1 (.univ 0) (.bvar 4) (.bvar 0))

/-- A subexpression of `happlyTerm`, shared to keep the trees small. -/
def piece23 : Expr Lean.Name :=
  .idRec 0 0 (.bvar 3) (.el (.app 0 1 (.univ 0) piece16 piece17)) (.app 0 0 (.el (.app 0 1 (.univ 0) piece19 (.bvar 0))) piece22 piece8) (.bvar 2) (.bvar 1)

/-- A subexpression of `happlyTerm`, shared to keep the trees small. -/
def piece24 : Expr Lean.Name :=
  .lam 0 0 piece1 (.lam 0 0 (.el piece6) (.lam 0 0 (.el (.bvar 4)) piece23))

/-- A subexpression of `happlyTerm`, shared to keep the trees small. -/
def piece25 : Expr Lean.Name :=
  .lam 1 0 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) (.lam 0 0 piece0 piece24)

/-- The elaborated value of `HoTT0.happly`, defined by path induction. -/
def happlyTerm : Expr Lean.Name :=
  .lam 1 1 (.univ 0) piece25

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece27 : Expr Lean.Name :=
  .pi 0 0 (.el (.bvar 5)) (.el (.app 0 1 (.univ 0) (.bvar 5) (.bvar 0)))

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece28 : Expr Lean.Name :=
  .app 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.lam 1 1 (.univ 0) (.lam 0 1 (.el (.bvar 0)) piece3)) (.code piece2)

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece29 : Expr Lean.Name :=
  .app 0 1 (.univ 0) (.app 0 1 (.pi 0 1 piece27 (.univ 0)) piece28 (.bvar 2)) (.bvar 1)

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece30 : Expr Lean.Name :=
  .pi 1 1 (.univ 0) (.pi 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 1))) (.univ 0))

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece31 : Expr Lean.Name :=
  .sigma 0 0 (.el (.bvar 1)) (.el (.app 0 1 (.univ 0) (.bvar 1) (.bvar 0)))

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece32 : Expr Lean.Name :=
  .lam 1 1 (.univ 0) (.lam 1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) (.code piece31))

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece33 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) (.univ 0)) piece32 (.code (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 3))))

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece34 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) (.univ 0)) piece32 (.code (.pi 0 0 (.el (.bvar 2)) (.el (.bvar 4))))

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece35 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 5)) (.el (.bvar 1))) (.pi 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 7))) (.univ 0))

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece36 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 1))) (.pi 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 3))) (.univ 0))

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece37 : Expr Lean.Name :=
  .app 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.lam 1 1 (.univ 0) (.lam 0 1 (.el (.bvar 0)) piece3)) (.bvar 4)

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece38 : Expr Lean.Name :=
  .app 0 0 (.el (.bvar 5)) (.bvar 1) (.app 0 0 (.el (.bvar 4)) (.bvar 2) (.bvar 0))

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece39 : Expr Lean.Name :=
  .app 0 1 (.univ 0) (.app 0 1 (.pi 0 1 (.el (.bvar 5)) (.univ 0)) piece37 piece38) (.bvar 0)

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece40 : Expr Lean.Name :=
  .lam 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 3))) (.code (.pi 0 0 (.el (.bvar 3)) (.el piece39)))

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece41 : Expr Lean.Name :=
  .lam 1 1 (.univ 0) (.lam 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 1))) piece40)

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece42 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.univ 0) piece36) (.lam 1 1 (.univ 0) piece41) (.bvar 4)

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece43 : Expr Lean.Name :=
  .app 0 1 (.pi 0 1 (.pi 0 0 (.el (.bvar 4)) (.el (.bvar 6))) (.univ 0)) (.app 1 1 piece35 piece42 (.bvar 3)) (.bvar 2)

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece44 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) (.univ 0)) piece32 (.app 0 1 (.univ 0) piece43 (.bvar 1))

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece45 : Expr Lean.Name :=
  .app 0 1 (.pi 0 1 (.pi 0 0 (.el (.bvar 6)) (.el (.bvar 6))) (.univ 0)) (.app 1 1 piece35 piece42 (.bvar 5)) (.bvar 1)

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece46 : Expr Lean.Name :=
  .lam 0 1 (.el (.app 0 1 (.univ 0) piece43 (.bvar 1))) (.app 0 1 (.univ 0) piece45 (.bvar 3))

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece47 : Expr Lean.Name :=
  .lam 0 1 (.pi 0 0 (.el (.bvar 2)) (.el (.bvar 4))) (.app 1 1 (.univ 0) piece44 piece46)

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece48 : Expr Lean.Name :=
  .lam 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 3))) (.app 1 1 (.univ 0) piece34 piece47)

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece49 : Expr Lean.Name :=
  .lam 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 1))) (.app 1 1 (.univ 0) piece33 piece48)

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece50 : Expr Lean.Name :=
  .app 1 1 piece30 (.lam 1 1 (.univ 0) (.lam 1 1 (.univ 0) piece49)) piece6

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece51 : Expr Lean.Name :=
  .app 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.lam 1 1 (.univ 0) (.lam 0 1 (.el (.bvar 0)) piece3)) (.app 0 1 (.univ 0) (.bvar 3) (.bvar 0))

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece52 : Expr Lean.Name :=
  .app 0 0 (.el (.app 0 1 (.univ 0) (.bvar 4) (.bvar 0))) (.bvar 2) (.bvar 0)

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece53 : Expr Lean.Name :=
  .app 0 1 (.pi 0 1 (.el (.app 0 1 (.univ 0) (.bvar 4) (.bvar 1))) (.univ 0)) piece51 piece52

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece54 : Expr Lean.Name :=
  .app 0 0 (.el (.app 0 1 (.univ 0) (.bvar 4) (.bvar 0))) (.bvar 1) (.bvar 0)

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece55 : Expr Lean.Name :=
  .code (.pi 0 0 (.el (.bvar 3)) (.el (.app 0 1 (.univ 0) piece53 piece54)))

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece56 : Expr Lean.Name :=
  .app 1 1 (.pi 0 1 (.pi 0 0 (.el piece29) (.el (.bvar 1))) (.univ 0)) piece50 piece55

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece57 : Expr Lean.Name :=
  .app 0 1 (.univ 0) (.app 0 1 (.pi 0 1 piece27 (.univ 0)) piece28 (.bvar 2)) (.bvar 0)

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece58 : Expr Lean.Name :=
  .app 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.lam 1 1 (.univ 0) (.lam 0 1 (.el (.bvar 0)) piece3)) (.app 0 1 (.univ 0) (.bvar 5) (.bvar 0))

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece59 : Expr Lean.Name :=
  .app 0 0 (.el (.app 0 1 (.univ 0) (.bvar 6) (.bvar 0))) (.bvar 4) (.bvar 0)

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece60 : Expr Lean.Name :=
  .app 0 1 (.pi 0 1 (.el (.app 0 1 (.univ 0) (.bvar 6) (.bvar 1))) (.univ 0)) piece58 piece59

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece61 : Expr Lean.Name :=
  .app 0 0 (.el (.app 0 1 (.univ 0) (.bvar 6) (.bvar 0))) (.bvar 2) (.bvar 0)

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece62 : Expr Lean.Name :=
  .pi 0 0 (.el piece57) (.pi 0 0 (.el (.bvar 5)) (.el (.app 0 1 (.univ 0) piece60 piece61)))

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece63 : Expr Lean.Name :=
  .pi 0 0 (.el (.bvar 6)) (.el (.app 0 1 (.univ 0) (.bvar 6) (.bvar 0)))

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece64 : Expr Lean.Name :=
  .app 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.lam 1 1 (.univ 0) (.lam 0 1 (.el (.bvar 0)) piece3)) (.code piece27)

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece65 : Expr Lean.Name :=
  .app 0 1 (.univ 0) (.app 0 1 (.pi 0 1 piece63 (.univ 0)) piece64 (.bvar 1)) (.bvar 0)

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece66 : Expr Lean.Name :=
  .app 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.lam 1 1 (.univ 0) (.lam 0 1 (.el (.bvar 0)) piece3)) (.app 0 1 (.univ 0) (.bvar 6) (.bvar 0))

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece67 : Expr Lean.Name :=
  .app 0 0 (.el (.app 0 1 (.univ 0) (.bvar 7) (.bvar 0))) (.bvar 3) (.bvar 0)

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece68 : Expr Lean.Name :=
  .app 0 1 (.pi 0 1 (.el (.app 0 1 (.univ 0) (.bvar 7) (.bvar 1))) (.univ 0)) piece66 piece67

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece69 : Expr Lean.Name :=
  .app 0 0 (.el (.app 0 1 (.univ 0) (.bvar 7) (.bvar 0))) (.bvar 2) (.bvar 0)

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece70 : Expr Lean.Name :=
  .pi 0 0 (.el piece65) (.pi 0 0 (.el (.bvar 6)) (.el (.app 0 1 (.univ 0) piece68 piece69)))

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece71 : Expr Lean.Name :=
  .pi 0 0 (.el (.bvar 4)) (.el (.app 0 1 (.univ 0) (.bvar 1) (.bvar 0)))

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece72 : Expr Lean.Name :=
  .pi 0 0 (.el (.bvar 5)) (.el (.app 0 1 (.univ 0) (.bvar 2) (.bvar 0)))

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece73 : Expr Lean.Name :=
  .pi 0 0 (.el (.bvar 7)) (.el (.app 0 1 (.univ 0) (.bvar 4) (.bvar 0)))

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece74 : Expr Lean.Name :=
  .pi 0 0 (.el (.bvar 6)) (.el (.app 0 1 (.univ 0) (.bvar 3) (.bvar 0)))

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece75 : Expr Lean.Name :=
  .app 1 1 (.pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))) (.lam 1 1 (.univ 0) (.lam 0 1 (.el (.bvar 0)) piece3)) (.code piece74)

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece76 : Expr Lean.Name :=
  .app 0 1 (.univ 0) (.app 0 1 (.pi 0 1 piece73 (.univ 0)) piece75 (.bvar 1)) (.bvar 0)

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece77 : Expr Lean.Name :=
  .pi 0 0 (.el piece76) (.pi 0 0 (.el (.bvar 7)) (.el (.app 0 1 (.univ 0) piece9 piece10)))

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece78 : Expr Lean.Name :=
  .app 1 0 (.pi 0 0 piece71 (.pi 0 0 piece72 piece77)) (.app 1 1 piece12 happlyTerm (.bvar 3)) (.bvar 2)

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece79 : Expr Lean.Name :=
  .app 0 0 piece62 (.app 0 0 (.pi 0 0 piece2 piece70) piece78 (.bvar 1)) (.bvar 0)

/-- A subexpression of `funextType`, shared to keep the trees small. -/
def piece80 : Expr Lean.Name :=
  .pi 0 0 piece0 (.pi 0 0 piece1 (.el (.app 0 1 (.univ 0) piece56 piece79)))

/-- The elaborated type of HoTTLean's axiom `HoTT0.funext₀₀`: `happly` is an equivalence. -/
def funextType : Expr Lean.Name :=
  .pi 1 1 (.univ 0) (.pi 1 0 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) piece80)

/-- The elaborated value of `HoTT0.funext₀₀`, the reference to the axiom. -/
def funextTerm : Expr Lean.Name :=
  .ax `HoTT0.funext₀₀ funextType

end SimplicialHoTT.Funext
