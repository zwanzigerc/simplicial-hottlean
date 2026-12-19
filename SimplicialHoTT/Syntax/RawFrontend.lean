/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import HoTTLean.Syntax.Basic

/-!
# Frontend expansions for HoTTLean's `Identity.toEquiv₀₀`

Raw syntax trees for HoTTLean's comparison `HoTT0.Identity.toEquiv₀₀` of paths with
equivalences and for its dependencies `isSection₀₀`, `isEquiv₀₀`, `transport₀` and
`isEquiv₀₀_transport₀`. The raw syntax trees include all application and pair annotations, with
repeated subexpressions shared (the declarations `part0`, `part1`, …). Their values and types are
checked against the unmodified frontend by definitional equality in
`tests/frontend/ExactFrontend.lean`. `SimplicialHoTT.Syntax.FrontendAgreement` proves that `raw`
and `rawType` are judgmentally equal to the normal forms of `SimplicialHoTT.Syntax.NormalForm`.

The trees are the elaborated values and types of `Identity.toEquiv₀₀` and its dependencies,
declared in HoTTLean's `test/hott0.lean` (lines 9–16 and 44–51) at
31133dd5b25226ea897f8aa5e2e43b61392459eb (Apache 2.0, see `LICENSES/HoTTLean.txt`).

## Main definitions

* `Expanded.raw`, `Expanded.rawType`: the value and the type of `Identity.toEquiv₀₀`.
* `Expanded.Extracted.sectionTerm`, `Expanded.Extracted.sectionType`: those of `isSection₀₀`.
* `Expanded.Extracted.predicateTerm`, `Expanded.Extracted.predicateType`: those of `isEquiv₀₀`.
* `Expanded.Extracted.transportTerm`, `Expanded.Extracted.transportType`: those of `transport₀`.
* `Expanded.Extracted.proofTerm`, `Expanded.Extracted.proofType`: those of
  `isEquiv₀₀_transport₀`.
-/
open SynthLean
namespace SimplicialHoTT.Expanded
namespace Extracted

/-- A subexpression of `sectionType`, `predicateTerm` and `proofTerm`, shared to keep the trees
small. -/
def part0 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 3))) (.univ 0)
/-- A subexpression of `sectionType`, `predicateTerm` and `proofTerm`, shared to keep the trees
small. -/
def part1 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 1))) part0
/-- The elaborated type of HoTTLean's `HoTT0.isSection₀₀` (`test/hott0.lean`). -/
def sectionType : Expr Lean.Name :=
  .pi 1 1 (.univ 0) (.pi 1 1 (.univ 0) part1)
/-- A subexpression of `sectionTerm` and `proofTerm`, shared to keep the trees small. -/
def part3 : Expr Lean.Name :=
  .pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))
/-- A subexpression of `sectionTerm` and `proofTerm`, shared to keep the trees small. -/
def part4 : Expr Lean.Name :=
  .lam 0 1 (.el (.bvar 1)) (.code (.Id 0 (.el (.bvar 2)) (.bvar 1) (.bvar 0)))
/-- A subexpression of `sectionTerm` and `proofTerm`, shared to keep the trees small. -/
def part5 : Expr Lean.Name :=
  .app 1 1 part3 (.lam 1 1 (.univ 0) (.lam 0 1 (.el (.bvar 0)) part4)) (.bvar 4)
/-- A subexpression of `sectionTerm`, shared to keep the trees small. -/
def part6 : Expr Lean.Name :=
  .app 0 0 (.el (.bvar 5)) (.bvar 1) (.app 0 0 (.el (.bvar 4)) (.bvar 2) (.bvar 0))
/-- A subexpression of `sectionTerm`, shared to keep the trees small. -/
def part7 : Expr Lean.Name :=
  .app 0 1 (.pi 0 1 (.el (.bvar 5)) (.univ 0)) part5 part6
/-- A subexpression of `sectionTerm`, shared to keep the trees small. -/
def part8 : Expr Lean.Name :=
  .pi 0 0 (.el (.bvar 3)) (.el (.app 0 1 (.univ 0) part7 (.bvar 0)))
/-- A subexpression of `sectionTerm`, shared to keep the trees small. -/
def part9 : Expr Lean.Name :=
  .lam 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 3))) (.code part8)
/-- A subexpression of `sectionTerm`, shared to keep the trees small. -/
def part10 : Expr Lean.Name :=
  .lam 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 1))) part9
/-- The elaborated value of `HoTT0.isSection₀₀`: `g` is a left inverse of `f` up to paths. -/
def sectionTerm : Expr Lean.Name :=
  .lam 1 1 (.univ 0) (.lam 1 1 (.univ 0) part10)
/-- A subexpression of `predicateType`, `proofType`, `proofTerm`, `rawType` and `raw`, shared to
keep the trees small. -/
def part12 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 1))) (.univ 0)
/-- The elaborated type of HoTTLean's `HoTT0.isEquiv₀₀`. -/
def predicateType : Expr Lean.Name :=
  .pi 1 1 (.univ 0) (.pi 1 1 (.univ 0) part12)
/-- A subexpression of `predicateTerm`, `proofTerm` and `rawType`, shared to keep the trees small.
-/
def part14 : Expr Lean.Name :=
  .pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) (.univ 0)
/-- A subexpression of `predicateTerm`, `proofTerm` and `rawType`, shared to keep the trees small.
-/
def part15 : Expr Lean.Name :=
  .sigma 0 0 (.el (.bvar 1)) (.el (.app 0 1 (.univ 0) (.bvar 1) (.bvar 0)))
/-- A subexpression of `predicateTerm`, `proofTerm` and `rawType`, shared to keep the trees small.
-/
def part16 : Expr Lean.Name :=
  .lam 1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) (.code part15)
/-- A subexpression of `predicateTerm`, shared to keep the trees small. -/
def part17 : Expr Lean.Name :=
  .app 1 1 part14 (.lam 1 1 (.univ 0) part16) (.code (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 3))))
/-- A subexpression of `predicateTerm`, shared to keep the trees small. -/
def part18 : Expr Lean.Name :=
  .app 1 1 part14 (.lam 1 1 (.univ 0) part16) (.code (.pi 0 0 (.el (.bvar 2)) (.el (.bvar 4))))
/-- A subexpression of `predicateTerm`, shared to keep the trees small. -/
def part19 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 4)) (.el (.bvar 6))) (.univ 0)
/-- A subexpression of `predicateTerm` and `proofTerm`, shared to keep the trees small. -/
def part20 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 7))) (.univ 0)
/-- A subexpression of `predicateTerm` and `proofTerm`, shared to keep the trees small. -/
def part21 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 5)) (.el (.bvar 1))) part20
/-- A subexpression of `predicateTerm` and `proofTerm`, shared to keep the trees small. -/
def part22 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.univ 0) part1) sectionTerm (.bvar 4)
/-- A subexpression of `predicateTerm`, shared to keep the trees small. -/
def part23 : Expr Lean.Name :=
  .app 0 1 part19 (.app 1 1 part21 part22 (.bvar 3)) (.bvar 2)
/-- A subexpression of `predicateTerm`, shared to keep the trees small. -/
def part24 : Expr Lean.Name :=
  .app 1 1 part14 (.lam 1 1 (.univ 0) part16) (.app 0 1 (.univ 0) part23 (.bvar 1))
/-- A subexpression of `predicateTerm`, shared to keep the trees small. -/
def part25 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 6)) (.el (.bvar 6))) (.univ 0)
/-- A subexpression of `predicateTerm`, shared to keep the trees small. -/
def part26 : Expr Lean.Name :=
  .app 0 1 part25 (.app 1 1 part21 part22 (.bvar 5)) (.bvar 1)
/-- A subexpression of `predicateTerm`, shared to keep the trees small. -/
def part27 : Expr Lean.Name :=
  .lam 0 1 (.el (.app 0 1 (.univ 0) part23 (.bvar 1))) (.app 0 1 (.univ 0) part26 (.bvar 3))
/-- A subexpression of `predicateTerm`, shared to keep the trees small. -/
def part28 : Expr Lean.Name :=
  .lam 0 1 (.pi 0 0 (.el (.bvar 2)) (.el (.bvar 4))) (.app 1 1 (.univ 0) part24 part27)
/-- A subexpression of `predicateTerm`, shared to keep the trees small. -/
def part29 : Expr Lean.Name :=
  .lam 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 3))) (.app 1 1 (.univ 0) part18 part28)
/-- A subexpression of `predicateTerm`, shared to keep the trees small. -/
def part30 : Expr Lean.Name :=
  .lam 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 1))) (.app 1 1 (.univ 0) part17 part29)
/-- The elaborated value of `HoTT0.isEquiv₀₀`: a left and a right inverse up to paths
(bi-invertibility). -/
def predicateTerm : Expr Lean.Name :=
  .lam 1 1 (.univ 0) (.lam 1 1 (.univ 0) part30)
/-- A subexpression of `transportType`, `transportTerm`, `proofType`, `proofTerm`, `rawType` and
`raw`, shared to keep the trees small. -/
def part32 : Expr Lean.Name :=
  .pi 1 2 (.el (.bvar 0)) (.pi 1 2 (.el (.bvar 1)) (.univ 1))
/-- A subexpression of `transportType`, `transportTerm`, `proofType`, `proofTerm`, `rawType` and
`raw`, shared to keep the trees small. -/
def part33 : Expr Lean.Name :=
  .lam 1 2 (.el (.bvar 1)) (.code (.Id 1 (.el (.bvar 2)) (.bvar 1) (.bvar 0)))
/-- A subexpression of `transportType`, `transportTerm`, `proofType`, `proofTerm`, `rawType` and
`raw`, shared to keep the trees small. -/
def part34 : Expr Lean.Name :=
  .lam 2 2 (.univ 1) (.lam 1 2 (.el (.bvar 0)) part33)
/-- A subexpression of `transportType`, `transportTerm`, `proofType`, `proofTerm`, `rawType` and
`raw`, shared to keep the trees small. -/
def part35 : Expr Lean.Name :=
  .app 1 2 (.pi 1 2 (.univ 0) (.univ 1)) (.app 2 2 part32 part34 (.code (.univ 0))) (.bvar 1)
/-- A subexpression of `transportType`, `proofType`, `proofTerm` and `raw`, shared to keep the trees
small. -/
def part36 : Expr Lean.Name :=
  .pi 1 0 (.el (.app 1 2 (.univ 1) part35 (.bvar 0))) (.pi 0 0 (.el (.bvar 2)) (.el (.bvar 2)))
/-- The elaborated type of HoTTLean's `HoTT0.transport₀`. -/
def transportType : Expr Lean.Name :=
  .pi 1 1 (.univ 0) (.pi 1 1 (.univ 0) part36)
/-- A subexpression of `transportTerm`, shared to keep the trees small. -/
def part38 : Expr Lean.Name :=
  .idRec 1 0 (.bvar 3) (.el (.bvar 1)) (.bvar 0) (.bvar 2) (.bvar 1)
/-- A subexpression of `transportTerm`, shared to keep the trees small. -/
def part39 : Expr Lean.Name :=
  .lam 1 0 (.el (.app 1 2 (.univ 1) part35 (.bvar 0))) (.lam 0 0 (.el (.bvar 2)) part38)
/-- The elaborated value of `HoTT0.transport₀`, defined by path induction. -/
def transportTerm : Expr Lean.Name :=
  .lam 1 1 (.univ 0) (.lam 1 1 (.univ 0) part39)
/-- A subexpression of `proofType` and `raw`, shared to keep the trees small. -/
def part41 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 3)) (.el (.bvar 1))) (.univ 0)
/-- A subexpression of `proofType` and `raw`, shared to keep the trees small. -/
def part42 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.univ 0) part12) predicateTerm (.bvar 2)
/-- A subexpression of `proofType` and `raw`, shared to keep the trees small. -/
def part43 : Expr Lean.Name :=
  .app 1 2 (.pi 1 2 (.univ 0) (.univ 1)) (.app 2 2 part32 part34 (.code (.univ 0))) (.bvar 3)
/-- A subexpression of `proofType` and `raw`, shared to keep the trees small. -/
def part44 : Expr Lean.Name :=
  .pi 1 0 (.el (.app 1 2 (.univ 1) part43 (.bvar 0))) (.pi 0 0 (.el (.bvar 4)) (.el (.bvar 2)))
/-- A subexpression of `proofType` and `raw`, shared to keep the trees small. -/
def part45 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.univ 0) part36) transportTerm (.bvar 2)
/-- A subexpression of `proofType` and `raw`, shared to keep the trees small. -/
def part46 : Expr Lean.Name :=
  .app 1 0 (.pi 0 0 (.el (.bvar 3)) (.el (.bvar 3))) (.app 1 1 part44 part45 (.bvar 1)) (.bvar 0)
/-- A subexpression of `proofType` and `raw`, shared to keep the trees small. -/
def part47 : Expr Lean.Name :=
  .app 0 1 (.univ 0) (.app 1 1 part41 part42 (.bvar 1)) part46
/-- A subexpression of `proofType` and `raw`, shared to keep the trees small. -/
def part48 : Expr Lean.Name :=
  .pi 1 0 (.el (.app 1 2 (.univ 1) part35 (.bvar 0))) (.el part47)
/-- The elaborated type of HoTTLean's `HoTT0.isEquiv₀₀_transport₀`: transport along a path is an
equivalence. -/
def proofType : Expr Lean.Name :=
  .pi 1 1 (.univ 0) (.pi 1 1 (.univ 0) part48)
/-- A subexpression of `proofTerm` and `raw`, shared to keep the trees small. -/
def part50 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 5)) (.el (.bvar 1))) (.univ 0)
/-- A subexpression of `proofTerm` and `raw`, shared to keep the trees small. -/
def part51 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.univ 0) part12) predicateTerm (.bvar 4)
/-- A subexpression of `proofTerm` and `raw`, shared to keep the trees small. -/
def part52 : Expr Lean.Name :=
  .app 1 2 (.pi 1 2 (.univ 0) (.univ 1)) (.app 2 2 part32 part34 (.code (.univ 0))) (.bvar 5)
/-- A subexpression of `proofTerm` and `raw`, shared to keep the trees small. -/
def part53 : Expr Lean.Name :=
  .pi 1 0 (.el (.app 1 2 (.univ 1) part52 (.bvar 0))) (.pi 0 0 (.el (.bvar 6)) (.el (.bvar 2)))
/-- A subexpression of `proofTerm` and `raw`, shared to keep the trees small. -/
def part54 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.univ 0) part36) transportTerm (.bvar 4)
/-- A subexpression of `proofTerm` and `raw`, shared to keep the trees small. -/
def part55 : Expr Lean.Name :=
  .app 1 0 (.pi 0 0 (.el (.bvar 5)) (.el (.bvar 3))) (.app 1 1 part53 part54 (.bvar 1)) (.bvar 0)
/-- A subexpression of `proofTerm` and `raw`, shared to keep the trees small. -/
def part56 : Expr Lean.Name :=
  .app 0 1 (.univ 0) (.app 1 1 part50 part51 (.bvar 1)) part55
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part57 : Expr Lean.Name :=
  .app 1 1 part14 (.lam 1 1 (.univ 0) part16) (.code (.pi 0 0 (.el (.bvar 3)) (.el (.bvar 4))))
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part58 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 5)) (.el (.bvar 6))) (.univ 0)
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part59 : Expr Lean.Name :=
  .app 1 0 (.pi 0 0 (.el (.bvar 5)) (.el (.bvar 6))) (.app 1 1 part53 part54 (.bvar 4))
      (.refl 1 (.bvar 4))
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part60 : Expr Lean.Name :=
  .app 0 1 part58 (.app 1 1 part21 part22 (.bvar 4)) part59
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part61 : Expr Lean.Name :=
  .app 1 1 part14 (.lam 1 1 (.univ 0) part16) (.app 0 1 (.univ 0) part60 (.bvar 1))
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part62 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 6)) (.el (.bvar 7))) (.univ 0)
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part63 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 8))) (.univ 0)
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part64 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 6)) (.el (.bvar 1))) part63
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part65 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.univ 0) part1) sectionTerm (.bvar 5)
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part66 : Expr Lean.Name :=
  .app 0 1 part62 (.app 1 1 part64 part65 (.bvar 5)) (.bvar 1)
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part67 : Expr Lean.Name :=
  .app 1 2 (.pi 1 2 (.univ 0) (.univ 1)) (.app 2 2 part32 part34 (.code (.univ 0))) (.bvar 6)
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part68 : Expr Lean.Name :=
  .pi 1 0 (.el (.app 1 2 (.univ 1) part67 (.bvar 0))) (.pi 0 0 (.el (.bvar 7)) (.el (.bvar 2)))
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part69 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.univ 0) part36) transportTerm (.bvar 5)
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part70 : Expr Lean.Name :=
  .app 1 0 (.pi 0 0 (.el (.bvar 6)) (.el (.bvar 7))) (.app 1 1 part68 part69 (.bvar 5))
      (.refl 1 (.bvar 5))
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part71 : Expr Lean.Name :=
  .lam 0 1 (.el (.app 0 1 (.univ 0) part60 (.bvar 1))) (.app 0 1 (.univ 0) part66 part70)
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part72 : Expr Lean.Name :=
  .lam 0 1 (.pi 0 0 (.el (.bvar 3)) (.el (.bvar 4))) (.app 1 1 (.univ 0) part61 part71)
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part73 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 4)) (.el (.bvar 5))) (.univ 0)
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part74 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 6))) (.univ 0)
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part75 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 4)) (.el (.bvar 1))) part74
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part76 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.univ 0) part1) sectionTerm (.bvar 3)
/-- A subexpression of `proofTerm` and `raw`, shared to keep the trees small. -/
def part77 : Expr Lean.Name :=
  .app 1 2 (.pi 1 2 (.univ 0) (.univ 1)) (.app 2 2 part32 part34 (.code (.univ 0))) (.bvar 4)
/-- A subexpression of `proofTerm` and `raw`, shared to keep the trees small. -/
def part78 : Expr Lean.Name :=
  .pi 1 0 (.el (.app 1 2 (.univ 1) part77 (.bvar 0))) (.pi 0 0 (.el (.bvar 5)) (.el (.bvar 2)))
/-- A subexpression of `proofTerm` and `raw`, shared to keep the trees small. -/
def part79 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.univ 0) part36) transportTerm (.bvar 3)
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part80 : Expr Lean.Name :=
  .app 1 0 (.pi 0 0 (.el (.bvar 4)) (.el (.bvar 5))) (.app 1 1 part78 part79 (.bvar 3))
      (.refl 1 (.bvar 3))
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part81 : Expr Lean.Name :=
  .app 0 1 part73 (.app 1 1 part75 part76 (.bvar 3)) part80
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part82 : Expr Lean.Name :=
  .app 0 1 (.univ 0) part81 (.lam 0 0 (.el (.bvar 3)) (.bvar 0))
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part83 : Expr Lean.Name :=
  .app 0 1 part58 (.app 1 1 part21 part22 (.bvar 4)) (.bvar 1)
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part84 : Expr Lean.Name :=
  .lam 0 1 (.el part82) (.app 0 1 (.univ 0) part83 part59)
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part85 : Expr Lean.Name :=
  .app 1 1 (.univ 0) (.app 1 1 part14 (.lam 1 1 (.univ 0) part16) part82) part84
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part86 : Expr Lean.Name :=
  .app 0 1 part73 (.app 1 1 part75 part76 (.bvar 3)) (.lam 0 0 (.el (.bvar 3)) (.bvar 0))
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part87 : Expr Lean.Name :=
  .app 0 1 (.pi 0 1 (.el (.bvar 5)) (.univ 0)) part5 (.bvar 0)
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part88 : Expr Lean.Name :=
  .app 1 1 part3 (.lam 1 1 (.univ 0) (.lam 0 1 (.el (.bvar 0)) part4)) (.bvar 1)
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part89 : Expr Lean.Name :=
  .app 0 1 (.pi 0 1 (.el (.bvar 2)) (.univ 0)) part88 (.bvar 0)
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part90 : Expr Lean.Name :=
  .pi 0 0 (.el (.bvar 0)) (.el (.app 0 1 (.univ 0) part89 (.bvar 0)))
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part91 : Expr Lean.Name :=
  .lam 1 0 (.univ 0) (.lam 0 0 (.el (.bvar 0)) (.refl 0 (.bvar 0)))
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part92 : Expr Lean.Name :=
  .app 0 0 (.el (.bvar 4)) (.lam 0 0 (.el (.bvar 3)) (.bvar 0))
      (.app 0 0 (.el (.bvar 4)) part80 (.bvar 0))
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part93 : Expr Lean.Name :=
  .app 0 0 (.el (.app 0 1 (.univ 0) part87 (.bvar 0))) (.app 1 0 part90 part91 (.bvar 3)) part92
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part94 : Expr Lean.Name :=
  .app 0 0 (.el (.bvar 4)) (.lam 0 0 (.el (.bvar 3)) (.bvar 0)) (.bvar 0)
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part95 : Expr Lean.Name :=
  .app 0 0 (.el (.app 0 1 (.univ 0) part87 (.bvar 0))) (.app 1 0 part90 part91 (.bvar 3))
      (.app 0 0 (.el (.bvar 4)) part80 part94)
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part96 : Expr Lean.Name :=
  .pair 0 0 (.el (.app 0 1 (.univ 0) part86 part80)) (.lam 0 0 (.el (.bvar 2)) part93)
      (.lam 0 0 (.el (.bvar 2)) part95)
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part97 : Expr Lean.Name :=
  .pair 0 0 (.el part85) (.lam 0 0 (.el (.bvar 2)) (.bvar 0)) part96
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part98 : Expr Lean.Name :=
  .pair 0 0 (.el (.app 1 1 (.univ 0) part57 part72)) (.lam 0 0 (.el (.bvar 2)) (.bvar 0)) part97
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part99 : Expr Lean.Name :=
  .idRec 1 0 (.bvar 2) (.el part56) part98 (.bvar 1) (.bvar 0)
/-- A subexpression of `proofTerm`, shared to keep the trees small. -/
def part100 : Expr Lean.Name :=
  .lam 1 0 (.el (.app 1 2 (.univ 1) part35 (.bvar 0))) part99
/-- The elaborated value of `HoTT0.isEquiv₀₀_transport₀`, by path induction. -/
def proofTerm : Expr Lean.Name :=
  .lam 1 1 (.univ 0) (.lam 1 1 (.univ 0) part100)
end Extracted
open Extracted

/-- A subexpression of `rawType`, shared to keep the trees small. -/
def part102 : Expr Lean.Name :=
  .app 1 1 part14 (.lam 1 1 (.univ 0) part16) (.code (.pi 0 0 (.el (.bvar 2)) (.el (.bvar 2))))
/-- A subexpression of `rawType` and `raw`, shared to keep the trees small. -/
def part103 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 4)) (.el (.bvar 1))) (.univ 0)
/-- A subexpression of `rawType` and `raw`, shared to keep the trees small. -/
def part104 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.univ 0) part12) predicateTerm (.bvar 3)
/-- A subexpression of `rawType` and `raw`, shared to keep the trees small. -/
def part105 : Expr Lean.Name :=
  .app 0 1 (.univ 0) (.app 1 1 part103 part104 (.bvar 2)) (.bvar 0)
/-- A subexpression of `rawType`, shared to keep the trees small. -/
def part106 : Expr Lean.Name :=
  .lam 0 1 (.pi 0 0 (.el (.bvar 2)) (.el (.bvar 2))) part105
/-- A subexpression of `rawType`, shared to keep the trees small. -/
def part107 : Expr Lean.Name :=
  .pi 1 0 (.el (.app 1 2 (.univ 1) part35 (.bvar 0))) (.el (.app 1 1 (.univ 0) part102 part106))
/-- The elaborated type of HoTTLean's `HoTT0.Identity.toEquiv₀₀`, the comparison of paths with
equivalences. -/
def rawType : Expr Lean.Name :=
  .pi 1 1 (.univ 0) (.pi 1 1 (.univ 0) part107)
/-- A subexpression of `raw`, shared to keep the trees small. -/
def part109 : Expr Lean.Name :=
  .app 1 0 (.pi 0 0 (.el (.bvar 4)) (.el (.bvar 4))) (.app 1 1 part78 part79 (.bvar 2)) (.bvar 0)
/-- A subexpression of `raw`, shared to keep the trees small. -/
def part110 : Expr Lean.Name :=
  .app 0 1 (.univ 0) (.app 1 1 part103 part104 (.bvar 2)) part109
/-- A subexpression of `raw`, shared to keep the trees small. -/
def part111 : Expr Lean.Name :=
  .pi 1 0 (.el (.app 1 2 (.univ 1) part43 (.bvar 0))) (.el part56)
/-- A subexpression of `raw`, shared to keep the trees small. -/
def part112 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.univ 0) part48) proofTerm (.bvar 2)
/-- A subexpression of `raw`, shared to keep the trees small. -/
def part113 : Expr Lean.Name :=
  .app 1 0 (.el part110) (.app 1 1 part111 part112 (.bvar 1)) (.bvar 0)
/-- A subexpression of `raw`, shared to keep the trees small. -/
def part114 : Expr Lean.Name :=
  .lam 1 0 (.el (.app 1 2 (.univ 1) part35 (.bvar 0))) (.pair 0 0 (.el part105) part46 part113)
/-- The elaborated value of `HoTT0.Identity.toEquiv₀₀`. -/
def raw : Expr Lean.Name :=
  .lam 1 1 (.univ 0) (.lam 1 1 (.univ 0) part114)
end SimplicialHoTT.Expanded
