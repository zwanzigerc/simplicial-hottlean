import HoTTLean.Syntax.Basic

/-!
# Frontend expansions for HoTTLean's Identity.toEquiv₀₀

The raw syntax trees include all application and pair annotations, with
repeated subexpressions shared. Their values and types are checked against
the unmodified frontend by definitional equality in `tests/frontend/ExactFrontend.lean`.

The trees are the elaborated values and types of `Identity.toEquiv₀₀` and its dependencies,
declared in HoTTLean's `test/hott0.lean` (lines 9–16 and 44–51) at
31133dd5b25226ea897f8aa5e2e43b61392459eb (Apache 2.0, see `LICENSES/HoTTLean.txt`).
-/
open SynthLean
namespace SimplicialHoTT.Expanded
namespace Extracted

def part0 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 3))) (.univ 0)
def part1 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 1))) part0
def sectionType : Expr Lean.Name :=
  .pi 1 1 (.univ 0) (.pi 1 1 (.univ 0) part1)
def part3 : Expr Lean.Name :=
  .pi 0 1 (.el (.bvar 0)) (.pi 0 1 (.el (.bvar 1)) (.univ 0))
def part4 : Expr Lean.Name :=
  .lam 0 1 (.el (.bvar 1)) (.code (.Id 0 (.el (.bvar 2)) (.bvar 1) (.bvar 0)))
def part5 : Expr Lean.Name :=
  .app 1 1 part3 (.lam 1 1 (.univ 0) (.lam 0 1 (.el (.bvar 0)) part4)) (.bvar 4)
def part6 : Expr Lean.Name :=
  .app 0 0 (.el (.bvar 5)) (.bvar 1) (.app 0 0 (.el (.bvar 4)) (.bvar 2) (.bvar 0))
def part7 : Expr Lean.Name :=
  .app 0 1 (.pi 0 1 (.el (.bvar 5)) (.univ 0)) part5 part6
def part8 : Expr Lean.Name :=
  .pi 0 0 (.el (.bvar 3)) (.el (.app 0 1 (.univ 0) part7 (.bvar 0)))
def part9 : Expr Lean.Name :=
  .lam 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 3))) (.code part8)
def part10 : Expr Lean.Name :=
  .lam 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 1))) part9
def sectionTerm : Expr Lean.Name :=
  .lam 1 1 (.univ 0) (.lam 1 1 (.univ 0) part10)
def part12 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 1))) (.univ 0)
def predicateType : Expr Lean.Name :=
  .pi 1 1 (.univ 0) (.pi 1 1 (.univ 0) part12)
def part14 : Expr Lean.Name :=
  .pi 1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) (.univ 0)
def part15 : Expr Lean.Name :=
  .sigma 0 0 (.el (.bvar 1)) (.el (.app 0 1 (.univ 0) (.bvar 1) (.bvar 0)))
def part16 : Expr Lean.Name :=
  .lam 1 1 (.pi 0 1 (.el (.bvar 0)) (.univ 0)) (.code part15)
def part17 : Expr Lean.Name :=
  .app 1 1 part14 (.lam 1 1 (.univ 0) part16) (.code (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 3))))
def part18 : Expr Lean.Name :=
  .app 1 1 part14 (.lam 1 1 (.univ 0) part16) (.code (.pi 0 0 (.el (.bvar 2)) (.el (.bvar 4))))
def part19 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 4)) (.el (.bvar 6))) (.univ 0)
def part20 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 7))) (.univ 0)
def part21 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 5)) (.el (.bvar 1))) part20
def part22 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.univ 0) part1) sectionTerm (.bvar 4)
def part23 : Expr Lean.Name :=
  .app 0 1 part19 (.app 1 1 part21 part22 (.bvar 3)) (.bvar 2)
def part24 : Expr Lean.Name :=
  .app 1 1 part14 (.lam 1 1 (.univ 0) part16) (.app 0 1 (.univ 0) part23 (.bvar 1))
def part25 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 6)) (.el (.bvar 6))) (.univ 0)
def part26 : Expr Lean.Name :=
  .app 0 1 part25 (.app 1 1 part21 part22 (.bvar 5)) (.bvar 1)
def part27 : Expr Lean.Name :=
  .lam 0 1 (.el (.app 0 1 (.univ 0) part23 (.bvar 1))) (.app 0 1 (.univ 0) part26 (.bvar 3))
def part28 : Expr Lean.Name :=
  .lam 0 1 (.pi 0 0 (.el (.bvar 2)) (.el (.bvar 4))) (.app 1 1 (.univ 0) part24 part27)
def part29 : Expr Lean.Name :=
  .lam 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 3))) (.app 1 1 (.univ 0) part18 part28)
def part30 : Expr Lean.Name :=
  .lam 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 1))) (.app 1 1 (.univ 0) part17 part29)
def predicateTerm : Expr Lean.Name :=
  .lam 1 1 (.univ 0) (.lam 1 1 (.univ 0) part30)
def part32 : Expr Lean.Name :=
  .pi 1 2 (.el (.bvar 0)) (.pi 1 2 (.el (.bvar 1)) (.univ 1))
def part33 : Expr Lean.Name :=
  .lam 1 2 (.el (.bvar 1)) (.code (.Id 1 (.el (.bvar 2)) (.bvar 1) (.bvar 0)))
def part34 : Expr Lean.Name :=
  .lam 2 2 (.univ 1) (.lam 1 2 (.el (.bvar 0)) part33)
def part35 : Expr Lean.Name :=
  .app 1 2 (.pi 1 2 (.univ 0) (.univ 1)) (.app 2 2 part32 part34 (.code (.univ 0))) (.bvar 1)
def part36 : Expr Lean.Name :=
  .pi 1 0 (.el (.app 1 2 (.univ 1) part35 (.bvar 0))) (.pi 0 0 (.el (.bvar 2)) (.el (.bvar 2)))
def transportType : Expr Lean.Name :=
  .pi 1 1 (.univ 0) (.pi 1 1 (.univ 0) part36)
def part38 : Expr Lean.Name :=
  .idRec 1 0 (.bvar 3) (.el (.bvar 1)) (.bvar 0) (.bvar 2) (.bvar 1)
def part39 : Expr Lean.Name :=
  .lam 1 0 (.el (.app 1 2 (.univ 1) part35 (.bvar 0))) (.lam 0 0 (.el (.bvar 2)) part38)
def transportTerm : Expr Lean.Name :=
  .lam 1 1 (.univ 0) (.lam 1 1 (.univ 0) part39)
def part41 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 3)) (.el (.bvar 1))) (.univ 0)
def part42 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.univ 0) part12) predicateTerm (.bvar 2)
def part43 : Expr Lean.Name :=
  .app 1 2 (.pi 1 2 (.univ 0) (.univ 1)) (.app 2 2 part32 part34 (.code (.univ 0))) (.bvar 3)
def part44 : Expr Lean.Name :=
  .pi 1 0 (.el (.app 1 2 (.univ 1) part43 (.bvar 0))) (.pi 0 0 (.el (.bvar 4)) (.el (.bvar 2)))
def part45 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.univ 0) part36) transportTerm (.bvar 2)
def part46 : Expr Lean.Name :=
  .app 1 0 (.pi 0 0 (.el (.bvar 3)) (.el (.bvar 3))) (.app 1 1 part44 part45 (.bvar 1)) (.bvar 0)
def part47 : Expr Lean.Name :=
  .app 0 1 (.univ 0) (.app 1 1 part41 part42 (.bvar 1)) part46
def part48 : Expr Lean.Name :=
  .pi 1 0 (.el (.app 1 2 (.univ 1) part35 (.bvar 0))) (.el part47)
def proofType : Expr Lean.Name :=
  .pi 1 1 (.univ 0) (.pi 1 1 (.univ 0) part48)
def part50 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 5)) (.el (.bvar 1))) (.univ 0)
def part51 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.univ 0) part12) predicateTerm (.bvar 4)
def part52 : Expr Lean.Name :=
  .app 1 2 (.pi 1 2 (.univ 0) (.univ 1)) (.app 2 2 part32 part34 (.code (.univ 0))) (.bvar 5)
def part53 : Expr Lean.Name :=
  .pi 1 0 (.el (.app 1 2 (.univ 1) part52 (.bvar 0))) (.pi 0 0 (.el (.bvar 6)) (.el (.bvar 2)))
def part54 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.univ 0) part36) transportTerm (.bvar 4)
def part55 : Expr Lean.Name :=
  .app 1 0 (.pi 0 0 (.el (.bvar 5)) (.el (.bvar 3))) (.app 1 1 part53 part54 (.bvar 1)) (.bvar 0)
def part56 : Expr Lean.Name :=
  .app 0 1 (.univ 0) (.app 1 1 part50 part51 (.bvar 1)) part55
def part57 : Expr Lean.Name :=
  .app 1 1 part14 (.lam 1 1 (.univ 0) part16) (.code (.pi 0 0 (.el (.bvar 3)) (.el (.bvar 4))))
def part58 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 5)) (.el (.bvar 6))) (.univ 0)
def part59 : Expr Lean.Name :=
  .app 1 0 (.pi 0 0 (.el (.bvar 5)) (.el (.bvar 6))) (.app 1 1 part53 part54 (.bvar 4)) (.refl 1 (.bvar 4))
def part60 : Expr Lean.Name :=
  .app 0 1 part58 (.app 1 1 part21 part22 (.bvar 4)) part59
def part61 : Expr Lean.Name :=
  .app 1 1 part14 (.lam 1 1 (.univ 0) part16) (.app 0 1 (.univ 0) part60 (.bvar 1))
def part62 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 6)) (.el (.bvar 7))) (.univ 0)
def part63 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 8))) (.univ 0)
def part64 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 6)) (.el (.bvar 1))) part63
def part65 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.univ 0) part1) sectionTerm (.bvar 5)
def part66 : Expr Lean.Name :=
  .app 0 1 part62 (.app 1 1 part64 part65 (.bvar 5)) (.bvar 1)
def part67 : Expr Lean.Name :=
  .app 1 2 (.pi 1 2 (.univ 0) (.univ 1)) (.app 2 2 part32 part34 (.code (.univ 0))) (.bvar 6)
def part68 : Expr Lean.Name :=
  .pi 1 0 (.el (.app 1 2 (.univ 1) part67 (.bvar 0))) (.pi 0 0 (.el (.bvar 7)) (.el (.bvar 2)))
def part69 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.univ 0) part36) transportTerm (.bvar 5)
def part70 : Expr Lean.Name :=
  .app 1 0 (.pi 0 0 (.el (.bvar 6)) (.el (.bvar 7))) (.app 1 1 part68 part69 (.bvar 5)) (.refl 1 (.bvar 5))
def part71 : Expr Lean.Name :=
  .lam 0 1 (.el (.app 0 1 (.univ 0) part60 (.bvar 1))) (.app 0 1 (.univ 0) part66 part70)
def part72 : Expr Lean.Name :=
  .lam 0 1 (.pi 0 0 (.el (.bvar 3)) (.el (.bvar 4))) (.app 1 1 (.univ 0) part61 part71)
def part73 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 4)) (.el (.bvar 5))) (.univ 0)
def part74 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 1)) (.el (.bvar 6))) (.univ 0)
def part75 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 4)) (.el (.bvar 1))) part74
def part76 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.univ 0) part1) sectionTerm (.bvar 3)
def part77 : Expr Lean.Name :=
  .app 1 2 (.pi 1 2 (.univ 0) (.univ 1)) (.app 2 2 part32 part34 (.code (.univ 0))) (.bvar 4)
def part78 : Expr Lean.Name :=
  .pi 1 0 (.el (.app 1 2 (.univ 1) part77 (.bvar 0))) (.pi 0 0 (.el (.bvar 5)) (.el (.bvar 2)))
def part79 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.univ 0) part36) transportTerm (.bvar 3)
def part80 : Expr Lean.Name :=
  .app 1 0 (.pi 0 0 (.el (.bvar 4)) (.el (.bvar 5))) (.app 1 1 part78 part79 (.bvar 3)) (.refl 1 (.bvar 3))
def part81 : Expr Lean.Name :=
  .app 0 1 part73 (.app 1 1 part75 part76 (.bvar 3)) part80
def part82 : Expr Lean.Name :=
  .app 0 1 (.univ 0) part81 (.lam 0 0 (.el (.bvar 3)) (.bvar 0))
def part83 : Expr Lean.Name :=
  .app 0 1 part58 (.app 1 1 part21 part22 (.bvar 4)) (.bvar 1)
def part84 : Expr Lean.Name :=
  .lam 0 1 (.el part82) (.app 0 1 (.univ 0) part83 part59)
def part85 : Expr Lean.Name :=
  .app 1 1 (.univ 0) (.app 1 1 part14 (.lam 1 1 (.univ 0) part16) part82) part84
def part86 : Expr Lean.Name :=
  .app 0 1 part73 (.app 1 1 part75 part76 (.bvar 3)) (.lam 0 0 (.el (.bvar 3)) (.bvar 0))
def part87 : Expr Lean.Name :=
  .app 0 1 (.pi 0 1 (.el (.bvar 5)) (.univ 0)) part5 (.bvar 0)
def part88 : Expr Lean.Name :=
  .app 1 1 part3 (.lam 1 1 (.univ 0) (.lam 0 1 (.el (.bvar 0)) part4)) (.bvar 1)
def part89 : Expr Lean.Name :=
  .app 0 1 (.pi 0 1 (.el (.bvar 2)) (.univ 0)) part88 (.bvar 0)
def part90 : Expr Lean.Name :=
  .pi 0 0 (.el (.bvar 0)) (.el (.app 0 1 (.univ 0) part89 (.bvar 0)))
def part91 : Expr Lean.Name :=
  .lam 1 0 (.univ 0) (.lam 0 0 (.el (.bvar 0)) (.refl 0 (.bvar 0)))
def part92 : Expr Lean.Name :=
  .app 0 0 (.el (.bvar 4)) (.lam 0 0 (.el (.bvar 3)) (.bvar 0)) (.app 0 0 (.el (.bvar 4)) part80 (.bvar 0))
def part93 : Expr Lean.Name :=
  .app 0 0 (.el (.app 0 1 (.univ 0) part87 (.bvar 0))) (.app 1 0 part90 part91 (.bvar 3)) part92
def part94 : Expr Lean.Name :=
  .app 0 0 (.el (.bvar 4)) (.lam 0 0 (.el (.bvar 3)) (.bvar 0)) (.bvar 0)
def part95 : Expr Lean.Name :=
  .app 0 0 (.el (.app 0 1 (.univ 0) part87 (.bvar 0))) (.app 1 0 part90 part91 (.bvar 3)) (.app 0 0 (.el (.bvar 4)) part80 part94)
def part96 : Expr Lean.Name :=
  .pair 0 0 (.el (.app 0 1 (.univ 0) part86 part80)) (.lam 0 0 (.el (.bvar 2)) part93) (.lam 0 0 (.el (.bvar 2)) part95)
def part97 : Expr Lean.Name :=
  .pair 0 0 (.el part85) (.lam 0 0 (.el (.bvar 2)) (.bvar 0)) part96
def part98 : Expr Lean.Name :=
  .pair 0 0 (.el (.app 1 1 (.univ 0) part57 part72)) (.lam 0 0 (.el (.bvar 2)) (.bvar 0)) part97
def part99 : Expr Lean.Name :=
  .idRec 1 0 (.bvar 2) (.el part56) part98 (.bvar 1) (.bvar 0)
def part100 : Expr Lean.Name :=
  .lam 1 0 (.el (.app 1 2 (.univ 1) part35 (.bvar 0))) part99
def proofTerm : Expr Lean.Name :=
  .lam 1 1 (.univ 0) (.lam 1 1 (.univ 0) part100)
end Extracted
open Extracted

def part102 : Expr Lean.Name :=
  .app 1 1 part14 (.lam 1 1 (.univ 0) part16) (.code (.pi 0 0 (.el (.bvar 2)) (.el (.bvar 2))))
def part103 : Expr Lean.Name :=
  .pi 0 1 (.pi 0 0 (.el (.bvar 4)) (.el (.bvar 1))) (.univ 0)
def part104 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.univ 0) part12) predicateTerm (.bvar 3)
def part105 : Expr Lean.Name :=
  .app 0 1 (.univ 0) (.app 1 1 part103 part104 (.bvar 2)) (.bvar 0)
def part106 : Expr Lean.Name :=
  .lam 0 1 (.pi 0 0 (.el (.bvar 2)) (.el (.bvar 2))) part105
def part107 : Expr Lean.Name :=
  .pi 1 0 (.el (.app 1 2 (.univ 1) part35 (.bvar 0))) (.el (.app 1 1 (.univ 0) part102 part106))
def rawType : Expr Lean.Name :=
  .pi 1 1 (.univ 0) (.pi 1 1 (.univ 0) part107)
def part109 : Expr Lean.Name :=
  .app 1 0 (.pi 0 0 (.el (.bvar 4)) (.el (.bvar 4))) (.app 1 1 part78 part79 (.bvar 2)) (.bvar 0)
def part110 : Expr Lean.Name :=
  .app 0 1 (.univ 0) (.app 1 1 part103 part104 (.bvar 2)) part109
def part111 : Expr Lean.Name :=
  .pi 1 0 (.el (.app 1 2 (.univ 1) part43 (.bvar 0))) (.el part56)
def part112 : Expr Lean.Name :=
  .app 1 1 (.pi 1 1 (.univ 0) part48) proofTerm (.bvar 2)
def part113 : Expr Lean.Name :=
  .app 1 0 (.el part110) (.app 1 1 part111 part112 (.bvar 1)) (.bvar 0)
def part114 : Expr Lean.Name :=
  .lam 1 0 (.el (.app 1 2 (.univ 1) part35 (.bvar 0))) (.pair 0 0 (.el part105) part46 part113)
def raw : Expr Lean.Name :=
  .lam 1 1 (.univ 0) (.lam 1 1 (.univ 0) part114)
end SimplicialHoTT.Expanded
