import FromUnivalence
import ExtractedFunext
import test.hott0

open SimplicialHoTT.Funext.Extracted

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

example : Derived.univalence.tp = univalenceType := rfl
example : Derived.funext₀₀.tp = funextType := rfl
example : HoTT0.funext₀₀.tp = funextType := rfl
example : Derived.funext₀₀.val = funextValue := rfl

#print axioms SimplicialHoTT.Funext.Extracted.funextValue
