# Source acknowledgements

## Kan–Quillen model structure

* **The Formal Papers Authors**, [*Formal Papers: A Shared Lean 4 Library and Formalized Paper Corpus*](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819) (2026). Google DeepMind’s PaperLib supplies `SSet.modelCategoryQuillen.instModelCategory`. The horn argument in [Labelled/Frames.lean](Labelled/Frames.lean) adapts the proof in [MinimalTrivialization](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/CategoryTheory/HigherToposAlgebra/ModelEquivalence/MinimalTrivialization.lean). [Apache 2.0](LICENSES/PaperLib.txt).
* **The Tau Ceti contributors**, [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0). PaperLib uses Tau Ceti’s definition of weak equivalence by geometric realization. [Apache 2.0](LICENSES/TauCeti-Mathlib.txt).
* **The Mathlib community**, [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). The two `KanQuillenCompat` modules adapt Joël Riou’s [edge composition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/Quasicategory/CompStruct.lean) and [edge homotopies](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/FundamentalGroupoid/Homotopy.lean) from a later revision. [Apache 2.0](LICENSES/TauCeti-Mathlib.txt).

The selected [PaperLib](vendor/PaperLib) and [Tau Ceti](vendor/TauCeti) modules include compatibility changes for Lean 4.35.0-rc4 and then 4.34.1. The affected files carry modification notices. The links above identify the upstream revisions before these changes.

## Dependent products

[SimplicialPi](SimplicialHoTT/PiClan/SimplicialPi.lean) specializes PaperLib’s adjunction between pullback and dependent product to presheaves on the simplex category. The [vendored module](vendor/PaperLib/CategoryTheory/Closed/LocallyCartesianClosed/Presheaf.lean) uses the construction and proofs from [Presheaf.lean, lines 139–572](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/CategoryTheory/Closed/LocallyCartesianClosed/Presheaf.lean#L139-L572) with narrower imports for Lean 4.34.1. [Apache 2.0](LICENSES/PaperLib.txt).

## HoTTLean

The [HoTTLean contributors](https://github.com/sinhp/HoTTLean) supply the type-theoretic interfaces, syntax and interpretation. Both source revisions use the [Apache 2.0 license](LICENSES/HoTTLean.txt).

* [TYPES2026 at a9344e9f](https://github.com/sinhp/HoTTLean/tree/a9344e9fde264bcf375a0c5ea0f0d370080f9db7) supplies the universe interfaces, the polynomial Π and Σ conversions and the Hurewicz construction. The [polynomial](SimplicialHoTT/Polynomial) and [identity-type](SimplicialHoTT/Hurewicz) ports record the original files. The local polynomial interface accommodates different object and morphism universe levels.
* [31133dd5](https://github.com/sinhp/HoTTLean/tree/31133dd5b25226ea897f8aa5e2e43b61392459eb) supplies the [Russell embeddings](SimplicialHoTT/Hierarchy/Russell.lean), [syntax and tactics](vendor/HoTTLean), and the [unstructured interpreter](vendor/HoTTLean/Model/Unstructured/Interpretation.lean). The syntax ports of `Axioms`, `Basic`, `Inversion` and `Substitution` adjust imports or proofs for Lean 4.34.1. The interpreter also permits separate object and morphism universes. The [comparison expression](SimplicialHoTT/Agreement/RawFrontend.lean) is the elaborated value of [Identity.toEquiv₀₀ and its dependencies](https://github.com/sinhp/HoTTLean/blob/31133dd5b25226ea897f8aa5e2e43b61392459eb/test/hott0.lean#L9-L51). This project supplies a separate [typing and conversion proof](SimplicialHoTT/Agreement/FrontendAgreement.lean).
