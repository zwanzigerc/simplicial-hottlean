# Vendored libraries

PaperLib, Tau Ceti and HoTTLean keep their upstream module names. KanQuillenCompat holds
extracts of two Mathlib modules under module names of this package, because the Mathlib names
belong to the pinned Mathlib. A file changed here carries a notice at the top saying what changed;
every other file is byte-identical to the upstream revision below. License texts are in
`LICENSES/` at the package root; the credits are in `THIRD_PARTY.md`.

| Folder | Upstream | Revision | License | Modules | With a notice |
|---|---|---|---|---|---|
| `PaperLib/` | Google DeepMind, [Formal Papers](https://github.com/google-deepmind/formal-papers) | 6fbdced1be1cb1154052f19f5ca64052e32dc819 | Apache 2.0, `LICENSES/PaperLib.txt` | 14 | 9 |
| `TauCeti/` | [Tau Ceti](https://github.com/TauCetiProject/TauCeti) | d91980bdc255e6e50506be147ad9bcb88eb9fcc0 | Apache 2.0, `LICENSES/TauCeti-Mathlib.txt` | 118 | 16 |
| `KanQuillenCompat/` | [Mathlib](https://github.com/leanprover-community/mathlib4), extracts | fc4f59e577feb1a4956671bc04ac18aaaf8cd842 | Apache 2.0, `LICENSES/TauCeti-Mathlib.txt` | 2 | 2 |
| `HoTTLean/` | [HoTTLean](https://github.com/sinhp/HoTTLean) | 31133dd5b25226ea897f8aa5e2e43b61392459eb | Apache 2.0, `LICENSES/HoTTLean.txt` | 12 | 7 |

* **PaperLib** supplies the Kan–Quillen model structure on simplicial sets
  (`SSet.modelCategoryQuillen`) and the dependent products of presheaves
  (`CategoryTheory/Closed/LocallyCartesianClosed/Presheaf.lean`, lines 139–572 of the upstream
  file).
* **Tau Ceti** supplies every module outside Mathlib and PaperLib that the vendored PaperLib
  imports, including the definition of weak equivalences by geometric realization.
* **KanQuillenCompat** holds parts of two modules by Joël Riou that Mathlib has at fc4f59e5, a
  later revision than the pinned Mathlib: edge composition
  (`Mathlib/AlgebraicTopology/Quasicategory/CompStruct.lean`) and edges of simplicial homotopies
  (`Mathlib/AlgebraicTopology/SimplicialSet/FundamentalGroupoid/Homotopy.lean`). Three Tau Ceti
  modules import them; upstream Tau Ceti imports the Mathlib modules instead.
* **HoTTLean** holds the syntax, its tactics, the unstructured universes
  (`Model/Unstructured/UnstructuredUniverse.lean`), their Russell embeddings
  (`Model/Unstructured/UHom.lean`) and the unstructured interpreter at 31133dd5. The interpreter
  imports `HoTTLean.Model.Unstructured.UHom`, which imports
  `HoTTLean.Model.Unstructured.UnstructuredUniverse`; no vendored HoTTLean module imports a module
  of this package. Where upstream imports `HoTTLean.ForMathlib`, the vendored modules import Mathlib
  modules instead, and `UnstructuredUniverse.lean` and `UHom.lean` copy the declarations they use
  from `ForMathlib.lean`. The interpreter's notice lists its changes, including the separate object
  and morphism universes (`tests/frontend/size-only.patch`).

## Files with a notice

* PaperLib: `AlgebraicTopology/SimplicialSet/MinimalKan.lean`,
  `CategoryTheory/Closed/LocallyCartesianClosed/Presheaf.lean`, and in
  `CategoryTheory/HigherToposAlgebra/`: `CellPushout.lean`, `RealizationCW.lean`,
  `RealizationPullback.lean`, `ModelEquivalence/AnodyneWeakEquiv.lean`,
  `ModelEquivalence/MinimalFibration.lean`, `ModelEquivalence/RealizationPullback.lean`,
  `ModelEquivalence/RealizationTopology.lean`.
* Tau Ceti: `Algebra/BigOperators/Finset/PartialSum.lean`, `AlgebraicTopology/Disk.lean`,
  `AlgebraicTopology/FundamentalGroup/Basic.lean`, `AlgebraicTopology/Quasicategory/Core.lean`,
  `AlgebraicTopology/SimplicialSet/Nerve/SingleObj.lean`,
  `AlgebraicTopology/SimplicialSet/PiZero.lean`,
  `AlgebraicTopology/SimplicialSet/RealizationPiZero.lean`,
  `AlgebraicTopology/SimplicialSet/StdSimplex.lean`, `AlgebraicTopology/SimplicialSet/TopAdj.lean`,
  `AlgebraicTopology/TopologicalSimplex.lean`, `CategoryTheory/Groupoid/SingleObj.lean`,
  `Data/Fin/Basic.lean`, `Topology/Homotopy/HomotopyGroup/Homotopy.lean`,
  `Topology/Homotopy/HomotopyGroup/LoopSpace.lean`, `Topology/Homotopy/Lifting/OpenBox.lean`,
  `Topology/Homotopy/SerreFibration/Exact.lean`.
* KanQuillenCompat: both files.
* HoTTLean: `Model/Unstructured/Interpretation.lean`, `Model/Unstructured/UHom.lean`,
  `Model/Unstructured/UnstructuredUniverse.lean`, `Syntax/Axioms.lean`, `Syntax/Basic.lean`,
  `Syntax/Inversion.lean`, `Syntax/Substitution.lean`.
