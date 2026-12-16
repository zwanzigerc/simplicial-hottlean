# Vendored libraries

Each library keeps its upstream module names. Files changed here carry a notice at the top saying what
changed; every other file is byte-identical to the upstream revision named below. Licence texts are in
[`../LICENSES`](../LICENSES); the credits are in [`../THIRD_PARTY.md`](../THIRD_PARTY.md).

| Folder | Upstream | Revision | Licence | Modules | With a notice |
|---|---|---|---|---|---|
| `PaperLib/` | Google DeepMind, [Formal Papers](https://github.com/google-deepmind/formal-papers) | 6fbdced1be1cb1154052f19f5ca64052e32dc819 | Apache 2.0, `LICENSES/PaperLib.txt` | 14 | 9 |
| `TauCeti/` | [Tau Ceti](https://github.com/TauCetiProject/TauCeti) | d91980bdc255e6e50506be147ad9bcb88eb9fcc0 | Apache 2.0, `LICENSES/TauCeti-Mathlib.txt` | 118 | 16 |
| `KanQuillenCompat/` | [Mathlib](https://github.com/leanprover-community/mathlib4), extracted | fc4f59e577feb1a4956671bc04ac18aaaf8cd842 | Apache 2.0, `LICENSES/TauCeti-Mathlib.txt` | 2 | 2 |
| `HoTTLean/` | [HoTTLean](https://github.com/sinhp/HoTTLean) | 31133dd5b25226ea897f8aa5e2e43b61392459eb | Apache 2.0, `LICENSES/HoTTLean.txt` | 10 | 5 |

* **PaperLib** supplies the Kan–Quillen model structure on simplicial sets
  (`SSet.modelCategoryQuillen`) and the dependent products of presheaves
  (`CategoryTheory/Closed/LocallyCartesianClosed/Presheaf.lean`, lines 139–572 of the upstream file).
  The changes adapt imports and proofs to Lean 4.34.1 and Mathlib d13f23b7.
* **Tau Ceti** supplies every module that the vendored PaperLib imports beyond Mathlib, including the
  definition of weak equivalences by geometric realization. The changes adapt imports and proofs.
* **KanQuillenCompat** holds two Mathlib modules by Joël Riou from a later revision than the pinned
  Mathlib: edge composition (`Mathlib/AlgebraicTopology/Quasicategory/CompStruct.lean`) and edge
  homotopies (`Mathlib/AlgebraicTopology/SimplicialSet/FundamentalGroupoid/Homotopy.lean`). Delete
  them, and revert the Tau Ceti imports that point here, when Mathlib is updated.
* **HoTTLean** holds the syntax, its tactics and the unstructured interpreter at 31133dd5. The
  interpreter imports three modules of this package that port upstream files at the same revision
  (`SimplicialHoTT.Hierarchy.Russell` from `Model/Unstructured/UHom.lean`, and through it
  `Hurewicz.IdInterface` and `Polynomial.Unstructured` from `Model/Unstructured/UnstructuredUniverse.lean`);
  its notice records this. The other changes adapt the syntax to Lean 4.34.1 and separate the object
  and morphism universes (`../tests/frontend/size-only.patch`).
