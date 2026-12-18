# Simplicial HoTTLean

A Lean formalization of the univalent simplicial set model for HoTTLean. Contexts are Kan complexes, display maps are Kan fibrations, and a labelled universe classifies fibrations whose fibres in every simplicial degree have cardinality below a chosen cutoff.

The main theorem [`SimplicialHoTT.Direct.frontend_sound`](SimplicialHoTT/Direct/Agreement.lean) interprets the syntax with one univalence declaration. Its comparison map is HoTTLean’s expanded `Identity.toEquiv₀₀`. The construction supplies the univalence witness by proving that the comparison defined by identity elimination has two inverses up to homotopy.

## Build and check

Install [elan](https://github.com/leanprover/elan), Git and Python 3. From the repository root, run

```sh
python3 scripts/check.py --cache
```

This downloads the cache for the Mathlib imports, builds the library, regenerates the frontend conversion proof and the function extensionality certificates for byte comparison and audits the axioms of every declaration in the library and the vendored modules. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`, listed once in [StandardAxioms](tests/SimplicialHoTTTest/StandardAxioms.lean); `lake test` builds the test library, which checks the main results against that list. Use `python3 scripts/check.py --replay` for additional kernel replay with each module’s imports loaded. For subsequent builds, use `lake build`.

The main build pins Lean 4.34.1 and Mathlib in [lake-manifest.json](lake-manifest.json). All other Lean sources needed for the model are in this repository. A [separate check](tests/frontend/README.md) compares the syntax with the original HoTTLean frontend on Lean 4.25.0-rc2.

## Scope of the theorem

* The geometric construction works at a single inaccessible cardinal. The [universe hierarchy](SimplicialHoTT/Univalence/SimplicialTower.lean) takes a strictly increasing sequence of inaccessible cardinals in one Lean universe as input. The soundness theorem is quantified over this input. It does not assert that the sequence exists.
* The tower is indexed by the natural numbers. The [interpreter](SimplicialHoTT/Interpretation/SimplicialInterpretation.lean) uses its first four levels, following the pinned syntax. The interpreter port separates the universe of objects from that of morphisms. The [upstream patch](tests/frontend/size-only.patch) isolates this size change.
* The [signature](SimplicialHoTT/Interpretation/FrontendUnivalence.lean) asserts univalence at the bottom level. It has no function extensionality constant. The [mixed-level construction](SimplicialHoTT/Univalence/MixedUnivalence.lean) gives a semantic univalence term for each pair of levels `i < j`.
* The agreement proof checks the extracted expression and its typing independently. Direct references to the original frontend record retain its stored typing derivation and the associated injectivity axioms. The [upstream test](tests/frontend/PinnedBridge.lean) makes that distinction explicit.

## Reading the construction

All names in the table are relative to `SimplicialHoTT` unless a different namespace is given.

| Result | Lean entry point |
| --- | --- |
| Classification and strict realignment of small Kan fibrations | [`Labelled.universal_iff`](SimplicialHoTT/Simplicial/Universe/Classification.lean), [`Labelled.realign`](SimplicialHoTT/Simplicial/Universe/Realignment.lean) |
| The dependent product right adjoint preserves fibrations in the slice | [`ClanPresentation.ssetPi_map_fibration`](SimplicialHoTT/Simplicial/Clan/SimplicialPi.lean) |
| Equivalence extension and Kan fibrancy of the code space | [`equivalenceExtension`](SimplicialHoTT/Simplicial/Univalence/Deformation.lean), [`Direct.universe_kan`](SimplicialHoTT/Simplicial/Univalence/UniverseKan.lean) |
| Bi-inverse data over pairs of codes and the weak equivalence of reflexivity | [`WitnessObject.pair_fibration`](SimplicialHoTT/Simplicial/Univalence/PairFibration.lean), [`WitnessObject.refl_weak`](SimplicialHoTT/Simplicial/Univalence/Univalence.lean) |
| HoTTLean’s polynomial Π and Σ and Hurewicz identity types | [CardinalFormers](SimplicialHoTT/Univalence/CardinalFormers.lean), [CardinalIdentity](SimplicialHoTT/Univalence/CardinalIdentity.lean) |
| Univalence for the J-defined comparison over pairs of codes | [`Direct.univalence`](SimplicialHoTT/Direct/Univalence.lean) |
| Equality of the interpreted frontend comparison with the semantic map, and soundness | [`Direct.toEquiv_agreement`, `Direct.frontend_sound`, `Direct.univalence_value`](SimplicialHoTT/Direct/Agreement.lean) |

To inspect the statements in Lean, import the single entry point.

```lean
import SimplicialHoTT

#check SimplicialHoTT.Direct.universe_kan
#check SimplicialHoTT.Direct.univalence
#check SimplicialHoTT.Direct.toEquiv_agreement
#print axioms SimplicialHoTT.Direct.frontend_sound
```

## Sources and license

The model uses Google DeepMind’s PaperLib for the Kan–Quillen model structure and dependent products of presheaves. It also uses Tau Ceti, Mathlib and the syntax and semantics of HoTTLean. The [source acknowledgements](THIRD_PARTY.md) give the revisions, modifications and license texts. This project is distributed under the [Apache License 2.0](LICENSE).
