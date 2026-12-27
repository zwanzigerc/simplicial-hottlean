# Simplicial HoTTLean

A Lean formalization of the univalent simplicial set model for HoTTLean. Contexts are Kan complexes, display maps are Kan fibrations, and a labelled universe classifies fibrations whose fibres in every simplicial degree have cardinality below a chosen cutoff.

The [main theorem](SimplicialHoTT/Direct/Closed.lean), `SimplicialHoTT.Direct.univ_frontend_sound`, proves soundness for HoTTLean’s four universe levels with a single declaration asserting univalence at level 0. The model lives in `SSet.{4}` and the theorem has no hypotheses. Lean supplies the four inaccessible cardinals used in the construction.

The proof identifies HoTTLean’s expanded `Identity.toEquiv₀₀` with the comparison from paths of codes to equivalences defined by identity elimination. It constructs a left and a right inverse up to homotopy for this comparison. Function extensionality follows from univalence by a derivation in HoTTLean’s syntax.

For a variable sequence of inaccessible cardinals, see [`Direct.frontend_sound`](SimplicialHoTT/Direct/Agreement.lean). The [structured interpreter](interop/pr178/README.md) gives the corresponding results for HoTTLean PR #178. The [migration tables](docs/README.md) track renamed modules and declarations.

## Main results

| Result | Declaration | File |
|---|---|---|
| Classification and strict realignment of small Kan fibrations | `SimplicialHoTT.Labelled.universal_iff`, `SimplicialHoTT.Labelled.realign` | `SimplicialHoTT/Simplicial/Universe/Classification.lean`, `SimplicialHoTT/Simplicial/Universe/Realignment.lean` |
| The dependent product along a Kan fibration preserves fibrations in the slice | `SimplicialHoTT.ClanPresentation.ssetPi_map_fibration` | `SimplicialHoTT/Simplicial/Clan/SimplicialPi.lean` |
| Equivalence extension, and Kan fibrancy of the labelled universe | `SimplicialHoTT.equivalenceExtension`, `SimplicialHoTT.Direct.universe_kan` | `SimplicialHoTT/Simplicial/Univalence/Deformation.lean`, `SimplicialHoTT/Simplicial/Univalence/UniverseKan.lean` |
| The object of bi-inverse data over pairs of codes is a Kan fibration over them, and its reflexivity section is a weak equivalence | `SimplicialHoTT.WitnessObject.pair_fibration`, `SimplicialHoTT.WitnessObject.refl_weak` | `SimplicialHoTT/Simplicial/Univalence/PairFibration.lean`, `SimplicialHoTT/Simplicial/Univalence/Univalence.lean` |
| HoTTLean’s polynomial Π and Σ and Hurewicz identity types at cardinal cutoffs: the generic maps for Π and Σ are classified, and the endpoint map of vertical paths is a κ-small Kan fibration | `SimplicialHoTT.Classifier.pi_square`, `SimplicialHoTT.Classifier.sigma_square`, `SimplicialHoTT.Classifier.small_endpoints` | `SimplicialHoTT/Univalence/CardinalFormers.lean`, `SimplicialHoTT/Univalence/CardinalIdentity.lean` |
| Univalence for the comparison defined by identity elimination, over pairs of codes | `SimplicialHoTT.Direct.univalence` | `SimplicialHoTT/Direct/Univalence.lean` |
| Soundness for the univalence signature over any tower of universe levels in Kan complexes of the length that the syntax needs. The explicit hypothesis is the univalence criterion at level 0 (`Bridge`): the object of bi-inverse data over the pairs of codes exists, is a Kan fibration over them, and its reflexivity section is a weak equivalence | `SimplicialHoTT.KanUniverseTower.frontend_sound` | `SimplicialHoTT/Interpretation/FrontendUnivalence.lean` |
| For the labelled universes at any strictly increasing sequence of inaccessible cardinals in one universe (`Cutoffs`): the interpreted frontend comparison is the semantic one, the interpretation is sound for the univalence signature, and the univalence constant denotes the semantic witness | `SimplicialHoTT.Direct.toEquiv_agreement`, `SimplicialHoTT.Direct.frontend_sound`, `SimplicialHoTT.Direct.univalence_value` | `SimplicialHoTT/Direct/Agreement.lean` |
| For the same universes, the interpretation of the function extensionality term derived from univalence | `SimplicialHoTT.Direct.funext₀₀` | `SimplicialHoTT/Direct/Funext.lean` |
| The results of the two preceding rows with no hypotheses, for the labelled universes at the inaccessible cardinals `Cardinal.univ.{i, 4}`, `i < 4` | `SimplicialHoTT.Direct.univ_toEquiv_agreement`, `SimplicialHoTT.Direct.univ_frontend_sound`, `SimplicialHoTT.Direct.univ_univalence_value`, `SimplicialHoTT.Direct.univFunext₀₀` | `SimplicialHoTT/Direct/Closed.lean` |
| A negative control: no level of a tower of discrete universes satisfies the univalence criterion, so the criterion does not follow from the interface of towers | `SimplicialHoTT.DiscreteTower.isEmpty_bridge`, `SimplicialHoTT.DiscreteTower.bridge_independent` | `tests/SimplicialHoTTTest/DiscreteTower.lean` |

To inspect the statements in Lean, import the single entry point. The negative control is in the test library (`import SimplicialHoTTTest.DiscreteTower`).

```lean
import SimplicialHoTT

#check SimplicialHoTT.Direct.universe_kan
#check SimplicialHoTT.Direct.univalence
#check SimplicialHoTT.Direct.toEquiv_agreement
#check SimplicialHoTT.KanUniverseTower.core_sound
#check SimplicialHoTT.KanUniverseTower.frontend_sound
#check SimplicialHoTT.Operations.nonempty_bridge_iff
#check SimplicialHoTT.Direct.univ_frontend_sound
#check SimplicialHoTT.Direct.univFunext₀₀_tp
#print axioms SimplicialHoTT.Direct.frontend_sound
#print axioms SimplicialHoTT.Direct.univ_frontend_sound
```

## Scope of the theorem

* The geometric construction works at a single inaccessible cardinal. The [universe hierarchy](SimplicialHoTT/Univalence/SimplicialTower.lean) takes a strictly increasing sequence of inaccessible cardinals in one Lean universe (`Cutoffs`) as input. The results for this hierarchy, among them `Direct.toEquiv_agreement`, `Direct.frontend_sound`, `Direct.univalence_value` and `Direct.funext₀₀`, are quantified over this input. They do not assert that the sequence exists, and Lean does not provide one.
* The tower is indexed by the natural numbers. The [interpreter](SimplicialHoTT/Interpretation/SimplicialInterpretation.lean) uses its first four levels, following the pinned syntax. The interpreter port separates the universe of objects from that of morphisms. The [upstream patch](tests/frontend/size-only.patch) isolates this size change.
* Four inaccessible cardinals are enough for these levels, and [Lean provides four](SimplicialHoTT/Univalence/UniverseCutoffs.lean) in `Cardinal.{4}`: `Cardinal.univ.{i, 4}` for `i < 4`. The results of [Direct/Closed](SimplicialHoTT/Direct/Closed.lean), among them `Direct.univ_frontend_sound` and `Direct.univFunext₀₀`, are for the tower at these cutoffs and need no hypothesis. The model lives in `SSet.{4}`. Its level `i` classifies the Kan fibrations whose fibres in every simplicial degree are in bijection with types in `Type i`.
* Every [tower](SimplicialHoTT/Univalence/KanTower.lean) `T : KanUniverseTower univMax` interprets the syntax without constants (`KanUniverseTower.core_sound`). For the univalence signature, `KanUniverseTower.frontend_sound` also takes `b : Bridge (T.ops 0)`. By [`Operations.nonempty_bridge_iff`](SimplicialHoTT/Univalence/SimplicialUnivalence.lean), such a bridge exists exactly when the comparison at level 0 has bi-inverse data over pairs of codes. The [direct presentation](SimplicialHoTT/Direct/Univalence.lean) provides a bridge at every inaccessible cutoff.
* The [discrete tower](tests/SimplicialHoTTTest/DiscreteTower.lean) has Π, Σ, identity types and successor embeddings. Its comparison lacks bi-inverse data at every level (`DiscreteTower.isEmpty_univalence`). This proves that the tower axioms alone do not imply the bridge criterion. Whether the interpreted univalence type in this tower has a closed term is a separate question.
* The [signature](SimplicialHoTT/Interpretation/FrontendUnivalence.lean) asserts univalence at the bottom level. It has no function extensionality constant. The [mixed-level construction](SimplicialHoTT/Univalence/MixedUnivalence.lean) gives a semantic univalence term for each pair of levels `i < j`.
* The agreement proof checks the extracted expression and its typing independently. Direct references to the original frontend record retain its stored typing derivation and the associated injectivity axioms. The [upstream test](tests/frontend/PinnedBridge.lean) makes that distinction explicit.

## Organization

| Folder | Contents |
|---|---|
| `SimplicialHoTT/Clan` | Π-clans presented in an ambient category, and their universes. |
| `SimplicialHoTT/NaturalModel` | Towers of HoTTLean universes, and Π, Σ and identity types from polynomial and Hurewicz data. |
| `SimplicialHoTT/Syntax` | HoTTLean expressions for the frontend comparison and for function extensionality, their judgmental normal forms, and the statement of soundness. |
| `SimplicialHoTT/Simplicial` | The Π-clan of Kan complexes; the labelled universe, its classification and realignment; path types; bi-invertible maps over a base; Kan fibrancy and univalence of the labelled universe. |
| `SimplicialHoTT/Univalence` | Universe levels and towers of levels in Kan complexes, without size conditions; classifiers at variable cutoffs as instances of them, the tower and its type formers, and the comparison defined by identity elimination with its inverses; four inaccessible cutoffs in one universe, which need no hypothesis. |
| `SimplicialHoTT/Interpretation` | HoTTLean’s interpretation on the tower and its agreement with the semantic constructions. |
| `SimplicialHoTT/Direct` | The results for the classifiers given by the labelled universes themselves, at any sequence of cutoffs and, with no hypotheses, at the four cutoffs that Lean provides. |
| `SimplicialHoTT/Proposals` | Discrete lifting data against the Kan–Quillen generators, part of a proposal; no module outside `Proposals` uses them. |
| `tests` | The test library `SimplicialHoTTTest`, the audit and kernel replay run by `scripts/check.py`, in `tests/funext` the printer of the model’s univalence statement used by `scripts/funext/generate.py`, and in `tests/frontend` the checks on HoTTLean’s pinned Lean release. |
| `interop/pr178` | A separate Lake project that interprets the model with the structured interpreter of [HoTTLean pull request #178](https://github.com/sinhp/HoTTLean/pull/178); [docs/PR178.md](docs/PR178.md) pairs the notions of the two. |
| `scripts` | The checks, and the generators of the certificates in `SimplicialHoTT/Syntax`. |
| `docs` | Tables of renamed and moved modules and declarations, and the correspondence with pull request #178. |
| `vendor` | Vendored libraries; see [vendor/README.md](vendor/README.md). |

`SimplicialHoTTTest` holds the axiom allowlist, named axiom checks of the main results, tests that instantiate their hypotheses, the check of the interpreter’s size patch (`SameUniverse`), definitional checks of the universe levels and towers of levels in Kan complexes at the classifiers (`KanLevels`, with the commands of `DefEq`), of the two-level constructions over them (`TwoLevel`), of the interpretation of the univalence statement over towers of levels (`Frontend`) and of agreement and soundness for the frontend comparison, and of function extensionality, over them (`FrontendSoundness`), and a negative control: the display of the discrete universe of small sets fails the univalence criterion (`DiscreteUniverse`). It is not imported by `SimplicialHoTT`.

A second negative control shows that the criterion does not follow from the interface of universe towers. The universes of sets of cardinality below inaccessible cutoffs, regarded as constant simplicial sets, form a tower of universe levels with Π-, Σ- and identity types and successors, and no level of this tower satisfies the criterion (`DiscreteTower`; `DiscreteSets` has the lemmas on discrete simplicial sets).

The test module `Closed` states each result of `SimplicialHoTT/Direct/Closed.lean` in full for the tower at the four cutoffs. It checks that these results have no argument and no universe parameter, except for the type of constants in the soundness of the syntax without constants.

## Dependencies

* Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`, pinned in [lake-manifest.json](lake-manifest.json), and Lean `v4.34.1`, pinned in [lean-toolchain](lean-toolchain). All other Lean sources needed for the model are in this repository.
* `vendor/PaperLib`: Google DeepMind’s PaperLib, for the Kan–Quillen model structure and dependent products of presheaves; `vendor/TauCeti`: the Tau Ceti modules that PaperLib imports; `vendor/KanQuillenCompat`: extracts of two later Mathlib modules by Joël Riou. All Apache License 2.0.
* `vendor/HoTTLean`: the syntax, tactics, unstructured universes and interpreter of [HoTTLean](https://github.com/sinhp/HoTTLean) at 31133dd5 (Apache License 2.0). Modules of `SimplicialHoTT/NaturalModel` port code from its TYPES2026 branch; the docstring of each such module names its source.

The [source acknowledgements](THIRD_PARTY.md) give the revisions, modifications and license texts.

## Building

Install [elan](https://github.com/leanprover/elan), Git and Python 3. From the repository root, run

```sh
python3 scripts/check.py --cache
```

This downloads the Mathlib cache, builds the library and tests, and regenerates the frontend conversion proof and function extensionality certificates for byte comparison. The script audits every declaration in the library, tests and vendored modules against the [three permitted axioms](tests/SimplicialHoTTTest/StandardAxioms.lean) `propext`, `Classical.choice` and `Quot.sound`.

Use `lake build` for subsequent builds and `lake test` for the test library. To replay each module in the kernel with its imports loaded, run `python3 scripts/check.py --replay`. The [pinned frontend](tests/frontend/README.md) and the [PR #178 bridge](interop/pr178/README.md#reproduce-the-check) have separate checks.

Both libraries are compiled with Mathlib’s standard linter set (`weak.linter.mathlibStandardSet` in `lakefile.toml`).

## License

This project is distributed under the [Apache License 2.0](LICENSE). The vendored libraries keep their own licenses; see `LICENSES/`.
