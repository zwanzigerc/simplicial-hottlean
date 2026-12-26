# Kan complexes as a Π-clan in HoTTLean PR #178

This Lake project interprets the [simplicial model](../../README.md) with the
structured interpreter of [HoTTLean PR #178](https://github.com/sinhp/HoTTLean/pull/178).
The entry point is [Bridge.lean](Bridge.lean). The declarations below are in
`SimplicialHoTT.PR178`.

## Mathematical content

* [Clan](Bridge/Clan.lean) constructs the native `CategoryTheory.PiClan` on
  the full subcategory of Kan complexes. Its displays are **all** Kan
  fibrations between them. For displays `p : X ⟶ Y` and `Q` over `X`,
  `nativeHomEquiv` gives
  `Hom_Y(T, Πₚ Q) ≃ Hom_X(p* T, Q)` for **every** arrow `T` over `Y`.
  The equations `nativeHomEquiv_comp` and `nativeHomEquiv_right` give
  naturality in both arguments. The proof works for any ambient Π-clan
  presentation. `kanBeckChevalley` specializes the PR's base change
  isomorphism to Kan displays along arbitrary substitutions.
* [Tower](Bridge/Tower.lean) gives the chosen representable pullbacks of
  the Yoneda image of the universe projection (`naturalModel`). The objects
  representing extensions are contexts in the original category.
  `level` equips each classifier with the display condition. At cutoff κ,
  `classified_iff` identifies the classified maps with degreewise κ-small
  Kan fibrations. `direct K n` supplies levels 0 through n. Forgetting the
  structure recovers the existing tower, including its composite Russell
  embeddings. The construction needs no classifier: `displayLevel L` is the
  structured universe of any fibrant display `L` (a Kan fibration onto a Kan
  complex), and `towerSequence T` the structured sequence of any finite tower
  `T` of Kan levels (`KanUniverseTower n`), with its Π, Σ and identity types.
  For classifiers `D` at the cutoffs `K`, the prefix `sequence K D n` is
  definitionally `towerSequence ((K.kanUniverseTower D).truncate n)`.
* [Polynomial](Bridge/Polynomial.lean) gives a natural isomorphism
  `displayPolynomialIso` between the concrete simplicial polynomial of the
  universe of a fibrant display and the PR's intrinsic polynomial. For a code
  `A : Γ ⟶ Ty` and family `B : Γ.A ⟶ X`, `displayPolynomialIso_mk`
  identifies the two ways of packaging exactly this pair into a map out of Γ.
  `polynomialIso` and `polynomialIso_mk` are the case of a classifier.
* [Π and Σ](Bridge/PiSigma.lean) use polynomial pullback squares at level
  `max i j`. [Identity types](Bridge/Identity.lean) use Id at level i and
  allow a J motive at any level j in the prefix. The PR's
  [Garner–Awodey square][square]
  has chosen weak pullback lifts that commute with precomposition.
  Substitution stability of the existing J gives this coherence.
  `piSeq_roundtrip`, `sigSeq_roundtrip` and `idSeq_roundtrip` show that
  forgetting the structured operations recovers the original operations,
  including the choice of J. These proofs work for arbitrary structured
  universe sequences in a Π-clan with chosen terminal object.
* [Lift](Bridge/Lift.lean) proves agreement on contexts, types and terms
  and transports well-formed interpretations. [Interpretation](Bridge/Interpretation.lean)
  proves soundness for all five judgments of the empty signature for every
  tower of Kan levels of length `n ≥ univMax` (`towerSequence.core_sound`).
* [GenericFrontend](Bridge/GenericFrontend.lean) treats the existing
  signature with one bottom-level univalence axiom, on every tower of Kan
  levels of length `univMax`. The only hypothesis besides the tower is a
  bridge at level 0, the univalence criterion. The structured
  interpretation is sound (`towerSequence.frontend_sound`). The total
  structured interpreter sends the expanded `Identity.toEquiv₀₀` to the
  J-defined comparison (`towerSequence.toEquiv_agreement`) and the witness to
  the closed univalence term of the tower (`towerSequence.univalence_value`).
* [Funext](Bridge/Funext.lean) gives function extensionality under the same
  hypotheses. From the univalence axiom alone, the syntax derives a term of
  the elaborated type of HoTTLean's `HoTT0.funext₀₀`.
  `towerSequence.funext₀₀` is the value of this term under the total
  structured interpreter. It lies over the interpreted type
  (`towerSequence.funext₀₀_tp`), and the unstructured interpreter gives the
  same value (`towerSequence.funext₀₀_agreement`). `towerSequence.funextOf`
  is the value of any other term derived with this type in the signature.
  Function extensionality of the model is not a hypothesis.
* The soundness of the empty signature holds in particular for the prefixes
  `sequence K D n`, `n ≥ univMax`, of the tower of any family `D` of
  classifiers at the cutoffs `K` (`Generic.core_sound`). The results for the
  univalence signature and function extensionality hold for every such family
  with a bridge at level 0, on `sequence K D univMax`. In
  `SimplicialHoTT.PR178.Generic` they are the results for the tower
  `(K.kanUniverseTower D).truncate univMax`. The results for `direct K n`
  (`frontend_sound`, `toEquiv_agreement` and `univalence_value` in
  [Frontend](Bridge/Frontend.lean), `funext₀₀` in Funext) are the instances
  at the direct classifiers; `direct K n` is `sequence K D n` for these.
* [Closed](Bridge/Closed.lean) states the results without hypotheses
  (`univ_core_sound`, `univ_frontend_sound`, `univ_toEquiv_agreement`,
  `univ_univalence_value`, `univFunext₀₀`). They are the results for the
  tower of the direct classifiers at the four cardinals
  `Cardinal.univ.{i, 4}`, i < 4, and its bridge at level 0.

[square]: https://github.com/sinhp/HoTTLean/blob/6d952d67be45b20aba6e4dfecdcbc6e520dc7178/HoTTLean/Model/Structured/StructuredUniverse.lean#L1130-L1155

The hierarchy at the cutoffs `K` takes an infinite strictly increasing
sequence of inaccessible cardinals in one Lean universe as an input. The
syntax uses levels 0 through 3, so four inaccessible cardinals are enough to
interpret it. Lean provides these in `Cardinal.{4}`, and the closed instance
in `SSet.{4}` has no input.
The frontend theorem covers the specified signature. The separate tests
compare the relevant definitions with the PR's `HoTTLeanTest.hott0`.

The algebraic universe and type-former conditions follow
[Hua and Xu, §§4–5](https://arxiv.org/pdf/2602.05689#page=15).
They require neither a functorial choice of lifts in every fibration nor
an algebraic weak factorization system. The underlying simplicial model
uses the [vendored Kan–Quillen structure and presheaf dependent
products](../../THIRD_PARTY.md). The bridge adds no PaperLib modules.

## Reproduce the check

The [driver](check.py) downloads nothing. It needs the dependencies of the
[manifest](lake-manifest.json) in `.lake/packages` at their pinned revisions,
and stops if one is missing or differs. The pinned commits of HoTTLean and
Poly need not lie on a branch that Lake would clone. With elan, Python 3 and
Git installed, fetch them once, then let Lake fetch the other dependencies
and the Mathlib cache, from the repository root:

```sh
cd interop/pr178
while read name url rev; do
  git init -q .lake/packages/$name
  git -C .lake/packages/$name remote add origin $url
  git -C .lake/packages/$name fetch -q --depth=1 origin $rev
  git -C .lake/packages/$name checkout -q --detach $rev
done <<EOF
hottlean https://github.com/sinhp/HoTTLean.git 6d952d67be45b20aba6e4dfecdcbc6e520dc7178
Poly https://github.com/sosudo/Poly ba73d5149ac19b1186b6e58648217b52db6b8cdb
EOF
lake exe cache get
```

Then run the check in this directory:

```sh
python3 check.py --replay
```

`--replay` rechecks each audited module with its own imports in the kernel.
Without it, the driver builds, reproduces the certificate, audits and runs the
tower and frontend tests. For interactive work run `python3 prepare.py` after
editing the standalone model, then `lake build Bridge` in this directory.

```lean
import Bridge

open SimplicialHoTT.PR178
#check kanPiClan
#check towerSequence
#check polynomialIso_mk
#check idSeq_roundtrip
#check toEquiv_agreement
#print axioms frontend_sound
#print axioms univalence_value
#check Generic.frontend_sound
#check towerSequence.frontend_sound
#check towerSequence.funext₀₀_tp
#print axioms univ_frontend_sound
#print axioms univFunext₀₀_tp
```

The driver regenerates the conversion certificate for byte comparison. The
[audit](tests/Audit.lean) checks every declaration in the bridge, the staged
model and the loaded vendored modules, including auxiliary declarations. It
permits only `propext`, `Classical.choice` and `Quot.sound`. It also checks
that the frontend example is absent from the proof's imports. At the pinned
revisions it covers 42,698 declarations in 289 modules: 279 declarations in
the 12 bridge modules, the 143 staged modules of the model, and 134 vendored
PaperLib, Tau Ceti and KanQuillenCompat modules. The kernel replays all 289.
The audit takes its allowlist from the test library
([StandardAxioms](../../tests/SimplicialHoTTTest/StandardAxioms.lean)).

The [tower tests](tests/Tower.lean) check that the constructions for fibrant
displays and towers of Kan levels, taken at the display of a classifier and at
the truncations of the tower of a family of classifiers, are definitionally
those for classifiers: the structured universe, the comparison of polynomials,
and the structured sequence with its Π, Σ and identity instances. They derive
the statements for classifiers from the general ones, and check that instance
search on `sequence K D n` finds its own instances and not those of a tower.
The [frontend soundness tests](tests/FrontendSoundness.lean) make the same
comparisons for the univalence signature and function extensionality. They
also state the main theorems for a variable tower, and every result of the
closed instance without hypotheses. The commands of both files come from the
test library ([DefEq](../../tests/SimplicialHoTTTest/DefEq.lean)).
`StandardAxioms` and `DefEq` are the only test modules the bridge builds; the
other tests are not staged.

In separate Lean runs, [ExactFrontend](../../tests/frontend/ExactFrontend.lean)
compares the extracted values and types of the frontend comparison by
definitional equality, [ExactFunext](../../tests/frontend/ExactFunext.lean)
does so for `happly` and `funext₀₀`, and
[PinnedBridge](../../tests/frontend/PinnedBridge.lean) checks the independent
conversion and typing proofs of the comparison. The driver updates only the
example's import path for these tests. Direct references to the PR's stored
frontend record also depend on `EqTp.inv_Id` and `EqTp.inv_pi`. Neither enters
the independent typing derivation or the structured soundness theorem.

## Dependency boundary

The [manifest](lake-manifest.json) pins Lean 4.34.1's Mathlib release,
[HoTTLean at 6d952d67][hottlean] and [Poly at ba73d514][poly].
The inherited path to `checkdecls` is relative to this project's packages
directory. Both Git dependencies are compiled from their pinned sources.

The standalone model vendors HoTTLean's syntax, unstructured universes,
Russell embeddings and unstructured interpreter under upstream's module names
([vendor/HoTTLean](../../vendor/HoTTLean)). This project declares no
`HoTTLean` library, so every `HoTTLean` import resolves to the PR, and the
driver stops if a HoTTLean module is built here. To avoid duplicate
declarations, [prepare.py](prepare.py) stages a copy of the model under
`.lake/model`. It replaces the model's port of the Hurewicz interface
(`NaturalModel/Hurewicz.lean`) with an import of the PR's version and renames
the concrete polynomial wrapper `Model.StructuredUniverse`
(`NaturalModel/PolynomialCore.lean`) with its API to
`Model.SimplicialUniverse`. The PR supplies `Model.StructuredUniverse`, the
clan API, the syntax and both interpreters. prepare.py stops if the
standalone sources already mention `SimplicialUniverse`, if the Hurewicz port
is missing, or if the staged model imports a HoTTLean module that the PR does
not have. It deletes staged copies of modules that are not in the model. The
standalone project and the upstream sources remain unchanged.

[hottlean]: https://github.com/sinhp/HoTTLean/tree/6d952d67be45b20aba6e4dfecdcbc6e520dc7178
[poly]: https://github.com/sosudo/Poly/tree/ba73d5149ac19b1186b6e58648217b52db6b8cdb
