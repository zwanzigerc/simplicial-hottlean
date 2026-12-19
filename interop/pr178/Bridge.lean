/-
Copyright (c) 2026 Colin Zwanziger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Zwanziger
-/
import SimplicialHoTT
import Bridge.Polynomial
import Bridge.Frontend

/-!
# The simplicial model in HoTTLean PR #178's structured semantics

This is the entry point of the bridge, a separate Lake project that requires HoTTLean pull
request #178 at 6d952d67. The pull request adds Π-clan semantics to HoTTLean: the classes
`CategoryTheory.Clan` and `CategoryTheory.PiClan`, `Model.StructuredUniverse`, structured universe
sequences and a structured interpreter. The bridge interprets the simplicial model with that
interpreter; the package itself does not depend on the pull request. Names below are relative to
the namespace `SimplicialHoTT`.

## Main results

* `PR178.kanPiClan`: Kan complexes, with all Kan fibrations between them as displays, form a
  `CategoryTheory.PiClan` (`Bridge.Clan`).
* `PR178.polynomialIso`: for a classifier, the model's polynomial functor of its universe is
  naturally isomorphic to that of the pull request (`Bridge.Polynomial`).
* `PR178.piSeq_roundtrip`, `PR178.sigSeq_roundtrip`, `PR178.idSeq_roundtrip`: on any structured
  universe sequence, forgetting the structured Π, Σ and identity operations built from
  unstructured ones gives these back (`Bridge.PiSigma`, `Bridge.Identity`).
* `PR178.frontend_sound`, `PR178.toEquiv_agreement`, `PR178.univalence_value`: soundness for the
  univalence signature, and the values of the frontend comparison and of the univalence constant
  under the structured interpreter (`Bridge.Frontend`), stated for any family of classifiers with
  a bridge at level 0 in `PR178.Generic` (`Bridge.GenericFrontend`).

## Implementation notes

The bridge builds against a staged copy of the model, made by `prepare.py`. The copy imports the
pull request's Hurewicz interface in place of the model's port of it, and renames the model's own
`Model.StructuredUniverse`, declared with its polynomial functors in
`SimplicialHoTT.NaturalModel.PolynomialCore`, to `Model.SimplicialUniverse`, so that
`Model.StructuredUniverse` is the pull request's structure.
-/
