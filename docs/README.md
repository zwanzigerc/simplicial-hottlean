# Tables of changes

[PR178.md](PR178.md) pairs this package's notions with those of HoTTLean pull request #178,
which the bridge in `interop/pr178` checks in Lean. The rest of this folder records changes.

These tables record how the cleanup of December 2026 renamed and moved the modules and declarations
of the [16 December version](https://github.com/zwanzigerc/simplicial-hottlean/tree/508898a844cf3e1de7ff25a4c04add9a239493e4)
and of the function extensionality modules added during the cleanup. Declarations that Lean generates (auxiliary proofs,
`match_N`, equation lemmas, `congr_simp` lemmas, notation and macro declarations) are not listed.

* `RENAMES-MODULES.tsv`: every module with its old and new name, except the root `SimplicialHoTT`,
  whose name is unchanged; the library `Labelled` is part of `SimplicialHoTT`, and
  `SameUniverse` is a module of the test library `SimplicialHoTTTest`. The ports
  `Unstructured` and `IdInterface` are now one vendored module, and `Russell` another, under the
  module names of HoTTLean.
* `RENAMES-NAMESPACES.tsv`: namespaces that moved under `SimplicialHoTT`, with all their
  declarations.
* `RENAMES-DECLARATIONS.tsv`: declarations with a new name, with their old and new modules (the
  names follow Mathlib's conventions; `SimplicialLifts.comparison` and its lemmas are named for
  what the map is, the restriction to the horns, `SimplicialLifts.restrictToHorns`).
* `MOVES-DECLARATIONS.tsv`: declarations that moved to a module other than the new name of their old
  module, with their old and new names (the names differ only by `RENAMES-NAMESPACES.tsv`).

`Direct/` holds the instances of the direct presentation. `SimplicialHoTT.Direct.universe_kan`, the
theorem that the universe of small Kan fibrations is a Kan complex, stays with the geometric
construction in `Simplicial/Univalence/UniverseKan.lean`.
