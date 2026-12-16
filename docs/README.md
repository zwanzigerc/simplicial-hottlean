# Tables of changes

These tables record how the cleanup of December 2026 renamed and moved the modules and declarations
of the published version (9438be0, with the dependent product of 16 December). Declarations that
Lean generates (auxiliary proofs, `match_N`, equation lemmas, `congr_simp` lemmas, notation and macro
declarations) are not listed.

* `RENAMES-MODULES.tsv`: every module, by its old and new name. The library `Labelled` is part of
  `SimplicialHoTT`.
* `RENAMES-NAMESPACES.tsv`: namespaces that moved under `SimplicialHoTT`, with all their
  declarations.
* `MOVES-DECLARATIONS.tsv`: declarations that kept their name but moved to a module other than the
  new name of their old module.
