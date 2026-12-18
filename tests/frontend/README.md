# Pinned frontend check

From the repository root, run

```sh
python3 scripts/check_frontend.py --fetch
```

This optional check uses [HoTTLean at 31133dd5](https://github.com/sinhp/HoTTLean/tree/31133dd5b25226ea897f8aa5e2e43b61392459eb) with Lean 4.25.0-rc2, Git, Python 3 and elan. It fetches the pinned checkout and the needed Mathlib cache in a temporary directory. To reuse an existing checkout containing that Git revision and its built dependencies, pass its path instead of `--fetch`. The script reads the pinned Git blobs and leaves the existing checkout alone.

[ExactFrontend](ExactFrontend.lean) checks the frontend value, type, universe level and constituent definitions by reflexivity. [PinnedBridge](PinnedBridge.lean) checks the typed conversions against the actual fields of `HoTT0.Identity.toEquiv₀₀`. The conversion certificate uses the empty signature from `Judgments`, a syntax-only import for `PredicateSyntax` and omits the two elaborator options specific to the newer Lean release.

The axiom reports for `upstream_wf` and `using_fields` intentionally show the dependencies of HoTTLean’s original record. The record stores its own typing derivation, which uses `EqTp.inv_Id` and `EqTp.inv_pi`. The script separately checks that the two conversion proofs and `extracted_wf` on the extracted syntax use only `propext`, `Classical.choice` and `Quot.sound`, the allowlist of [StandardAxioms](../SimplicialHoTTTest/StandardAxioms.lean), which it compiles on the pinned release.

For function extensionality, the script extracts the expressions printed by [Dump](Dump.lean) and
compares them with `SimplicialHoTT/Syntax/Funext/RawFunext.lean`, compiles the certificate modules
on the pinned release, checks the exact `happly` and `funext₀₀` types with
[ExactFunext](ExactFunext.lean), and checks with [AuditCleanPinned](AuditCleanPinned.lean) that the
certificate uses only `propext`, `Classical.choice` and `Quot.sound`. `DumpFunext`, `ExactDerived`,
`FromUnivalence` and `Core` are not run by the script.

Add `--size` to audit the original interpreter and apply the [size patch](size-only.patch) to a temporary copy. It allows context objects and morphisms to live at different Lean universe levels. The script audits the patched interpreter, checks agreement with the old context equation at equal levels ([SameUniverseAxioms](SameUniverseAxioms.lean) audits it), and checks the generic soundness wrapper against the patch.
