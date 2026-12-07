# Surgical Closure of Single P1-1 in `studies/ground0-para-polytr/` (`FinPolyTree.coprod` Universal Property)

## Profile & Strict Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_GROUND0_PARA_POLYTR_DEC06.md` (`sha256:6234bc6273fde27e85e8acde27e1bf70262a839175ae1a9550105e77808832fe`) and `$HOME/Projects/expedition/scratch/BLIND_AUDIT_PARA_POLYTR_CRITIQUES.md` (`sha256:55c1d2c4483be8444905717e7c9c3a349d9ff2d51bea03c70a9e399af9d284e1`).
- **STRICT PURE-`Init` LEAN `4.36.0`:** `100%` literal `[]` axioms (`0` `propext`, `0` `Quot.sound`, `0` `Classical.choice`, `0` `sorry`, `0` `axiom`, `0` `native_decide`, `0` Mathlib, `packages = []`, strict `P521` AGPL quarantine).

## Exact Required Fix (`$HOME/Projects/expedition/studies/ground0-para-polytr/`)
1. **Close `P1-1` (`Ground0PolyTr.lean:710-777`, `RECEIPT:31`):**
   - Complete the full universal property of `FinPolyTree.coprod` (matching the rigor of `FinPoly` L300–390):
     - Define `FinPolyTree.coprodElim` (mediating morphism from `coprod A B` to any `C` given `f : TreeHom A C` and `g : TreeHom B C`).
     - Prove exact **left & right beta-laws**: `coprodElim_inl` (`comp inl (coprodElim f g) = f`, or exact pointwise/morphism equality consistent with `TreeHom` composition) and `coprodElim_inr` (`comp inr (coprodElim f g) = g`).
     - Prove **uniqueness** (`coprodElim_uniq`): any `h : TreeHom (coprod A B) C` satisfying `comp inl h = f` and `comp inr h = g` equals `coprodElim f g` (pointwise/extensionality without `propext`/`funext` — stay 100% literal `[]` axioms!).
     - Keep `GROUND0_PARA_POLYTR_RECEIPT.md` claims strictly scoped to what is proven!
2. **Low-risk P2 polish:** Address any surgical P2 doc/scope nits flagged in `AUDIT_GROUND0_PARA_POLYTR_DEC06.md` without altering any verified math or adding non-`[]` axioms.
3. **Update `VerifyAxioms.lean` & Python verifier/tests:**
   - Ensure `VerifyAxioms.lean` prints axioms for EVERY public theorem including all new `FinPolyTree.coprod` universal-property theorems (`100%` literal `[]`).
   - Add an independent finite witness check for `FinPolyTree.coprod` universal property (mediator + beta + uniqueness) to `verify_para_polytr.py` and an R5 negative control in `test_para_polytr.py`.

## Verification Gates
- `lake build` (`0` errors, `0` warnings).
- Live `VerifyAxioms.lean` -> `axioms.log` confirming `100%` literal `[]` axioms across ALL theorems (`>= 322/322 []`).
- Live `$HOME/.local/bin/leanchecker --fresh` on all 4 modules (`4/4 RC=0`), then remove `.lake/` (`0 .lake/`).
- `3x` `python3 -I -B` bit-exactness on `verify_para_polytr.py` + `test_para_polytr.py`.
- Regenerate `SHA256SUMS` (`sha256sum -c` `OK`), verify `PYCACHE=0`, `0` `/home/<user>` literals, and `$HOME/.local/bin/aletheia audit-check` `PASS` (incl. `--lean-audit`).
- Update `$HOME/Projects/expedition/scratch/GROUND0_PARA_POLYTR_RECEIPT.md` (write updated receipt + SHA-256) and append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, theorem count, `leanchecker --fresh`, receipt path + SHA-256) AND `swarm_wait` in the same response.
