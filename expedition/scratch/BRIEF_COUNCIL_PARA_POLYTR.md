# Blinded 2-Arch H4 Audit: Strike U-3 Clean-Room `Para(Optic)` × `PolyTr_U` × `PC-WSC-Seq` Functor (`318/318 []` Pure-Init Lean 4.36.0)

## Profile & Strict Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
- **STRICT H4 (0 CLAUDE):** This library includes `Ground0PCWSCFunctor.lean` (weight-space compiler functoriality & `N_cal < K` nullspace obstruction). ZERO Claude models/CLIs.
- **2-Arch Read-Only Panel (External CLIs ONLY via `ext_worker_run.py`):**
  1. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
  2. `hermes` (`deepseek/deepseek-v4.1-flash-1017`, RO)
  - Skip `opencode-go` (monthly `429`).
- **CLEAN PROMPT:** ZERO model, vendor, tier, or CLI names inside the prompt sent to external reviewers.
- **SINGLE SNAPSHOT:** Stage snapshot in `$HOME/.cache/aletheia-snaps/para_polytr_audit/`, run blinded audits, delete + `rmdir` post-verdict (`SNAP_GONE=1`).

## Target (`$HOME/Projects/expedition/studies/ground0-para-polytr/`)
- Receipt: `$HOME/Projects/expedition/scratch/GROUND0_PARA_POLYTR_RECEIPT.md` (`sha256:df94ab984e3f16c0fa45aaa12a1fab8950f44f0f7ccec44c920b2ec1f7cb97f9`).
- Audit adversarially for:
  1. **Non-vacuity & Genuine Mathematical Content:** Check `Ground0ParaOptic.lean` (146 thms: coend sliding, ParaLens bicategory, `gd_a` descent, Nash `S_M ⊠`, PC-WSC benign invariance), `Ground0PolyTr.lean` (87 thms: FinPoly/FinPolyTree, **Rem 7.20 constructive no-trace-preserving-product obstruction**, Thm 8.21 monoidal closure, `OrgTr`), and `Ground0PCWSCFunctor.lean` (85 thms: L-layer functoriality, exact-Q drift propagation, universal fraction-free `N_cal < K` Obstruction Duality). Flag ANY vacuous premise, degenerate definition, tautology, or overclaim vs `P521`/`P522` scope!
  2. **Clean-Room & AGPL Isolation:** Confirm zero AGPL contamination / zero external deps (`packages = []`, `0` Mathlib).
  3. **Exact-$\mathbb{Q}$ Python Verifier & Tests:** Check `verify_para_polytr.py` and `test_para_polytr.py` for zero floats/divs/bare asserts, true zero-shared-code independence, and genuine R5 negative controls.

## Host Independent Verification Checks
- Re-run `lake build` (`0` errors, `0` warnings), live `#print axioms` (`318/318 []`, zero `propext`/`Classical.choice`/`Quot.sound`/`sorry`/`axiom`/`native_decide`), and `$HOME/.local/bin/leanchecker --fresh` (`4/4 RC=0`). Clean `.lake/` post-check so `0 .lake/`!
- Re-run `3x` `python3 -I -B` bit-exactness on `verify_para_polytr.py` + `test_para_polytr.py`.
- Verify `sha256sum -c SHA256SUMS` (`10/10 OK`), `PYCACHE=0`, `0` `/home/<user>` literals, and `$HOME/.local/bin/aletheia audit-check` `PASS` (incl. `--lean-audit` if applicable, report, critiques, and `AUDIT_LOG.md` tail).

## Deliverables
- Report: `$HOME/Projects/expedition/verification/reports/AUDIT_GROUND0_PARA_POLYTR_DEC06.md` (with SHA-256).
- Critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_PARA_POLYTR_CRITIQUES.md` (with SHA-256).
- Append concise verdict entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, exact verdict `BLINDED_PASS (0|0)` or `FIX_REQUIRED`, theorem count, report + critiques SHA-256s, `SNAP_GONE=1`) AND `swarm_wait` in the same response.
