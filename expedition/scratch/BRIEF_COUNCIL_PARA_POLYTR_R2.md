# Blinded 2-Arch H4 Re-Audit (R2): Strike U-3 Clean-Room `Para(Optic)` × `PolyTr_U` × `PC-WSC-Seq` Functor (`335/335 []` Pure-Init Lean 4.36.0)

## Profile & Strict Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first.
- **STRICT H4 (0 CLAUDE):** Contains `Ground0PCWSCFunctor.lean`. ZERO Claude models/CLIs.
- **2-Arch Read-Only Panel (External CLIs ONLY via `ext_worker_run.py`):**
  1. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
  2. `hermes` (`deepseek/deepseek-v4.1-flash-1017`, RO)
  - Skip `opencode-go` (monthly `429`).
- **CLEAN PROMPT:** ZERO model, vendor, tier, or CLI names inside the prompt sent to external reviewers.
- **SINGLE SNAPSHOT:** Stage snapshot in `$HOME/.cache/aletheia-snaps/para_polytr_r2_audit/`, run blinded audits, delete + `rmdir` post-verdict (`SNAP_GONE=1`).

## Target (`$HOME/Projects/expedition/studies/ground0-para-polytr/`)
- Prior R1 Report: `$HOME/Projects/expedition/verification/reports/AUDIT_GROUND0_PARA_POLYTR_DEC06.md` (`6234bc62`, `0|1|9`).
- Updated Receipt: `$HOME/Projects/expedition/scratch/GROUND0_PARA_POLYTR_RECEIPT.md` (`sha256:f3c0f1f1bbb2ceb8562d26ad82d6ebb495eae9e553f283e616bbfa0a3493bc89`).
- Verify R1 `P1-1` closure (`Ground0PolyTr.lean` `06b3ac23`, `+17` thms -> `335/335 []`):
  - `FinPolyTrHom.cast`, pointwise `FinPolyTrHom.ExtEquiv` (`refl`/`symm`/`trans`/`of_equiv`, 0 `funext`/`propext`), `FinPolyTree.coprodElim`, `coprodElim_inl`, `coprodElim_inr`, `coprodElim_uniq`, and `coprodElim_depth2_witness` genuinely prove the full finite tree coproduct universal property (non-vacuous, zero degenerate witnesses).
  - Verify P2 closures (`verify_para_polytr.py` `a7066760` depth-2 coprod `10/10` pairs + Thm 8.21 depth-2 `16/16` bijection + 3 distinct ParaLenses + dynamic `max()` + `mat_add` shape check; `test_para_polytr.py` `b0b919eb` `12/12x3` incl. `ERR_POLYTR_COPROD_MEDIATOR`).

## Host Independent Verification Checks
- Re-run `lake build` (`0w`), live `VerifyAxioms.lean` (`335/335 []` literal empty axioms, 1:1 parity), and `$HOME/.local/bin/leanchecker --fresh` (`4/4 RC=0`); remove `.lake/` post-check (`0 .lake/`).
- Re-run `3x` `python3 -I -B` bit-exactness on `verify_para_polytr.py` + `test_para_polytr.py`.
- Verify `sha256sum -c SHA256SUMS` (`10/10 OK`), `PYCACHE=0`, `0` `/home/<user>` literals, and `$HOME/.local/bin/aletheia audit-check` `PASS` (study, report, critiques, `AUDIT_LOG.md` tail).

## Deliverables
- Report: `$HOME/Projects/expedition/verification/reports/AUDIT_GROUND0_PARA_POLYTR_R2_DEC06.md` (with SHA-256).
- Critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_PARA_POLYTR_R2_CRITIQUES.md` (with SHA-256).
- Append concise verdict entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, exact verdict `BLINDED_PASS (0|0)` or `FIX_REQUIRED`, `335/335 []`, report + critiques SHA-256s, `SNAP_GONE=1`) AND `swarm_wait` in the same response.
