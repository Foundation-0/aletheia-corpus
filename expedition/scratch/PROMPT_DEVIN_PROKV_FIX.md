Diagnose, honestly analyze, and complete `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/prokv_fwht_exact/verify_prokv_fwht_exact.py` so that every exact mathematical claim and quantization ablation passes `3x -I` (`failures=0`) with full honesty about any genuine mathematical boundary conditions.

Context:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/prokv_fwht_exact/verify_prokv_fwht_exact.py` (22,839 B) already runs and produces `PROKV_FWHT_CERT.json` with `TOTAL=1018 FAILURES=22` (deterministic SHA-256 `4be4273d953aa73f61608b5889a23f54f2a75479481959bd3c1606fe51d9743f`), `audit-check PASS`.
- Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PROMPT_VIBE_PROKV_FWHT_EXACT_STAGE1.md`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/prokv_fwht_exact/verify_prokv_fwht_exact.py`, and inspect EVERY SINGLE ONE of the 22 failed checks in `PROKV_FWHT_CERT.json`.

Strict honesty rule (Surprise-to-Operator Inversion):
- For EACH of the 22 failing checks, determine whether it is:
  (A) a genuine coding/algebraic bug in the draft script (e.g. wrong transpose/sign/normalization, wrong tolerance, wrong matrix order), OR
  (B) a genuine mathematical phenomenon / tight boundary / regime caveat (e.g., on a specific low-bit regime or non-sparse vector where FWHT does not beat unrotated quantization, or a subtle edge case in symmetric rounding).
- Fix all (A) script bugs cleanly.
- If ANY failure is (B) a genuine mathematical phenomenon, DO NOT fudge thresholds or delete the test — characterize the exact mathematical mechanism/condition in an explicit theorem check + honest witness/boundary record in `PROKV_FWHT_CERT.json` and report it clearly in the receipt!

Requirements:
- Keep pure Python stdlib ONLY (`int`, `fractions.Fraction`, `math`, `json`, `hashlib`, `pathlib`), ZERO floating-point arithmetic in proof/cert checks, ZERO bare `assert`s.
- Run all 3 R4 parity modes from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/prokv_fwht_exact/`:
  - `python3 -I -B verify_prokv_fwht_exact.py`
  - `python3 -I -O -B verify_prokv_fwht_exact.py`
  - `python3 -I -B -W error verify_prokv_fwht_exact.py`
  Confirm all 3 exit 0 with identical total checks, `FAILURES=0`, and identical `PROKV_FWHT_CERT.json` SHA-256.
- Run `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/prokv_fwht_exact` (must PASS, 0 leaks, 0 bare asserts).
- Write concise receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/prokv_fwht_exact_receipt.txt` containing:
  - Root-cause breakdown of the original 22 failures (bugs fixed vs genuine mathematical boundaries)
  - Final `3x -I` totals (`N/N`, `failures=0`) and `PROKV_FWHT_CERT.json` SHA-256
  - `audit-check` verdict
  - Exact rational MSE table across all 5 ablations (`raw`, `post_rope_centered`, `pre_rope_only`, `fwht_post_rope_only`, `prokv_plus_fwht`) + negative controls (`c=0`, `R_t=I`, static add-back failure)
  - Exact list of Pure-Init Lean v4.36.0 `[]`-axiom theorems ready to formalize in `Moissanite-Labs/siliquant`.
