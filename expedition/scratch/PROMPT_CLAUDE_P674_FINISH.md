Finish the Pure-Math / Pure-`Init` Lean v4.36.0 `P674` Non-Binary Qudit MacWilliams–Rains LP project in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p674_qudit_qec_lp/` — the exact-$\mathbb{Z}/\mathbb{Q}$ verifier `verify_p674_qudit_lp.py` (16 KB) is ALREADY written!

Execute these exact steps immediately (DO NOT rewrite `verify_p674_qudit_lp.py` from scratch unless a tiny fix is needed):
1. Run `verify_p674_qudit_lp.py` in all 3 R4 isolated parity modes:
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p674_qudit_qec_lp/verify_p674_qudit_lp.py`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p674_qudit_qec_lp/verify_p674_qudit_lp.py`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p674_qudit_qec_lp/verify_p674_qudit_lp.py`
   Confirm exit 0, `0` floats, `0` bare `assert`s, `all_checks_passed: true`, and identical `P674_QUDIT_LP_CERT.json` SHA-256 across all 3 modes (fix any bug if it fails).
2. Read the exact certified Farkas dual vectors, Rains shadow odd-$q$ sign findings, and positive achievability witnesses from `P674_QUDIT_LP_CERT.json`.
3. Create the standalone Pure-`Init` Lean `v4.36.0` project in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p674_qudit_qec_lp/lean/` (`lean-toolchain` = `leanprover/lean4:v4.36.0`, `lakefile.toml` with library `QuditMacWilliamsLP`, ZERO Mathlib, ZERO `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`):
   - Prove **12–16 self-contained theorems** in `QuditMacWilliamsLP.lean` covering:
     (a) Exact $Q$-ary Krawtchouk identities & Shor–Laflamme MacWilliams duality (`B_j` linear constraints),
     (b) General exact Farkas dual infeasibility theorem (`∀ A, ValidQuditEnumerator n K d q A → False` from certified integer/rational dual multipliers),
     (c) Concrete certified non-binary qudit impossibility theorems (at least 3 parameter families with $q \in \{3, 5, 7\}$ beating Quantum Singleton, PLUS concrete binary $q=2$ comparison),
     (d) Concrete positive achievability witness theorems (e.g., $[[5,1,3]]_q$ for $q=2,3,5$ and/or $[[4,2,2]]_q$ / $[[3,1,2]]_3$) proving non-vacuity (`∃ A, ValidQuditEnumerator ... A`),
     (e) Exact odd-$q$ naive $(-1)^i$ Rains shadow sign obstruction witness theorem (if witnessed in the certificate) or exact valid shadow inequality.
4. Build & verify under `flock /tmp/lean_build.lock`:
   - `lake build` (RC=0)
   - `lake env "$HOME/.local/bin/leanchecker" --fresh QuditMacWilliamsLP` (RC=0)
   - Verify `#print axioms` = `[]` for EVERY theorem in `QuditMacWilliamsLP.lean`!
5. Run `$HOME/.local/bin/aletheia audit-check --safety-scan` individually on `verify_p674_qudit_lp.py`, `lean/QuditMacWilliamsLP.lean`, and `FINDINGS.md` (all MUST PASS).
6. Write compact `FINDINGS.md` (`<=30` lines) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p674_qudit_qec_lp/FINDINGS.md` AND a concise `<=10`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p674_qudit_qec_lp_receipt.txt` containing:
   - Certified non-binary qudit impossibility bounds beating Quantum Singleton + exact binary vs odd-$q$ Rains shadow finding
   - Positive achievability witnesses proving non-vacuity
   - `3× -I` SHA-256 parity result
   - `lake build` RC, `leanchecker --fresh` RC, theorem count & `#print axioms []` count
   - `audit-check` pass count & file SHA-256s.
