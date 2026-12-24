# CONTINUE & SHIP EXP-LPI57-2 in `/tmp/work_lpi57_2_math0` (`qwen/qwen4-max`)

You are resuming in-place inside `/tmp/work_lpi57_2_math0` (branch `feat/disjoint-transposition-2sat-spectral-bec`).
Your previous session ALREADY created:
- `studies/disjoint-transposition-2sat-spectral-bec/python/verify_dt_2sat_bec.py` (`43 KB`)
- `studies/disjoint-transposition-2sat-spectral-bec/certificate.json` (`12 KB`)
- `studies/disjoint-transposition-2sat-spectral-bec/dt_bec_input.txt` (`17 KB`)
- `studies/disjoint-transposition-2sat-spectral-bec/src/dt_2sat_bec_cert.c` (`53 KB`)

Do NOT rewrite working Python/C11 from scratch — finish the remaining steps cleanly and ship the PR within 30 turns:
1. **Verify Python & C11 (`CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1`):**
   - Verify `python/verify_dt_2sat_bec.py` runs cleanly and bit-identically across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (zero bare `assert`s).
   - Compile `src/dt_2sat_bec_cert.c` under `-std=c11 -pedantic -Wall -Wextra -Werror` (scoped pragma ONLY around `__int128` typedefs) at BOTH `-O3` and `-O1 -fsanitize=address,undefined`! Check explicit `(int64_t)`/`(__int128)` casts on EVERY widening multiplication so zero CodeQL alerts occur, run `--bench` (`>= 20M` checks/s), and verify byte-exact parity against Python on full battery + `>= 64` mutants (`100%` killed, `0` false accepts).
2. **Build & Verify Pure-`Init` Lean `4.36.0` (`lean/`):**
   - Write `lean/lean-toolchain` (match host `lean --version` `4.36.0`), `lean/lakefile.toml`, and `lean/DisjointTranspositionBecCert.lean` importing ONLY `Init.Data.Int.Basic` / `Init.Data.List.Basic` (`0` Mathlib, `0` `sorry`, `0` `Classical.choice`, `0` `sorryAx`), with `>= 20` non-tautological exact theorems covering: Disjoint-Transposition 2-SAT clause soundness, sharp Hall $q \ge 2d$ vs $q = 2d - 1$ boundary witness, irreducible 3-way conflict witnesses for `C_6+2M` / `C_4+P_3`, centered-adjacency orthogonality & trace identity $\operatorname{tr}((n A_F - b J)^2) = n^2 b (n - b)$, and concrete BEC host + lift-obstruction certificates.
   - Verify `lake build` (`0` warnings) AND `leanchecker --fresh DisjointTranspositionBecCert` (`RC=0`), printing `#print axioms` for EVERY theorem.
3. **Add `check.sh`, `.gitignore`, and `README.md`:**
   - `check.sh` runs 3-mode Python, C11 `-O3` + ASan/UBSan + parity + bench, and Lean `lake build` + `leanchecker --fresh`.
   - `README.md` in crisp `apros` prose (cite `1337isnot1337/solved-conjectures` MIT + `PR #1889`/`#2009`/`#2029` honestly; ZERO internal IDs like `EXP-LPI57`/`Portal 597`/`Track S*`/`LPI-*`/`SOP-*`/`B64`/`#77xx`, ZERO `[REDACTED_SECRET:unix_home_path]` host paths, ZERO AI/model/CLI/vendor names!).
4. **Audit, Clean, Commit, Push & Open PR on `Foundation-0/math0`:**
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan --lean-audit studies/disjoint-transposition-2sat-spectral-bec` (`0` findings).
   - Remove `lean/.lake`, binaries, and temp files (`git status` clean except tracked study files), commit unsquashed on `feat/disjoint-transposition-2sat-spectral-bec`, push to `origin`, open PR (`gh pr create`, do NOT merge!), wait ~15s and run `gh pr checks` ONCE.
5. **Receipt & Cleanup:**
   - Write crisp `<= 25`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_QWEN_LPI57_2_MATH0_DT_BEC_DEC13.md` (PR URL, HEAD SHA, exact Hall/dichotomy/BEC numbers, Lean theorem count/axioms/RC, C11 throughput + ASan/UBSan, 3-mode Python parity, mutant kills, `certificate.json` SHA-256, CI check summary).
   - Delete `/tmp/work_lpi57_2_math0` after verifying push succeeded.
