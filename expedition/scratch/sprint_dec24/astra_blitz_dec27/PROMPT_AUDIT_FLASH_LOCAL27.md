# Independent Blinded Verification Audit — 15 Ultra-Frontier CSS qLDPC Codes (`kd^2/n` up to `66.25`)

You are an independent adversarial auditor verifying an untrusted submission package before repository publication (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Do NOT modify any file inside the source directory! Copy it to `$HOME/.cache/aletheia-snaps/audit_qldpc15/` (`chmod -R u+w` on cleanup, delete completely before finishing!).

## Package Under Audit
- Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local27_qldpc_ultra_frontier/deliverable`
- Archive: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local27_qldpc_ultra_frontier/deliverable.tar.gz`

## Mandatory 7-Point Adversarial Audit Checklist (BOUNDED TIME — DO NOT RE-RUN FULL C++ SEARCH TREES!)
1. **Archive & Checksum Integrity:** Verify `sha256sum -c SHA256SUMS` exits 0 (`60/60`) in the sandbox copy AND after extracting `deliverable.tar.gz`. Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, or build junk in `deliverable/`.
2. **Independent Zero-Shared-Code Mathematical & Computational Audit:**
   - Write a fresh short independent Python verifier checking ALL 15 CSS codes (`352..496` qubits, `w=5..8`): exact `H_X H_Z^T == 0 (mod 2)`, max check weight `<= w`, exact `k = n - rank(H_X) - rank(H_Z)`, AND verify ALL 30 explicit minimum-weight logical witnesses (`H_Z x = 0`, `x not in rowspace(H_X)`, `wt(x) == d_X`; same for `z`)!
   - Run the submission's 3-mode Python verifier (`-I -B`, `-I -O -B`, `-I -B -W error`) + corruption rejections.
   - **TIME BOUND FOR C++:** Compile the C++ verifier to confirm it builds cleanly, inspect the full exact-distance proof logs/outputs, and spot-check ONLY the 2 fastest/smallest codes in C++ (cap any single C++ run at `timeout 90`). Do NOT run a multi-million-node C++ distance search across all 15 codes!
3. **Lean 4.37.1 Clean Rebuild & Fresh Kernel Check (`Init`-only):**
   - Confirm `lean-toolchain` is `v4.37.1`, ONLY `Init` imported (NO Mathlib, NO `sorry`, NO custom `axiom`), run `lake build --wfail` (`RC=0`), inspect `#print axioms`, and run `lake env "$HOME/.local/bin/leanchecker" --fresh -v CyclicChecks` (`RC=0`, verifying all 254 theorems).
   - **CRITICAL RAM SAFETY RULE:** NEVER invoke bare `leanchecker`, `leanchecker --help`, or `leanchecker --version`! ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh -v CyclicChecks` inside the sandbox's `lean/` directory!
4. **Honest Scope Check:** Confirm `README.md` / `FINDINGS.md` honestly state baselines, clearly distinguish what Lean proves vs exact executable C++ branching, and keep global priority open.
5. **External Prose & Hygiene Gate:** Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py"` with `--dupes --strict` on all public Markdown docs (`0` failures, `0` warnings). Scan all files in `deliverable/` for `/home/`, `/Users/`, internal IDs (`LOCAL27`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`), or secrets (`0` hits).
6. **Clean Teardown:** Remove `$HOME/.cache/aletheia-snaps/audit_qldpc15/` completely (`chmod -R u+w` first) and confirm the source `deliverable/` still passes `sha256sum -c SHA256SUMS` untouched.
7. **Verdict Receipt:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/AUDIT_FLASH_LOCAL27_VERDICT.md` (`<= 35 lines`) with explicit `7/7 PASS` or `FAIL` table, exact counts, `SHA256SUMS` digest, and any defects found.
