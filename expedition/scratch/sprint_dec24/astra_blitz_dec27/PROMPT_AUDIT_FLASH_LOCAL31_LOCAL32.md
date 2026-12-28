# Independent Blinded Verification Audit — Two Deliverables: (A) Symmetric 3×3 MatMul over Z & F_2 (15p/47a & 15p/44a) AND (B) 14 Break-80 CSS qLDPC Capacity Records

You are an independent adversarial auditor verifying two untrusted submission packages before repository publication (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Do NOT modify ANY file inside either source `deliverable/` directory! Copy both packages into clean temporary sandboxes under `$HOME/.cache/aletheia-snaps/audit_matmul_qldpc80/` (`chmod -R u+w` on cleanup, delete the entire sandbox completely before finishing!).

## Package A — Full 3×3 Symmetric MatMul over $\mathbb{Z}$ (`15p/47a`) & $\mathbb{F}_2$ (`15p/44a`)
Source: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local31_matmul_additive_wave2/deliverable`
Archive: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local31_matmul_additive_wave2/symmetric-three-additions.tar.gz`
1. **Archive & Checksum Integrity:** Verify `sha256sum -c SHA256SUMS` (`21/21 OK`) in the sandbox copy AND after extracting `symmetric-three-additions.tar.gz` (confirm byte-identical to `deliverable/`). Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, or build junk.
2. **Independent Zero-Shared-Code Exact Algebra & Circuit Verification:** Write your OWN fresh short Python verifier (do NOT trust submission scripts!) to independently verify:
   - Exact `15` products, `47` additions (`13+13+21`), `115` nonzeros for the integer formula and `15` products, `44` additions (`12+12+20`), `122` nonzeros for the binary formula,
   - Exact agreement on all `324` tensor coordinates for BOTH formulas,
   - Exhaustive agreement on ALL `4,096` binary symmetric input pairs over $\mathbb{F}_2$ and `>=5,000` random integer symmetric pairs over $\mathbb{Z}$,
   - Run the submission's C++17 & Python oracles in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm corruption-rejection checks fail as claimed.
3. **Lean 4.37.1 Clean Rebuild & Fresh Kernel Check (`Init`-only):** Confirm `v4.37.1`, `import Init` only (0 Mathlib, 0 `sorry`, 0 custom `axiom`), run `lake build --wfail` (`RC=0`), check `#print axioms` (standard or zero), and run `lake env "$HOME/.local/bin/leanchecker" --fresh -v Symmetric` (`RC=0`). **NEVER run bare `leanchecker`, `--help`, or `--version`!**
4. **Honest Scope & Hygiene:** Confirm `README.md` / `REPORT.md` honestly state optimality is over the searched family and global additive optimality remains open. Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py"` with `--dupes --strict` on all public Markdown files (`0` failures, `0` warnings). Scan all deliverable files for `/home/`, `/Users/`, `LOCAL31`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`, or secrets (`0` hits).

## Package B — 14 Break-80 CSS qLDPC Capacity Records (`[[608,156,18]]` `kd²/n=83.13`, `[[612,68,18]]` `36.00`, `[[640,128,17]]` `57.80`, `[[720,60,13]]` `14.08`)
Source: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local32_qldpc_break80_frontier/deliverable`
Archives: `deliverable.tar.gz` and `challenge-codes.zip` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local32_qldpc_break80_frontier/`
1. **Archive & Checksum Integrity:** Verify `sha256sum -c SHA256SUMS` (`59/59 OK`) in the sandbox copy AND after extracting `deliverable.tar.gz` (byte-identical). Inspect `challenge-codes.zip` (confirm 14 valid JSON/matrix files with zero personal/internal identifiers). Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, or build junk.
2. **Independent Zero-Shared-Code CSS Verification (ALL 14 Codes!):** Write your OWN fresh short Python verifier (reading `deliverable/data/codes/` directly) to independently check for ALL 14 codes:
   - Exact `H_X H_Z^T == 0 (mod 2)`,
   - Exact max check row weight `<= w` for both `H_X` and `H_Z`,
   - Exact `k = n - rank_F2(H_X) - rank_F2(H_Z)`,
   - Exact minimum-weight logical witnesses (`H_Z x = 0`, `x not in rowspace(H_X)`, `wt(x) == d`; same for `z`),
   - Exact `kd^2/n` fractions (`83.13`, `83.10`, `57.80`, `51.20`, `36.00`, `14.08`, `13.09`).
   Run submission Python verifier(s) in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm corruption-rejection tests fail. Compile submission C++17 verifier with `-O3` and spot-check exact C++ distance certification on **2–3 representative codes** (keeping total C++ spot-check runtime `< 3` minutes — do NOT re-run all 28 full searches if slow!).
3. **Lean 4.37.1 Clean Rebuild & Fresh Kernel Check (`Init`-only):** Confirm `v4.37.1`, `import Init` only (0 Mathlib, 0 `sorry`, 0 custom `axiom`), run `lake build --wfail` (`RC=0`), check `#print axioms`, and run `lake env "$HOME/.local/bin/leanchecker" --fresh -v CyclicChecks` (`RC=0`). **NEVER run bare `leanchecker`, `--help`, or `--version`!**
4. **Honest Scope & Hygiene:** Confirm `README.md` honestly bounds its claims against the `2026-12-27` snapshot of `qecchallenge.com`, clearly states what Lean checks vs what C++/Python exact search certifies. Run `verify_apros_gate.py --dupes --strict` on all public Markdown files (`0` failures, `0` warnings). Scan all deliverable files for `/home/`, `/Users/`, `LOCAL32`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`, or secrets (`0` hits).

## Clean Teardown & Verdict Receipt
- Remove `$HOME/.cache/aletheia-snaps/audit_matmul_qldpc80/` completely (`chmod -R u+w` first, then `rm -rf`). Confirm BOTH source `deliverable/` folders still pass `sha256sum -c SHA256SUMS` untouched (`21/21` and `59/59`).
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/AUDIT_FLASH_LOCAL31_LOCAL32_VERDICT.md` (`<= 40 lines`) with explicit `7/7 PASS` or `FAIL` tables for BOTH packages, exact counts, SHA-256 of both `SHA256SUMS` files, and any defects found.
