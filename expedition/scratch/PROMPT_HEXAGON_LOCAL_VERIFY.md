# Task: Local Independent Build & Kernel Verification of `ec-dlog-lean-v1` (`vibe/mistral-5-0-flash`)

**Objective (SOP-12 auto-dispatch — Law 3/4 upgrade from `GENUINE_SPEC_UNVERIFIED_BUILD`):**
Independently test whether the shipped Lean 4.30.0-rc2 verification kit at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_ecdlp_audit/ec_dlog_lean` ACTUALLY passes local kernel / external proof-checker verification (`GENUINE_SPEC_AND_VERIFIED` vs `BUILD_FAILED_OR_DISCREPANT`).

## Strict Host Safety & Isolation Rules (K-06)
- **DO NOT** alter the user's global default `elan` toolchain (`elan default` MUST remain unchanged — check `elan default` before and after!).
- **DO NOT** run unbounded parallel builds: use `--jobs 2` max AND wrap any `lake build` / `check.py` / `verify-packed.sh` / `cargo` build with:
  `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --pool lean --min-mem-gib 8 --timeout-seconds 900 -- <cmd>`
- Keep all temporary artifacts, unpacked zips, or build outputs inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_lean_verify/` (leave the original `ec_dlog_lean/` tree clean if possible, or copy minimal required files). Check `df -h "$HOME"` first to make sure plenty of disk space exists (>20 GB) before installing any toolchain or unpacking!

## Exact Steps
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_ecdlp_audit/ec_dlog_lean/checks/` (`verify-packed.sh`, `Expected.lean`, `Links.lean`, README) and `certified/check.py` and `lean-toolchain` and `lakefile.toml`. Also check what already exists in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_ecdlp_audit/` (is `ec-dlog-lean-proof.zip` or a `.export` file already downloaded, or what public URL does `verify-packed.sh` / `README.md` point to?).
2. **Fastest Independent Kernel Path First (External Proof Checker + Export):**
   - If the repo includes (or links to a public) Lean export / packed proof artifact + `checks/verify-packed.sh` (using `nanoda` / `con-leche` / `lean4checker`), inspect `verify-packed.sh` line-by-line for safety (ZERO suspicious commands!) and run it locally on the exported proof + independently verify the SHA-256 between the source files and the checked export/theorems!
3. **Direct Lean 4.30.0-rc2 Source Build Path (if feasible within time/disk/RAM budget):**
   - Check `elan toolchain list` and whether `leanprover/lean4:v4.30.0-rc2` is installed or fetchable, and whether Mathlib@5450b53 oleans are cached or downloadable (`lake exe cache get`).
   - If Mathlib cache downloads cleanly in <2 min and `certified/check.py` can run `--jobs 2 --fresh` within budget, run it and capture full axiom printout (`#print axioms elliptic_discrete_logarithm`, `all_finite_fields`, `single_tape`, and standalone `GaussTape` theorem) + `PrimaryExamples.lean` concrete $\mathbb{F}_2/\mathbb{F}_3/\mathbb{F}_5/\mathbb{F}_{25}/\mathbb{F}_{27}$ outputs!
   - If full 522-module rebuild exceeds budget, build & kernel-verify at minimum the top specification + standalone `GaussTape` + `PrimaryExamples` modules OR run `checks/verify-packed.sh` to completion, and document EXACTLY what was independently executed vs what remains unbuilt (honest Law 4!).
4. **Write Deliverables in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_lean_verify/`:**
   - `FINDINGS.md` (**STRICTLY `<=35` lines**):
     * Upgraded Law-4 Verdict: `GENUINE_SPEC_AND_VERIFIED` | `EXPORT_VERIFIED_SOURCE_PARTIAL` | `BUILD_FAILED_OR_DISCREPANT` | `BLOCKED_TOOLCHAIN` (exact reason).
     * Exact commands executed, exit codes, wall times, axioms printed (`propext, Classical.choice, Quot.sound` only?), Nanoda / con-leche / `leanchecker` declaration counts.
     * Whether `PrimaryExamples.lean` concrete finite-field witnesses executed and matched expected discrete logs.
     * Standalone `GaussTape.lean` verification status (for `incentre-lattices`/`siliquant` reuse).
     * Confirmation that `elan default` was untouched and `SHA-256` of `REPORT.md`.
   - `REPORT.md`: Complete forensic verification log with verbatim outputs, SHA-256 receipts, and honest residual-risk accounting.
