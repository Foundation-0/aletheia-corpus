# Fast Finalizer: Stage `DeGregorioSpectralIndex` for `Foundation-0/math0` PR (Trophy PR #5)

You are finalizing an ALREADY-BUILT Phase-2 Lean 4.37.1 study in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/buckmaster_pde_inversion/math0_pr_stage`.
Time budget is tight (~6 minutes) — **REUSE** the already-compiled Lean 4.37.1 files in `/tmp`! Do NOT rewrite them from scratch!

## Existing Compiled Artifacts on Disk (REUSE DIRECTLY!)
- `/tmp/dgreg-main.ksbTrdqK/Ar.lean` (19,426 B — ALREADY compiled `rc=0`!)
- `/tmp/dgreg-main.ksbTrdqK/Rec.lean` (13,196 B)
- `/tmp/dgreg-main.ksbTrdqK/Outgoing.lean` (2,210 B — ALREADY compiled `rc=0`!)
- `/tmp/dgreg-main.ksbTrdqK/Main.lean` (6,731 B)
- `/tmp/dg-barrier/{Barrier,Slope,Combined,Audit}.lean` and `/tmp/dg-index-arith/{Arithmetic,Counts,Joined}.lean`
- `studies/degregorio-excited-spectral-index/verify_degregorio_index.py` (16,781 B)
- Reference report: `../NEON_AUDIT_DEGREGORIO_AND_MOTIVES.md` and `../ASTRA_BUCKMASTER_PDE_INVERSION.md`

## Required Deliverables in `studies/degregorio-excited-spectral-index/` (and `PR_BODY.md` + `STAGE_RECEIPT.md` in `math0_pr_stage/`)
1. **Assemble & Verify `studies/degregorio-excited-spectral-index/DeGregorioSpectralIndex.lean` (pure `import Init`, `0` `sorry`/`admit`/`axiom`):**
   - Combine the ALREADY-compiled modules from `/tmp/dgreg-main.ksbTrdqK/` (and `/tmp/dg-barrier/`, `/tmp/dg-index-arith/` as needed) into a single clean, self-contained `DeGregorioSpectralIndex.lean` proving the core exact algebraic & analytic-rational theorems of the De Gregorio excited-state spectral index (`H^{3/2}` unstable index `n - 1`, `H^2` unstable dimension `n - 1 - 2*floor(n*theta_*)`, exact rational recurrence/barrier bounds certifying `theta_* = 0.222056183900900592...`, derivative estimate `F_k'`, and skew-weight/energy identity).
   - **MUST wrap ALL `lean`/`leanchecker` calls with `host_resource_guard.py --pool lean`, and NEVER call `leanchecker --help`/`-h`!**
   - Compile cleanly:
     `ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec -- lean -DwarningAsError=true -o /tmp/DeGregorioSpectralIndex.olean DeGregorioSpectralIndex.lean`
   - Run standalone `leanchecker --fresh` (with `LEAN_PATH=/tmp`) wrapped in `host_resource_guard.py --pool lean --exec -- leanchecker --fresh DeGregorioSpectralIndex`.
   - Run `#print axioms` check confirming ZERO `sorryAx` or custom axioms, and count exact theorem/lemma total.
2. **R4 3-mode parity on `verify_degregorio_index.py`:**
   - Ensure `0` bare `assert`s, exact `int`/`Fraction` arithmetic (no floating-point claims for certified inequalities), and verify byte-identical stdout + `RC=0` across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
3. **Public-hygiene `README.md` (inside `studies/degregorio-excited-spectral-index/`) and `PR_BODY.md` (in `math0_pr_stage/`):**
   - Follow `apros` rules strictly: British English, plain ASCII punctuation (straight quotes, `-`/`--`, NO Unicode em-dashes or smart quotes), ZERO `/home/` paths, ZERO internal IDs (`LPI-*`, `SOP-*`, `Phase-*`, `Wave-*`, `N0`/`N1`/`N2`, `Miracle`, `Pilot`), ZERO AI model/vendor/CLI names.
   - Include at the top of `PR_BODY.md`:
     `> Automated posting note: this pull request was prepared and submitted by an automated research workflow on behalf of the maintainer; all code, proofs, and verification logs are open for human review before merging.`
   - Run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on BOTH `README.md` and `PR_BODY.md` until **`0/0` PASS**!
4. **Checksums & Leak Scan:**
   - Generate `studies/degregorio-excited-spectral-index/SHA256SUMS.txt` covering `DeGregorioSpectralIndex.lean`, `verify_degregorio_index.py`, `README.md` and verify `sha256sum -c SHA256SUMS.txt` passes `3/3 OK`.
   - Scan all staged files for `/home/`, `shahid`, `LPI-`, `SOP-`, `Phase-`, `Wave-`, `codex`, `astra`, `gemini`, `claude`, `mistral`, `grok` -> `0` hits!
5. **Write `STAGE_RECEIPT.md` (`<=40L`) in `math0_pr_stage/`** summarizing exact theorem count, `lean -DwarningAsError=true`, `leanchecker --fresh`, `#print axioms`, R4 3-mode parity, `SHA256SUMS.txt`, leak scan (`0`), and `apros --dupes --strict` (`0/0`).
