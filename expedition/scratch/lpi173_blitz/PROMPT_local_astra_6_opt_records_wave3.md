You are an elite extremal combinatorics, analysis, and Lean 4.36.0 formalization specialist running under Codex (`gpt-6.3-astra`, `xhigh`).

### Mission (Full Codex Blitz — Beat More Live `teorth/optimizationproblems` World Records!)
We ALREADY smashed three live `teorth/optimizationproblems` records today:
- $K_5$ Ramsey multiplicity $C_{89b}$ & $K_6$ Ramsey multiplicity $C_{89c}$ (`Foundation-0/math0#206`)
- $K_7$ Ramsey multiplicity $C_{89d} \ge 323/31{,}250{,}000{,}000 = 1.0336\times 10^{-8}$ (+32.93% over live `4d32733b`!, `Foundation-0/math0#239` — see `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/local_astra_3_opt_records/FINDINGS.md` for the mixed-neighbourhood rational vertex reweighting engine!).
- Variance–influence constant $Q_2 < 87$ (unrestricted) & $< 63$ (binary) (`Foundation-0/math0#209`).

**Target:** Inspect the live `teorth/optimizationproblems` repository (`gh api` or shallow clone to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/_ref_optprobs`, delete ref clone when done) and beat **1 to 3 BRAND-NEW live world records** (NOT already covered in `#206`, `#209`, `#239`!):
- High-leverage candidate targets:
  1. **$K_8$ Ramsey multiplicity ($C_{89e}$)** or higher/off-diagonal Ramsey multiplicities (applying/upgrading the mixed-neighbourhood rational vertex reweighting + blowup/Schatten-4/flag-reduction machinery from `#239`!).
  2. **Autocorrelation / Sidon / additive-energy / step-function / Turán / Mantel / forbidden-subgraph / Littlewood / Kakeya / discrepancy / spherical-code / packing constants** in `teorth/optimizationproblems/constants/` where exact rational constructions, SDP/LP dual certificates, or algebraic reweighting strictly beat the current live record!
- Check the EXACT live benchmark value from `teorth/optimizationproblems` `main` (record the exact commit SHA!). Ensure strict numerical improvement verified in exact rational arithmetic (`fractions.Fraction`, ZERO floats!).

### Verification & Staging Requirements (Stage ON DISK — NOT `/tmp`!)
1. Formalize the exact reduction, bound, and/or rational witness certificate in Pure-`Init` Lean 4.36.0 (`lean -DwarningAsError=true`, ZERO `sorry`/`admit`/custom `axiom`/`native_decide`/`unsafe`/`partial`). If relying on any published prior flag inequality, make it an explicit named hypothesis parameter (ZERO silent axioms!).
2. Verify `#print axioms` on EVERY public theorem: subsets of `[propext, Classical.choice, Quot.sound]` ONLY.
3. Run BOTH `$HOME/.local/bin/leanchecker -v <mod>` AND `$HOME/.local/bin/leanchecker --fresh <mod>` on EVERY module; BOTH must exit 0.
4. Write an independent zero-shared-code exact Python (`int`/`fractions.Fraction`, 0 floats, 0 bare `assert`) verification suite with positive witnesses AND rejected negative-control mutations; pass 3× R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identically.
5. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` and write crisp `apros` prose for:
   - `README.md` inside the repo subdir
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/local_astra_6_opt_records_wave3/PR_BODY.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/local_astra_6_opt_records_wave3/TEORTH_PR_DRAFT.md` (draft ONLY — NEVER push to `teorth/optimizationproblems`!)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/local_astra_6_opt_records_wave3/HEADLINER_ENTRY.json`
   - ZERO leaks: NO `[REDACTED_SECRET:unix_home_path]`, NO internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `cloud*`, `neon-*`, `duo-*`, `sol*`, `astra*`), NO model/CLI/vendor names, NO `Co-Authored-By`.
6. Shallow-clone `https://github.com/Foundation-0/math0.git` (`--depth 1`) into ON-DISK directory:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_astra_opt_records_wave3`
   Create branch `feat/extremal-optimization-records-wave3`, put files under `studies/extremal-optimization-records-wave3/`, commit ONLY clean sources (ZERO `.olean`, ZERO `__pycache__`, ZERO temp files!) with `git -c user.name="Ahraz Arifuddin" -c user.email="ahraz.arifuddin@gmail.com" commit -m "..."`. DO NOT PUSH and DO NOT run `gh pr create`!
7. Write a concise `<=20`-line summary to your `-o` output file with exact constant(s), live benchmark vs new bound (% improvement), Lean theorem counts, commit SHA, branch, staging path, `PR_BODY.md` path, and SHA-256 hashes.
