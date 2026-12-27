You are shipping an independently cross-family audited (`PASS`, zero pre-ship fixes required) solid-state battery finite-thickness dendrite tightening study (`R3`) to `[REDACTED_SECRET:private_org_ref]` as a clean pull request.

### Source Material
- Audited deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v8_ssb_dendrite_wall/r3_deliverable/`
- Audit verdict (`PASS`, 0 blockers, 10/10 SHA-256, 3-mode parity exact, 14/14 Lean theorems compiled + `#print axioms` clean, `apros 0/0`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v8_ssb_dendrite_wall/AUDIT_FLASH_R3_VERDICT.md`

### Target Repository & Branch
- Repo: `[REDACTED_SECRET:private_org_ref]`
- Branch: `study/ssb-dendrite-finite-thickness-r3` (branch cleanly from latest `origin/main` in a clean temp clone `/tmp/ship_v8_r3` — delete `/tmp/ship_v8_r3` after pushing and verifying!)
- Target path inside repo: `studies/ssb-dendrite-finite-thickness-r3/`
- Do NOT touch any files outside `studies/ssb-dendrite-finite-thickness-r3/`.

### Exact Pre-Ship Steps
1. Clone `[REDACTED_SECRET:private_org_ref]` fresh into `/tmp/ship_v8_r3`, create branch `study/ssb-dendrite-finite-thickness-r3`, copy all files from `r3_deliverable/` into `studies/ssb-dendrite-finite-thickness-r3/` (NEVER include `.lake/` or `*.olean` caches!).
2. Verify inside `studies/ssb-dendrite-finite-thickness-r3/`:
   - `sha256sum -c SHA256SUMS` exits 0 (10/10 OK).
   - Zero bare `assert` in `.py` files; zero hits for `/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, model/vendor/CLI names, or U+2014 em-dashes (`—`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `R3_SSB_FINITE_THICKNESS_REPORT.md` (all must exit 0 with 0 failures!).
3. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first, then draft `/tmp/pr_body_v8_r3.md` in crisp, grounded, Raz-clean prose:
   - Zero em-dashes (U+2014), zero internal IDs, zero `/home/` paths, zero hype.
   - Summarize the verified quantitative findings cleanly:
     - 40 certified continuous-depth (`0..20 um`) designs across `7,342` depth intervals, 15 certified upper-bound weights, 19 critical orbits, 18/18 tampered controls rejected, byte-identical across 3 Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
     - Bare LLZO at `0.1 mm` with mirrored both-face skins reaches `8.19 mA/cm^2` achieved / `8.36 mA/cm^2` upper bound (cannot cross `10 mA/cm^2`); adding `1 Ohm cm^2` contact resistance reaches `10.78 / 10.99 mA/cm^2`.
     - Holding the far face flat removes the finite-thickness bending penalty ($\Phi = 1.883 \to 1.009$ at $a/h = 0.4$), raising bare LLZO to `13.82 mA/cm^2`.
     - Exact reverse-pulse crossover criterion $((1+\zeta)^3 - 1)(1-r)(1-2D)/D < 3$ matches 24/24 field cases (21 lower than DC, 3 higher than DC), with $D \ge 1/2$ guaranteed favorable (`long_duty_always_gains`).
     - 14 Lean 4 theorems in `FiniteThicknessLimit.lean` (`#print axioms`: `{propext, Classical.choice, Quot.sound}` only, zero `sorry`/custom axioms, `lean_replay.txt` sealed), `10/10 SHA256SUMS OK`.
   - End `/tmp/pr_body_v8_r3.md` with the exact once-per-thread footer:
     `> Automated posting by agentic team with human oversight.`
   - Verify `/tmp/pr_body_v8_r3.md` passes `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr_body_v8_r3.md --dupes --strict` with 0 failures!
4. Commit cleanly, push `study/ssb-dendrite-finite-thickness-r3`, and open the PR against `main` via `gh pr create --repo [REDACTED_SECRET:private_org_ref] --base main --head study/ssb-dendrite-finite-thickness-r3 --title "Add finite-thickness solid-state battery dendrite ceilings and reverse-pulse crossover study" --body-file /tmp/pr_body_v8_r3.md`.
5. Live verification:
   - Read back the live PR body via `gh pr view <num> --repo [REDACTED_SECRET:private_org_ref] --json body --jq .body > /tmp/live_pr_body_v8_r3.md` and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/live_pr_body_v8_r3.md --dupes --strict` (0 failures!).
   - Check CI status (`gh pr checks <num> --repo [REDACTED_SECRET:private_org_ref]`, waiting up to ~120s for checks to settle).
   - Clean up `/tmp/ship_v8_r3` and `/tmp/*v8_r3*`.
6. Write a concise receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v8_ssb_dendrite_wall/NANO_SHIP_V8_R3_RECEIPT.md`
   containing: PR URL, PR number, branch, commit SHA, `SHA256SUMS` count, `apros` local+live gate results, and exact CI check states.
