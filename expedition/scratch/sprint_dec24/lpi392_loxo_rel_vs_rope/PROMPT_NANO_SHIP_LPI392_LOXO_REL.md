Ship the audited `loxo-rel` versus RoPE retrieval & obstruction study as a clean pull request to `Moissanite-Labs/weft-loom`.

## Source Deliverable (DO NOT MODIFY SOURCE FILES)
- Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi392_loxo_rel_vs_rope/deliverable`
- Target repository: `Moissanite-Labs/weft-loom`
- Target branch: `study/loxo-rel-vs-rope`
- Target path inside repo: `studies/loxo-rel-vs-rope/`
- Expected receipt file (write when done): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi392_loxo_rel_vs_rope/NANO_SHIP_LPI392_LOXO_REL_RECEIPT.md`

## Mandatory Steps (Execute Carefully)
1. **Read the external prose skill first:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` so the PR title and body strictly match the required register, British spelling, direct tone, and formatting rules.
2. **Pre-flight source checksum check:** Run `(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi392_loxo_rel_vs_rope/deliverable && sha256sum -c SHA256SUMS)` and confirm `13/13 OK`. Do NOT modify any file inside `deliverable/`.
3. **Fresh isolated clone on SSD (NOT `/tmp`):**
   - `rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi392_loxo_rel && mkdir -p [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi392_loxo_rel`
   - `gh repo clone Moissanite-Labs/weft-loom [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi392_loxo_rel/repo -- --depth 1`
   - Check `git branch -r` and `gh pr list --repo Moissanite-Labs/weft-loom --state open` to confirm no PR already exists for `studies/loxo-rel-vs-rope/`. Also inspect `studies/` and `.github/workflows/` briefly so your layout fits repo conventions cleanly.
4. **Stage files cleanly on branch `study/loxo-rel-vs-rope`:**
   - `git checkout -b study/loxo-rel-vs-rope`
   - `mkdir -p studies/loxo-rel-vs-rope`
   - Copy all 13 files listed in `SHA256SUMS` PLUS `SHA256SUMS` itself (14 files total) into `studies/loxo-rel-vs-rope/` preserving `lean/` subdirectory structure. Confirm zero `.lake/`, `__pycache__/`, `.pyc`, or temporary files are staged.
   - Verify `(cd studies/loxo-rel-vs-rope && sha256sum -c SHA256SUMS)` gives `13/13 OK`.
   - Verify prose gate on copied docs: `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py studies/loxo-rel-vs-rope/README.md studies/loxo-rel-vs-rope/FINDINGS.md studies/loxo-rel-vs-rope/LOXO_REL_VS_ROPE_REPORT.md --dupes --strict` (must be 0 failures).
5. **Draft & gate the PR body:**
   - Write the PR body to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi392_loxo_rel/PR_BODY.md`.
   - Keep it grounded strictly in `deliverable/FINDINGS.md` and `deliverable/README.md`:
     - Evaluates exponential-damped rotary positional scoring (`loxo-rel` family) against RoPE and RoPE+ALiBi across 16 paired seeds x 512 examples (length 24 to 144, Holm-corrected across all 252 two-sided sign tests): pure exponential damping helps local offset copying (`99.78%` vs `12.32%`, `+7165/8192`, Holm `p = 63/8192`) while hurting distant first-token recall (`13.84%` vs `99.93%`, `-7052/8192`, Holm `p = 63/8192`); leaving half the heads undamped (Hybrid) wins the combined task against RoPE (`76.07%` vs `9.33%`, `+5468/8192`, Holm `p = 63/8192`) and leads RoPE+ALiBi on 13 of 16 seeds (`76.07%` vs `37.44%`, raw `p = 697/32768`, Holm `p = 1`).
     - States scope honestly: tests rotary scores with fixed gains and real softmax, leaving the public complex attention rule untested; does not claim a universal advantage; credits the public `spinor-llg-bench` reconstruction (`N0` prior art).
     - Summarises the formal Lean 4 and algebraic limits: Lorentz lift `eta(g_m p, g_n q) = eta(p, g_{n-m} q)` (indefinite signature, possible `cosh(da)` growth), `S^3` Hopf spinor gain identity `a_+(Delta)^2 + a_-(Delta)^2 = 2`, and the exact obstruction that unclipped `a_+(Delta) = sqrt(2 * sigma(-2*gamma*Delta))` for `gamma != 0` has unbounded Hankel rank, ruling out an exact fixed-dimension linear recurrent state (whereas clipped tails collapse to finite rank).
     - Notes verification: 65 named Lean 4 theorems verified with `lake build`, `leanchecker --fresh LoxoRelVsRope`, and `#print axioms` (standard axioms only, zero `sorry`/custom axioms), 3-mode Python parity (`-I -B`, `-I -O -B`, `-I -B -W error`), and `13/13` `SHA256SUMS` match.
   - Strict hygiene: ZERO internal IDs (`LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`), ZERO `/home/` paths or usernames, ZERO em-dashes (U+2014), ZERO model/vendor/CLI names.
   - End the PR body with the exact footer on its own final line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi392_loxo_rel/PR_BODY.md --dupes --strict` and iterate until `0` failures and `0` warnings!
6. **Commit, push, open PR, and verify live read-back + CI:**
   - Commit with a clean conventional commit message (no internal IDs, no model names), push `origin study/loxo-rel-vs-rope`, and create PR against `main` via `gh pr create --repo Moissanite-Labs/weft-loom --base main --head study/loxo-rel-vs-rope --title "<clean title>" --body-file [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi392_loxo_rel/PR_BODY.md`.
   - Read back the live PR body (`gh pr view <num> --repo Moissanite-Labs/weft-loom --json body -q .body > [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi392_loxo_rel/LIVE_BODY.md`) and run `verify_apros_gate.py --dupes --strict` on `LIVE_BODY.md` (`0` failures).
   - Inspect `gh pr checks <num> --repo Moissanite-Labs/weft-loom` (wait up to ~90s if a quick workflow is running; do not hang).
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_lpi392_loxo_rel`.
   - Confirm source deliverable checksums still pass `13/13 OK`.
7. **Write Receipt:** Write a crisp (`<=35` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi392_loxo_rel_vs_rope/NANO_SHIP_LPI392_LOXO_REL_RECEIPT.md` containing PR URL, PR number, commit SHA, branch, `SHA256SUMS` status, local + live `apros` gate result, and CI status.

## Strict Safety Rules
- NEVER run `pkill` or `killall`.
- NEVER run `leanchecker --help`.
- NEVER modify anything inside `deliverable/`.
