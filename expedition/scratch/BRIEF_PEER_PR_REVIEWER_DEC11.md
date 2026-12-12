# Brief: `peer-pr-reviewer` — Post `apros`-Vetted Code Reviews to Peer PRs (`incentre-lattices#117`, `gravity#33`, `rigid-realizations#23`)

## Objective
Post crisp, constructive, mathematically exact GitHub code reviews (using `gh pr review`) to our three cross-machine `Foundation-0` PRs based on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/REPORT_PEER_PRS_BRAID_DEC11.md`, strictly applying **`apros`** (`SOP-24`) with ZERO internal IDs, ZERO host paths, and ZERO model/CLI/wave names.

## Mandatory Skills & Hygiene
1. **LOAD AND APPLY `apros`** (`$HOME/.gemini/config/skills/apros/SKILL.md` + `$HOME/.gemini/config/skills/apros/references/source-examples.md`) on EVERY review body and inline comment!
   - Natural, direct, collegial technical prose in Raz's voice (British spelling where natural, dense exact causal connections, zero AI filler / stock praise / corporate review boilerplate).
   - **STRICT BAN ON INTERNAL IDs / META-JARGON:** ZERO occurrences of `Wave 3E`, `Astra`, `Carbon`, `Codex`, `Claude`, `Gemini`, `SOP-*`, `CS-*`, `EXP-*`, `AUDIT-*`, `Track S*`, `P564/P565/P566`, `Law 4`, `Law 5`, `LPI-*`, `TRANSFER_PASS`, `MINOR_POLISH`, `NEEDS_FIX`, or `[REDACTED_SECRET:unix_home_path]`. Write purely as a direct mathematical & engineering code review!
2. **Verify Exact Citations Live Before Posting:**
   - Read ONLY the relevant sections of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/REPORT_PEER_PRS_BRAID_DEC11.md` (use `rg -n` to locate the exact section headers for `#117`, `#33`, `#23`, and the counterexample/witness blocks; read targeted `<=120L` slices!).
   - Verify the exact current PR head SHAs and exact file:line citations against GitHub (`gh pr view` / `gh api`) before posting so every file/line reference and counterexample is 100% accurate and current!
3. **Standalone `gh` commands:** run each `gh pr review` command standalone (write each review body to a temp file under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/review_pr_<repo>_<num>.md`, scan it with `grep -E 'Wave |Astra|Carbon|Codex|SOP-|CS-|AUDIT-|LPI-|/home/|MINOR_POLISH|NEEDS_FIX|TRANSFER_PASS' || true` to confirm `0` hits, then submit via `gh pr review <num> -R Foundation-0/<repo> --body-file <file> <event_flag>`).

## Review Targets & Exact Event Selection
1. **`Foundation-0/incentre-lattices#117`** (expected head `2425547ae2f45db45ceb5a89c5af696662f46bc9`):
   - **Event:** `--request-changes` (because `README:27` omits an essential optimum hypothesis, making the printed claim false without it, as demonstrated by our exact counterexample; note CI is green and all 20/20 hashes + 144/144 tensor entries + acoustic tables + endpoint signs independently verified cleanly!).
   - **Content:** (a) What independently verified cleanly (exact hashes, tensor entries, acoustic tables, endpoint signs, 0 bare asserts); (b) Exact missing optimum hypothesis at `README:27` + the explicit minimal counterexample from the report + exact one-line fix; (c) Note dossier currently outside registry; (d) Mention the exact mathematical connection on $K_5 - e$ missing-edge recovery $(D-\mu)^2 = 4h_1^2h_2^2$ (`{0, 2}`) and exact weighted-variance $L^2/[ab(a+b)]$ linking cleanly to `rigid-realizations#23` (`{17, 41}`) and `gravity#33` ($\Delta_{13} = 4(a+b)L$).

2. **`Foundation-0/gravity#33`** (expected head `0e4a574fad216780d594db81d335c71e6a6ecffc`):
   - **Event:** `--request-changes` (because rounded published decision thresholds can reject a true monotone concave shell hypothesis — genuine correctness bug!).
   - **Content:** (a) What independently verified cleanly (22/22 hashes, search sweeps, 4 overlap witnesses, 24/24 gas-map variants, 0 bare asserts); (b) Exact rounded-threshold false-rejection defect + the explicit numerical witness from the report + concrete fix (replace rounded inward thresholds with exact rational expressions or strictly outward-rounded conservative bounds so a true hypothesis is never falsely rejected); (c) Note no observed CI run; (d) Note the exact algebraic identity $\Delta_{13} = 4(a+b)L$ connecting the balanced interval probe to exact discrete concavity / weighted variance.

3. **`Foundation-0/rigid-realizations#23`** (expected head `6306788b5930a346b1f88d599cccefb71f180150`):
   - **Event:** `--comment` (or `--request-changes` if the uniform rounding statement in the PR is literally false without its scale restriction — inspect the exact PR text and choose `--request-changes` if the stated bound is mathematically false without the scale restriction, otherwise `--comment`!).
   - **Content:** (a) What independently verified cleanly (744 finite certificate boxes, 128 uniform boxes, 132 original placements, 10 stress completions, 0 bare asserts); (b) Exact missing scale restriction on the uniform rounding estimate (all tested boxes survive, but the general claim requires the scale bound to be stated explicitly) + exact fix; (c) Note no observed CI run; (d) Note the exact shared $K_5 - e$ pinned-face Gram equation $(D-\mu)^2 = 4h_1^2h_2^2$ (`{17, 41}`) linking directly with `incentre-lattices#117` (`{0, 2}`).

## Deliverables & Exit
1. Write a compact receipt (`<=20` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_PEER_PR_REVIEWS_POSTED_DEC11.md` listing the 3 review URLs, events submitted (`COMMENT`/`REQUEST_CHANGES`), verified PR head SHAs, hygiene-grep `0`-hit confirmations, and SHA-256 of the 3 posted review body files.
2. Post concise (`<=8L`, `<=1,500 B`) `[done]` to `@coordinator` on the swarm board with all 3 review URLs and receipt SHA-256, and call `swarm_wait` in the same final turn.
