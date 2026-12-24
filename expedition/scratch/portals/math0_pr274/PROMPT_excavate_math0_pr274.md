# Task: Excavate, Independently Verify, and Peel Peer Contribution `Foundation-0/math0` PR #274

You are excavating a brand-new peer pull request **`Foundation-0/math0#274`**.

## Output Directory
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr274/`

## Exact Steps
1. **Fetch Live State & Files:**
   - Run `gh pr view 274 --repo Foundation-0/math0 --json number,title,state,isDraft,author,body,commits,files,comments,reviews,headRefOid,headRefName` and save to `pr274_meta.json`.
   - Shallow-fetch `pull/274/head` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr274/checkout` (`git init`, `git remote add origin https://github.com/Foundation-0/math0.git`, `git fetch --depth 10 origin pull/274/head:pr274`, `git checkout pr274`).
   - Read ALL added/modified files in full (markdown, Python, Lean, shell scripts, SHA256SUMS, audit logs — DO NOT skim!).
2. **Independent Replay & Adversarial Verification (Laws 2, 3, 4):**
   - Replay any `SHA256SUMS`, Python scripts (under 3-mode R4: `-I -B`, `-I -O -B`, `-I -B -W error`), and Lean files (`lake build` + `leanchecker -v` & `--fresh` if Lean is included; scan for `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`).
   - Write an independent zero-shared-code exact-arithmetic verifier `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr274/verify_pr274.py` (`int` / `fractions.Fraction` ONLY, 0 floats, 0 bare `assert`s) testing the PR's core mathematical claims, edge cases, negative controls, AND trying to extend or sharpen the PR's results one layer deeper! Run 3-mode R4 parity on `verify_pr274.py` and record the byte-identical SHA-256.
   - Audit honest novelty & prior art (`N0`/`N1`/`N2`), checking overlaps/bridges with our existing `Foundation-0/math0` studies (`#200`–`#275`), `math0#211`, `math0#270`, `continuum#90`, and `openai/math#10`.
3. **SOP-19 Interposition & SOP-27 Layer-Peeling:**
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "Foundation-0/math0 PR #274" --text "<domain-stripped bare primitives>" --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr274/interpose_pr274.json`.
   - Apply SOP-27 Recursive "Why?" peeling (T1–T4 false-bedrock sieve) to the PR's core mechanism and any surprises/walls/open questions it raises.
4. **Disk Hygiene & Deliverables:**
   - Remove the temporary `checkout/` directory (`rm -rf .../checkout`) once done.
   - Write 3 clean files inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr274/`:
     1. `REPORT_PR274.md` — full technical dissection, replay results, independent oracle results, Law-4 prior-art audit, SOP-19/27 peel, and concrete follow-up strikes.
     2. `SUMMARY_PR274.md` (`<=30 lines`) — crisp executive receipt for coordinator & PI.
     3. `COMMENT_PR274.md` — ready-to-post direct, collegial, technically rigorous collaborative review comment for `Foundation-0/math0#274` (zero `/home/`, zero internal IDs like `LPI-`/`SOP-`/`CS-`/`EXP-`/`pp1..5`, zero model/CLI/vendor names, zero `Co-Authored-By`). Do NOT post it to GitHub yourself — coordinator will review and post!
