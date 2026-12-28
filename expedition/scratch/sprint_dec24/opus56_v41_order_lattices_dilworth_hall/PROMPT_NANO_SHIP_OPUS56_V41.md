You are shipping a fully verified, audited pure-mathematics study as a Ready (non-draft) PR to `[REDACTED_SECRET:private_org_ref]`.

EXECUTION RULE (CRITICAL):
- NEVER call `self.wait` or sleep/poll inside loops longer than bounded `gh pr checks --watch`! Run synchronous bash commands cleanly.
- ALWAYS keep `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`.
- NEVER modify the read-only source deliverable directory! Copy it into a clean temporary clone `/tmp/ship_order_lattices_def_pr` and delete `/tmp/ship_order_lattices_def_pr` + `/tmp/pr_*order_lattices*.md` when done.

SOURCE DELIVERABLE (READ-ONLY):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v41_order_lattices_dilworth_hall/deliverable/`

TARGET REPO & BRANCH:
- Repo: `[REDACTED_SECRET:private_org_ref]` (base `main`)
- Branch: `studies/order-lattices-dilworth-hall`
- Target path inside repo: `studies/order-lattices-dilworth-hall/`
- PR type: Ready (non-draft), matching `[REDACTED_SECRET:private_org_ref]#61`-`#64`.
- Author: `shahid arifuddin <shahid@askaconsult.com>` (`git config user.name "shahid arifuddin"` and `git config user.email "shahid@askaconsult.com"`). ZERO `Co-Authored-By` trailers!
- Commit title: `Add exact Lean 4.37.1 order, lattice, Dilworth and Hall study`

MANDATORY PRE-PUSH CHECKLIST:
1. Clone `[REDACTED_SECRET:private_org_ref]` into `/tmp/ship_order_lattices_def_pr` (`gh repo clone [REDACTED_SECRET:private_org_ref] /tmp/ship_order_lattices_def_pr -- --depth 1`), create branch `studies/order-lattices-dilworth-hall` off `origin/main`.
2. Copy all files from the source deliverable into `studies/order-lattices-dilworth-hall/` (preserving dotfiles like `.gitignore`, verifying ZERO `.lake/`, ZERO `__pycache__/`, ZERO `.pyc`, ZERO `.log`).
3. Verify inside `studies/order-lattices-dilworth-hall/`:
   - `sha256sum -c SHA256SUMS` exits 0 (`33/33 OK`), and `git status` shows all 34 files (33 hashed + `SHA256SUMS`) staged cleanly with none silently gitignored!
   - Grep all files in `studies/order-lattices-dilworth-hall/` for forbidden patterns: `/home/`, `/Users/`, em dashes (`—`), internal IDs (`OPUS56`, `V41`, `Track S`, `EXP-Q`, `LPI-`, `SOP-`, `CS-`, `AUDIT-`), model/vendor/CLI/agent names. Must be ZERO (note: `AxiomAudit.lean` self-audit strings scanning for `axiom`/`unsafe`/`extern` are fine).
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting the PR body!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py studies/order-lattices-dilworth-hall/README.md studies/order-lattices-dilworth-hall/RESULTS.md --dupes --strict` -> must be `0/0`.
4. Draft a crisp, direct PR description in Raz's voice to `/tmp/pr_body_order_lattices.md`:
   - ZERO em dashes (`—`), ZERO stock openings, ZERO internal IDs, ZERO host paths, ZERO model/vendor/CLI names.
   - Summarize the five unified formal pillars (`329` public `Init`-only Lean 4.37.1 theorems, `117` axiom-free, `0` forbidden axioms across `1,542` constants, `lake build --wfail` 0 warnings, `leanchecker --fresh` exit 0): Galois connections + Knaster-Tarski complete fixed-point lattice + sharp `n-1` finite Kleene iteration, Dedekind `N_5` modularity and Birkhoff `M_3` distributivity exact iff characterizations for all lattices + Birkhoff representation of finite distributive lattices, Mirsky + Dilworth + Erdos-Szekeres + exact integer LYM inequality + Sperner on all finite sets, Gallai + Konig + Hall with deficiency + integer Birkhoff-von Neumann + odd-cycle `C_{2k+1}` exact bipartiteness obstruction, and verified certificate kernel with `1,170/1,170` Lean==Python exact parity across all `41` fault codes (`170` stored + `1,000` mutants, 3-mode byte-identical stdlib Python, `9/9` Lean negative controls, `7/7` tampered packages).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr_body_order_lattices.md --dupes --strict` -> MUST be `0/0` BEFORE creating the PR!
5. Commit, push branch, and create the Ready PR with `gh pr create --repo [REDACTED_SECRET:private_org_ref] --base main --head studies/order-lattices-dilworth-hall --title "Add exact Lean 4.37.1 order, lattice, Dilworth and Hall study" --body-file /tmp/pr_body_order_lattices.md`.
6. LIVE VERIFICATION:
   - Read back the live PR body (`gh pr view <num> --repo [REDACTED_SECRET:private_org_ref] --json body --jq .body > /tmp/pr_live_order_lattices.md`) and run `verify_apros_gate.py /tmp/pr_live_order_lattices.md --dupes --strict` -> MUST be `0/0`!
   - Wait for CI checks (`gh pr checks <num> --repo [REDACTED_SECRET:private_org_ref] --watch` or bounded check until complete) and confirm 100% green (`verify` PASS, exit 0)!
7. CLEANUP & RECEIPT:
   - Remove `/tmp/ship_order_lattices_def_pr`, `/tmp/pr_body_order_lattices.md`, `/tmp/pr_live_order_lattices.md`.
   - Write concise receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v41_order_lattices_dilworth_hall/NANO_SHIP_OPUS56_V41_RECEIPT.md`
     with PR number, URL, branch, commit SHA, file/SHA256SUMS counts, hygiene zeros, `apros 0/0` staged & live read-back, CI check summary, and temp cleanup confirmation.
