# Brief: `gpt-6.2-sol` — Foundation-0/math0 EIM-1 Bronze Dial Theorem Pack PR + Sprint Ledger Seal + Org Tracker Updates

**Role:** Build-in-public PR & ledger packaging (`SOP-11b`, `SOP-11c`, `SOP-14`, `SOP-15`, `SOP-24`).
**Constraints (STRICT):**
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`):** ZERO GPU, ZERO `lake build` / `leanchecker` (respect `pool_lean` currently held by `zeta24-replay.service`), ZERO `.venv` creation (use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`).
- **DO NOT touch** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/door2_zeta_record/` or `dory2_crystalspec_v2/` or `qwen4_arch_genesis/stage1_genesis/`.
- **Public-PR Hygiene (`SOP-11b` / `SOP-24`):**
  - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first and run `$HOME/.gemini/config/plugins/aletheia-research/scripts/verify_apros_gate.py --dupes` on EVERY public prose file, PR description, and tracker comment (`0` failures, `0` warnings).
  - ZERO secrets, ZERO `/home/<user>` paths, ZERO internal IDs (`LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `KG-*`, `CS-*`, `AUDIT-*`, `#84xx`) in public PR files/bodies/comments!
  - Use a clean temporary `git worktree` off `origin/main` in `/tmp/math0-eim1-dial-pr` (remove worktree cleanly after pushing & opening PR — never disturb `[REDACTED_SECRET:unix_home_path]/Projects/math0` working tree!).

## Task 1 — Open Clean `Foundation-0/math0` PR: EIM-1 Bronze Dial & Visual-Timing Scheduling Theorems
1. Inspect `Foundation-0/math0` `origin/main` structure (check both `projects/` and any existing `eim1` writeup under `site/` or `writeups/` so we place this cleanly without merge conflicts).
2. Read the verified T^0 synthesis artifacts:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/neon_synthesis/ROUND2_UNIFIED_SYNTHESIS.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/neon_synthesis/ROUND2_SYNTHESIS_FINDINGS.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/neon_synthesis/verify_round2_unified.py`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/neon_synthesis/verify_eim1_dial_convergences.py`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/round2_opus56/FINDINGS.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/round2_astra63/FINDINGS.md`
3. Create branch `feat/eim1-bronze-dial-scheduling-theorems` off `origin/main` in `/tmp/math0-eim1-dial-pr` adding a clean, self-contained project directory `projects/eim1-bronze-dial-scheduling/` containing:
   - `README.md` (`apros`-compliant, `verify_apros_gate.py --dupes 0/0`, zero internal IDs/host paths) presenting the 5 proved exact zero-float scheduling & timing theorems (1. Asymmetric Critical Buffer `B_c = 1 + b/a` & Buffer-Parity Pigeonhole `2*ceil(N/B)` vs TU/C5 integrality gap; 2. Exact `P`-port retiming `X_m < mL` (`65 -> 29 -> 23`) vs `1R+1W` reversal (`17 vs 25`) & shared-port unroll penalty `H = N(B/P - 1)`; 3. Exact `(T, B, H, A/pi)` Pareto frontier (`A`, `story.AB`, `story.ABCD`, all `H = 0`, `A/pi = 43/(3B)`), backlog integral `8A/pi = T + 5/4 W_1 + 25/64 W_2`, and Prouhet-Tarry-Escott `{-3,1,2}` / `{-2,-1,3}` exact collisions; 4. Exact Stall-Bubble Duality `#blocked Ask - #blocked Wait = J` with 3 sharpness breaks & Dial-Marionettes max-plus unification `I_i/O_i` (`in-order B >= 2 === free B = 2`); 5. Fast/slow-clock release condition `B*R >= L + 1` & balanced Sturmian `8:5` carry bound `12/13 < 1`), PLUS a dedicated **"Honest Falsifications & Nulls"** section (`A/pi != buffer energy`, Image 08 not half-rate, Image 10 golden-angle loses on fixed `M=32` banks, Braille rotation `p=0.0714` without lines 0 & 55, `32s` lag fails 6-test correction).
   - `verify_theorems.py` — Clean, standalone, self-contained zero-dependency Python verifier (ZERO bare `assert`s, ZERO external file paths to `[REDACTED_SECRET:unix_home_path]`, reproduces all 5 theorem families + exact `3,072`-case `B_c` sweep + `200/200` Dial-Marionettes max-plus check + PTE triples + `65/29/23` & `17/25` port regimes + `BR >= L+1` + Sturmian carry bound + honest falsifiers). Run in ALL 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and verify byte-identical stdout!
   - `SHA256SUMS` covering all committed files in `projects/eim1-bronze-dial-scheduling/`.
4. If `Foundation-0/math0` has an existing `05-eim1` writeup on `origin/main` (check cleanly), do NOT break site builds; only add an addendum if trivial & cleanly tested, otherwise keep the PR cleanly scoped to `projects/eim1-bronze-dial-scheduling/`.
5. Push branch to `origin` (`Foundation-0/math0`) and open the PR via standalone `gh pr create` (`apros --dupes 0/0` on PR body). Clean up `/tmp/math0-eim1-dial-pr` after opening!

## Task 2 — Internal Ledger & Queue Hygiene (`expedition/`)
Update cleanly (using atomic/minimal edits, verifying JSON validity on `PI_INBOX.jsonl`):
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl`: update statuses/pointers for `LPI-368` (`DONE`, 2 PRs live `#1/#2`, revised `#3` pending PI nod), `LPI-369` (`DONE_LOCAL`, 6 CPU R4-verified patches under `MITNC-1.0`, awaiting PI PR sign-off), `LPI-370` (`ACTIVE_STAGE1_READY`, `FC-Net v1` frozen & 3x-R4 CPU-verified, queued post-Dory v2), `LPI-371` (`VERIFIED_R2`, Round 1+2 Opus 5.6 + Astra 6.3 + Neon `27/27` unified synthesis + `math0` PR opened). Also check `LPI-364`/`LPI-365` if genuinely completed.
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md`: add missing `weft#562` row (noted in `KAIZEN_DELTA_31.md`) and log the new `Foundation-0/math0` EIM-1 Bronze Dial PR URL.
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`: append concise, timestamped verification entries for:
   - `Door 1B` (`ml7_door1b_dory` `PARTIAL` verdict + SOP-27 Why-Peel + SHA-256),
   - `LPI-368` (`project-89/coherence-llm` PRs #1 & #2 live, #3 revised held),
   - `LPI-369` (`evaccorp/marsmv4` local audit + 6 patches + Cayley `1.3756` obstruction),
   - `LPI-370` (`FC-Net v1` Round 2 frozen + 3x-R4 CPU PASS),
   - `LPI-371` (EIM-1 Round 1+2 Opus 5.6 + Astra 6.3 + Neon `27/27` unified synthesis + `math0` PR).

## Task 3 — Live Org Breakthrough Trackers (`SOP-15`)
Check existing open breakthrough tracker issues on `Foundation-0/f0` and `Moissanite-Labs` / `siliconcordat` (via `gh issue list`). Post concise, `apros --dupes 0/0` verified progress comments (ZERO internal IDs/host paths/secrets; include clickable PR URLs & honest `PARTIAL`/falsification accounting):
- On `Foundation-0/f0` tracker: Door 2 `leanchecker --fresh RC=0` (in `export`), new `Foundation-0/math0` EIM-1 Bronze Dial & Visual-Timing Scheduling Theorem Pack PR (`B_c = 1+b/a`, `P`-port retiming `65->29->23`, `1R+1W` reversal `17 vs 25`, PTE `A/pi` collisions, Dial-Marionettes max-plus unification, plus honest falsifications).
- On `Moissanite-Labs` / `siliconcordat` tracker (whichever open breakthrough tracker exists — check `gh issue list` first; do NOT create duplicate issues!): `FC-Net v1` post-Transformer frozen & 3x-R4 CPU-verified (`9.09–12.06 F/B` vs `1.00–1.04 F/B`, zero shortcuts, `Householder-Delta` + `CertifiedBlockArchive` `60.9%` pruned + braked double-Householder equilibrium `Lip <= 0.75`), `project-89/coherence-llm` PRs `#1` & `#2` live, `evaccorp/marsmv4` Cayley `1.3756` obstruction, `Door 1B` `PARTIAL` sealed, and `Dory 2.0-4B CrystalSpec v2` scripts fixed & 3x-R4 CPU-verified queued for GPU immediately post-Door 2.

## Receipt
Write a `<=25L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SOL_EIM1_PR_SEAL_RECEIPT.md` with:
- Exact `Foundation-0/math0` PR URL & head SHA & 3x-R4 stdout SHA-256,
- Exact tracker comment URLs on `Foundation-0/f0` and `Moissanite-Labs`/`siliconcordat`,
- Exact ledger files updated + `apros --dupes` `0/0` confirmation.
