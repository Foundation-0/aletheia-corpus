# Brief: `wc-hackathon-auditor` — White Circle HALO Hackathon Finish-Line Audit & Execution Plan (`2026-12-08`)

## Role & Constraints
- Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`
- **STRICT `H4` (`0` Claude):** `wc-opti` / `wc-spec` / HALO involve RL (`GRPO`/`Dr.GRPO`), post-training, fine-tuning, and safety evaluation. NEVER invoke Claude.
- **PRIVATE REPO GUARDRAIL (NON-NEGOTIABLE):** `Foundation-0/wc-opti` and `Foundation-0/wc-spec` are **private competition repos** shared with the hackathon team. NEVER flip repo visibility to public, NEVER touch collaborator lists, NEVER push private repo contents to public repos (`wc-showcase` or `aletheia-corpus`) without verifying what is already sanitized/approved.
- **NO PAID SPEND WITHOUT PI SIGN-OFF:** Do NOT launch paid Modal / Brev / White Circle API runs yet; audit exact remaining compute/API needs and credit balances so the PI can greenlight exact spend.
- **Host RAM (`K-06`):** Keep RAM low (`MemAvailable ~4.5 GiB` right now). Run only lightweight CPU unit tests (`pytest` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, `python3 -I -B`), git/gh queries, and targeted file reads (`<=120L` slices). NEVER load multi-GB model weights or launch parallel `lake build` jobs.
- **PI Data-Retention Policy:** No ZDR theater; protect actual live secrets (`chabi/*`, `.env`, API keys, tokens) strictly.

## Mission
The PI says: **"+ need to finish wc hackathon projects"**.
Deadline: **White Circle HALO Hackathon — `2026-12-10 22:59 UTC`** (~2 days left!).

Perform a complete, ground-truth finish-line audit across ALL White Circle hackathon repositories, branches, PRs, team activity, local uncommitted edits, experiments, credits, and submission deliverables:

1. **Full Repo & Team Delta Inventory (`SOP-9` — all branches & open PRs):**
   - Inspect locally AND on GitHub (`gh`):
     - `Foundation-0/wc-opti` (`[REDACTED_SECRET:unix_home_path]/Projects/wc-opti`, note dirty branch `feat/orthtriad-qsi-gate-p441` with 3 modified files!)
     - `Foundation-0/wc-spec` (`[REDACTED_SECRET:unix_home_path]/Projects/wc-spec`, branch `feat/orthtriad-oracle-lock-38thm`)
     - `Foundation-0/wc-showcase` (`[REDACTED_SECRET:unix_home_path]/Projects/wc-showcase`, open PR `#1`?)
     - Check `gh repo list Foundation-0` / `gh repo list ahrazzle` / `gh repo list Moissanite-Labs` / `gh repo list siliconcordat` for ANY other `wc-*` or `halo*` repos, team branches, or PRs/issues/comments from teammates!
   - Inspect `git diff` of the 3 uncommitted files in `[REDACTED_SECRET:unix_home_path]/Projects/wc-opti` (`src/wc_opti/eval_orthtriad_wc.py`, `tests/test_halo_coentry2_and_eval.py`, `tests/test_halo_wave2_fixes.py`). Determine exactly what they are (e.g., Wave-2 R18 fix?) and run their CPU-only pytest suite (`3x -I -B`, `CUDA_VISIBLE_DEVICES=""`) to check pass/fail status. Do NOT discard or overwrite them.

2. **Submission Requirements, Co-Entries & Experimental Completeness:**
   - Locate and read the authoritative hackathon submission requirements / rules / checklists across `wc-opti`, `wc-spec`, `wc-showcase`, and `$HOME/Projects/expedition/cartography/` (e.g., `COMPUTE_CREDITS.md`, `PI_IDEAS_LEDGER.md`, `EXPERIMENTATION_QUEUE.md`, recent `WC_*` / `HALO_*` scratch reports).
   - Map exact completion status (`DONE` / `CODE-READY NEEDS LIVE RUN` / `DIRTY UNCOMMITTED` / `PR UNMERGED` / `MISSING`) for EVERY deliverable:
     - **Co-Entry #1 (`HALO` / `SYM-2P` / `ft-gemma` Cand B `dr_grpo ckpt-256`):** Are all training, White Circle API evals, HF uploads, docs, and showcase artifacts finalized?
     - **Co-Entry #2 (`OrthTriad` / `Offline-GRPO` / `wc-spec` Lean oracle lock / `wc-opti` QSI gate):** Have the live training / White Circle API evaluation runs actually been executed, or are they staged and waiting to run? What exact Modal/WC API budget (`$500` WC credits exp `2026-12-10`, `~$152` Modal) is needed and how long do they take?
     - **`wc-showcase` (Public Demo / Showcase / Open PR #1):** Is `wc-showcase` up to date with final verified results, live site/build working, zero leaks of private competition code/secrets, `apros`-polished README/docs?
     - **Lean / Formal Proofs (`wc-spec`):** Confirm exact Lean build/verification status (`0` `sorryAx`/custom axioms) from recent receipts (only run `leanchecker` if needed and `MemAvailable >= 6 GiB`).
     - **Security / Submission Hygiene:** Check status of private->public flip checklist, secret scan across `wc-opti`/`wc-spec`/`wc-showcase`, and any `aletheia-corpus` credential rotation reminder before `2026-12-10`.

3. **Concrete Finish-Line Action Plan (Next 48 Hours):**
   - Produce `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/WC_HACKATHON_FINISH_PLAN_DEC08.md` with:
     - **Top `<=35L` Executive Finish-Line Matrix** (Project/Deliverable | Current State | Blocker | Est. Time/Cost | Owner: Swarm vs PI).
     - **Exact Immediate Swarm Strike Queue** (ordered P0 -> P1 -> P2): exact commands, branches, PRs, test suites, showcase updates, and `apros` prose fixes we can execute immediately.
     - **Exact PI Decision / Sign-Off Checklist** (any paid Modal/WC API run launch, team PR merges, submission portal text/video/public-flip timing).
     - **Exact Diff & Test Receipt** for the 3 uncommitted files in `wc-opti`.

4. **Final Turn Protocol (`SOP-17`):**
   - Compute SHA-256 of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/WC_HACKATHON_FINISH_PLAN_DEC08.md`.
   - Call `post_message` (`<=8L`, `<=1,500 B`, `[done]` with file path, SHA-256, top 3 P0 blockers, and exact immediate next strikes) AND `swarm_wait(since=...)` in the same turn. Never emit `tool_calls=[]`.
