# Halo Competition Official Setup Receipt

- **Status:** `NEEDS_USER_APP_CLICK`
- **Date (UTC):** 2026-12-03
- **GitHub Account:** `ahrazzle` (numeric user ID: `38987266`; verified CLI OAuth scopes: `gist, read:org, repo, workflow`; zero tokens logged)
- **Execution Mode:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, zero GPU calls)
- **Official Upstream Source:** `https://github.com/whitecircle/halo` (`competition` branch)
- **`base_commit`:** `2e91de0e3aab1387d608845ecc3ec119c7924775` (*Measure four rows with long launches at 2 repeats per side*; includes `scripts/benchmarks/reference/compare.py` and `competition/relaxed_repeats.py`)
- **Official `competition/setup.sh` SHA-256:** `68a7fe9e6e976018b035a8c0ddc468fed5410fa62cc1a8de6b726d0839a3924d`

---

## 1. GitHub Repositories Created (Strictly via Official `competition/setup.sh`)

Neither repository existed prior to execution; both were created exclusively by running official `competition/setup.sh --yes --dir "$HOME/Projects/halo-private"` (no manual repo/fork creation).

| Role | Repository | URL | `isPrivate` | `visibility` | `isFork` | Parent | Numeric ID | GraphQL ID | Pushed `competition` SHA |
|---|---|---|---|---|---|---|---|---|---|
| Private work copy | `ahrazzle/halo-private` | `https://github.com/ahrazzle/halo-private` | `true` | `PRIVATE` | `false` | — | `1481755280` | `R_kgDOWFHKkA` | `2e91de0e3aab1387d608845ecc3ec119c7924775` |
| Public submission fork | `ahrazzle/halo` | `https://github.com/ahrazzle/halo` | `false` | `PUBLIC` | `true` | `whitecircle/halo` | `1481755208` | `R_kgDOWFHKSA` | `2e91de0e3aab1387d608845ecc3ec119c7924775` |

- `main` branch also pushed to `ahrazzle/halo-private` (`1b236cec`) and forked into `ahrazzle/halo`.

---

## 2. Local Checkout State (`$HOME/Projects/halo-private`)

- **Local Path:** `$HOME/Projects/halo-private`
- **Clone Type:** Full non-shallow clone (`git rev-parse --is-shallow-repository` -> `false`)
- **Current Branch:** `work` at `2e91de0e3aab1387d608845ecc3ec119c7924775` (starts directly from `whitecircle/halo@competition`; not yet pushed to `origin`)
- **Remotes:**
  - `origin` -> `https://github.com/ahrazzle/halo-private.git`
  - `public` -> `https://github.com/ahrazzle/halo.git`
  - `halo` -> `https://github.com/whitecircle/halo.git`
- **Ancestry & Setup Checks (`AGENTS.md:17-25`):**
  - `origin` is private (`PRIVATE`): **PASS**
  - `halo` points to `whitecircle/halo`: **PASS**
  - `public` is public direct fork of `whitecircle/halo`: **PASS**
  - `competition/submission.yaml` has 40-hex `base_commit`: **PASS** (`2e91de0e3aab1387d608845ecc3ec119c7924775`)
  - `git merge-base --is-ancestor "$b" halo/competition`: **PASS**
  - `git merge-base --is-ancestor "$b" HEAD`: **PASS**
  - `git cat-file -e "$b:scripts/benchmarks/reference/compare.py"`: **PASS**
- **Working Tree State:** Only `competition/submission.yaml` is modified (`base_commit: ""` -> `base_commit: "2e91de0e3aab1387d608845ecc3ec119c7924775"`, SHA-256 `2876dccd31696cfe46ce3b39d50f678a0cf7a8ec07af78081debc75120229526`), intentionally left uncommitted by `setup.sh` so it is committed together with the participant acknowledgment in `competition/SUBMISSION.md` (SHA-256 `89c5c8607bd625a57413a0e461b61adc9074ff0e31d936f7929685ebc62ed901`) per `AGENTS.md:42`.
- **Untouched Sibling Directories:** `$HOME/Projects/wc-opti` and `$HOME/Projects/wc-spec` were not modified or deleted.

---

## 3. Mandatory User Action: Install `halo-competition` GitHub App

- **App Installation Status:** **Pending 1-click browser confirmation by `@ahrazzle`.**
  - Programmatic verification via `gh api user/installations` is unavailable to OAuth tokens (HTTP 403 — GitHub restricts that endpoint to GitHub App user-to-server tokens), and both repositories were just created.
  - Inspecting `competition/setup.sh` lines 362–384 confirmed that `setup.sh` does **not** poll or verify the installation via API; it prints the browser install URL and waits for Enter. Per `AGENTS.md:23,38`, the participant confirms installation and records acknowledgment in `competition/SUBMISSION.md`.
- **Exact GitHub App Install URL:**
  ```
  https://github.com/apps/halo-competition/installations/new/permissions?suggested_target_id=38987266&repository_ids[]=1481755208&repository_ids[]=1481755280
  ```
- **Exact Click Steps:**
  1. Open the URL above in a browser signed in as `@ahrazzle`.
  2. Keep **"Only select repositories"** selected (never choose "All repositories" — the app copies at most 5 private and 5 public repos per installation and can omit yours).
  3. Confirm ONLY **`ahrazzle/halo-private`** (`1481755280`) and **`ahrazzle/halo`** (`1481755208`) are ticked. (If the app is already installed on `@ahrazzle`, add both repositories under "Only select repositories" on its Configure page and save.)
  4. Click **Install** (or **Save**).
- **Idempotency of Re-running `setup.sh`:**
  - Confirmed safe and idempotent (`setup.sh` skips existing `ahrazzle/halo`, `ahrazzle/halo-private`, local `$HOME/Projects/halo-private`, pushed `main`/`competition` branches, and populated `base_commit`). Re-running is unnecessary once the browser click is complete (it does not validate the app via API).
- **How the App Records Work:**
  - Copies every pushed branch of `ahrazzle/halo-private` roughly every 30 minutes and timestamps first observation. Sends no reply, comment, status, or receipt. Pull requests are not submissions.
- **Required First Commit After App Click (`AGENTS.md:32-42`):**
  - After `@ahrazzle` confirms the 5 competition rules + App installation, fill `- Rules read and accepted by: @ahrazzle, YYYY-MM-DD` in `competition/SUBMISSION.md`, commit it together with `competition/submission.yaml` (`base_commit`), and push to `origin` (`ahrazzle/halo-private`).

---

## 4. Official Branch Naming, Limits & Submission Schema (`AGENTS.md` + `README.md`)

For clean porting of optimization and post-training tracks with zero wasted branches:

### Branching & Repo Rules
- **Ancestry:** Every branch MUST descend from `competition` (`2e91de0e3aab1387d608845ecc3ec119c7924775`). Never branch from `main`. Never rebase/rewrite pushed branches; fix ancestry by creating a new branch from `competition` and cherry-picking.
- **Multi-Track Structure (`README.md:225`):** **One branch per track**, each with its own `competition/submission.yaml` and `competition/SUBMISSION.md` (naming the public-fork branch that holds the final code). Any clean branch name starting from `competition` is accepted (e.g., `work`, or descriptive track branches like `opt-<model>` / `ft-<model>`).
- **Branch Cap:** At most **50 branches** in `ahrazzle/halo-private` (past 50, only the 50 newest commits' branches are copied).
- **Size & Hygiene Caps:** No single file > 10 MB; total changed files across submission history < 100 MB; no new symlinks, no git submodules, no vendored `.git`, zero secrets (scan trajectories with `trufflehog`); stage `*.log` artifacts explicitly with `git add -f`.
- **Publishing Scope (`AGENTS.md:65`):** Development pushes target `origin` (`ahrazzle/halo-private`). Final pushes to `public` (`ahrazzle/halo`), HuggingFace uploads, and public writeups are initiated by the participant (`AGENTS.md:65`). Cutoff: **Dec 10, 11:59 PM CET (10:59 PM UTC)**.

### `competition/submission.yaml` Strict Schema (`schema: 1`)
- **Zero schema drift:** Keep exact template keys (never add/rename/delete keys outside `extra`; keep `schema: 1`; numbers unquoted; lists as lists; every `extra` value a **quoted string**).
- **Exact Track IDs (`track`):**
  - Optimization: `opt-gpt-oss`, `opt-gemma`, `opt-mistral`, `opt-inkling`, `opt-meta`, `opt-nemotron`, `opt-hf`
  - Post-training: `ft-gpt-oss`, `ft-gemma`, `ft-mistral`, `ft-inkling`, `ft-meta`, `ft-nemotron`, `ft-hf`
- **Required `extra` keys:** `model: "<Hub ID>"` (always); `reference_row: "<row ID>"` (when using reference benchmarks).
- **Valid `optimization.category`:** `data-processing | tokenization | sft-step-time | async-rl | weight-sync | other`
- **Valid `run.hardware`:** `H100 | H200 | B200 | B300 | RTX 6000 PRO`
- **Valid `partner_tracks`:** `modal`, `baseten`, `nebius`, `openrouter`, `firecrawl`, `lovable`, `white-circle` (each must also appear in writeup "Platforms used" and section 6 `partner`).
- **Required Sections:** Sections 1–3 & 7 for all tracks; Section 4 (`optimization`) for `opt-*`; Section 5 (`finetune`) for `ft-*`; Section 6 (`partner`) if `partner_tracks` is non-empty.
- **Reference Benchmarks (`scripts/benchmarks/reference/`):** Never edit kit files, `rows.yaml`, row configs, or row data. Use `compare.py run` / `compare.py report` (3 repeats minimum, or 2 repeats via `competition/relaxed_repeats.py` ONLY on the 4 permitted long-launch Muse rows).
- **Final Submission Flag:** Set `final_review: true` ONLY on the final judged commit pushed to `public` (`ahrazzle/halo`) with public `writeup` URL (HuggingFace Space or Lovable, no sign-in) and (for `ft-*`) public HF model/dataset + `finetune.post` X URL.
- **Companion `competition/SUBMISSION.md`:** <= 1 page, updated in the same commit as `competition/submission.yaml`, stating no number absent from the manifest, naming `Team lead: @ahrazzle`, the public-fork branch, and populated `Acknowledgment`.
