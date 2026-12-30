# Harvest & SOP-19 Interpose: Moissanite-Labs/kernels#103 (Graph Intelligence Brainstorming)

## Objective
Perform a fast, lossless raw $T^0$ harvest and SOP-19 domain-stripped interposition of GitHub issue `Moissanite-Labs/kernels#103` (including ALL comments and any linked issues/PRs/URLs).

## Directories & Deliverable
- Output directory (your CWD): `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence`
- Deliverable digest: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence/KERNELS_103_DIGEST.md`

## Exact Steps
1. **Raw $T^0$ Harvest (lossless):**
   - Run:
     - `gh api repos/Moissanite-Labs/kernels/issues/103 > raw_issue_103.json`
     - `gh api --paginate repos/Moissanite-Labs/kernels/issues/103/comments > raw_comments_103.json`
   - Render the complete verbatim issue title, author, timestamps, body, and EVERY comment (with comment IDs, authors, timestamps) into `RAW_KERNELS_103.md`, and compute its `sha256sum`.
   - If the issue or comments link to other commits, PRs, gists, or public repo files inside `Moissanite-Labs` / `Foundation-0`, list every link explicitly (and fetch short metadata if public and fast).
2. **SOP-19 Turn-0 Domain-Stripped Interposition:**
   - Strip surface vocabulary to bare mathematical/systems operators (graph state, deterministic traversal, message passing, sparse/exact memory, fixed-point/equilibrium, spectral/algebraic invariants, routing, gating, complexity bounds).
   - Run:
     `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "Moissanite-Labs/kernels#103 Graph Intelligence" --text "$(head -c 6000 RAW_KERNELS_103.md)" --json > INTERPOSE_HITS.json`
     (If `--text` is long or has quotes, pass via a small python helper using `subprocess.run` cleanly.)
3. **Check Ledger State (Read-Only):**
   - Read the last 10 lines of `$HOME/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` and `$HOME/Projects/expedition/cartography/PI_INBOX.jsonl` to report the latest `LPI-` ID and latest `PI_INBOX` entry ID (do NOT edit the ledgers yet; just report the next available IDs).
   - Count currently open rows in `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`.
4. **Write Lossless Compact Digest (`KERNELS_103_DIGEST.md`, `<= 80 lines`):**
   - Include:
     - `RAW_KERNELS_103.md` SHA-256, comment count, authors, and any linked PRs/issues/URLs,
     - Complete numbered inventory of EVERY distinct architectural proposal, mechanism, invariant, trade-off, failure mode, or concrete design choice raised in the issue body and every comment (ZERO skimming or collapsing distinct ideas),
     - Top 8 SOP-19 interposition hits from `INTERPOSE_HITS.json`,
     - Next available `LPI-` ID, `PI_INBOX` ID, and open `EXPERIMENTATION_QUEUE.md` WIP count.
