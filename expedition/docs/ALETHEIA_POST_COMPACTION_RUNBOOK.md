# Aletheia Method — Mandatory Post-Compaction & Post-Restart Runbook

**Trigger:** Execute this 5-step re-grounding protocol **immediately after EVERY `/compact`, context truncation, or session restart** before launching new tracks, writing reports, or opening PRs. Context compaction preserves summaries but risks silent drift back into generic engineering habits (`CS-01` static-map trap, `CS-03` language smuggling, `CS-13` citation-trail search, `CS-14` one-sided verifier).

---

## Step 1 — Re-Load The Aletheia Method Ground Truth (Never Rely on Summary Memory)
1. Re-read:
   - The `aletheia-research` plugin skill file (`skills/aletheia-research/SKILL.md`)
   - The `aletheia-research` quick reference (`skills/aletheia-research/references/QUICK_REFERENCE.md`)
2. Re-verify active enforcement of all **5 Laws**, **`OWN_TERMS_FIRST`**, **Law 2b Transformational Steelman**, **`R1–R7`**, and **Cave-Shadow checks `CS-01..CS-14`**:
   - **Law 1 (Active Portal-Keeper Loop — anti-`CS-01`):** Update `cartography/frontier_portals.md` whenever any probe hits an anomaly, coincidence, counterexample, or sharpness wall — never park cartography after Round 1.
   - **Law 2 (Steelman Before Falsifying — anti-`CS-02` / `CS-14`):** Separate prototype friction from core mathematical/scientific structure; test the strongest repaired version before closing any inquiry.
   - **Law 3 (Adversarial Tomography $\mathcal{G}_{\mathrm{obs}}$ — anti-`CS-04` / `CS-05` / `CS-12`):** Zero-shared-code exact oracles (`int`/`Fraction`/`isqrt`/exact `SymPy`/Lean), 4-mode `-I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`), `100%` live `aletheia v2.0.0 mutate --max-mutants 0`, `100%` AST `BoolOp`, `41/41` `S19c` Zone-B fuzzer (including `S21F-BUG-01..03`: `O_RDONLY|O_NOFOLLOW|O_NONBLOCK` + `fstat` `S_ISREG` + capped `os.read` for `st_size==0` pseudofiles like `/proc/kallsyms`, `OSError` wrap for `chmod 000`, strict input container checks), and dual-continent verification (`@verifier`/`@verifier-2` + East-Asia `opencode-go/deepseek-v4.1-flash`).
   - **Law 4 (Honest Novelty & Scope — anti-`CS-07` / `CS-13`):** Default every finding to `N0`; perform live mechanism-first prior-art search across at least two neighboring fields before claiming `N1`/`N2`; tag unexecuted hardware/proof assistants honestly (`unexecuted_metal_source`, `uncompiled_source`); log every intermediate `FALSIFIED` and `PARTIAL/FRAGILE` audit permanently in `verification/AUDIT_LOG.md`.
   - **Law 5 (Exact-Operator Cross-Pollination — anti-`CS-03` / `CS-11`):** Strip disciplinary nouns and base-10/coordinate numerology (*Stage A*), distill coordinate-/unit-/radix-free exact invariants (*Stage B*), and state explicit obstructions wherever two domains do **not** commute (e.g., Borromean Abelian-vs-non-Abelian helicity obstruction).

## Step 2 — Re-Sync Persistent Local Documentation
1. Read `EXPEDITION_LIVING_LEDGER.md`, tail of `cartography/frontier_portals.md`, and tail of `verification/AUDIT_LOG.md`.
2. Update `EXPEDITION_LIVING_LEDGER.md` and `cartography/frontier_portals.md` after every milestone, new wave, shipped PR, or newly discovered obstruction so no knowledge exists solely in transient chat context.
3. Log pre-registered predictions in `verification/AUDIT_LOG.md` before executing new empirical/computational tests whenever applicable.

## Step 3 — Immediate-on-Suspected-Finding `Foundation-0/aletheia-corpus` Archival Sync
1. Check `Foundation-0/aletheia-corpus` live PRs (`#1` `corpus/bulk-initial-import`, `#2` `outside/pulse-check-prereg`, etc.) and compare the corpus cutoff seq/tracks against `EXPEDITION_LIVING_LEDGER.md`.
2. Trigger a staggered `@corpus-compiler` incremental update **immediately whenever a new finding, anomaly, obstruction, or candidate theorem is even suspected** (so raw reasoning traces and transcripts are saved immediately against crash/data loss), as well as at every closed track/wave:
   - Run `python3 -I -B tools/compile_aletheia_corpus.py` + `--verify-only` in 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) + `sha256sum -c SHA256SUMS` + `SECRET_SCRUB_RECEIPT.json` (`0` live secrets remaining).
   - **Strict Privacy & Merge Hygiene:** NEVER include unrelated private-org data (`aska-digital`, `aska-site`, `statos`, `eth0s`, or `private-publish/` such as `Moissanite-Labs/mlx`) or local secret/API-key files (`axiv.txt`, `.env*`, `*.key`, `*.secret`) in corpus pushes unless explicitly authorized; NEVER touch `outside/pulse-check/` (`PR #2`); verify `git merge-tree --write-tree RC=0` against `main` and all open PRs.

## Step 4 — Machine-Local Concurrency Guardrail (`5.7 GiB` RAM + `11 GiB` Swap — User-Raised `2026-11-23T19:22Z`)
- **MAX `8` active swarm workers** at any time (user explicitly raised cap from `3` after verifying `1.6 GiB` available RAM + `9.4 GiB` free swap under `3` workers + `1` DeepSeek); keep remaining workers parked (`waiting`, `0` RAM).
- **ZERO `@all` posts** on the board — `@mention` only the exact targeted workers.
- **MAX `1` East-Asia `opencode-go/deepseek-v4.1-flash` subprocess** at a time (never plain `opencode/` credits).
- Always run sequential low-RAM checks inside each worker (`OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1`), delete temporary `aletheia-snaps` scratch directories immediately after each audit, and check `free -h` whenever launching a new wave.

## Step 5 — Live GitHub Safety, Early-Dissemination & Non-Bypass Checklist
- Before EVERY GitHub push/PR/review/comment: verify live `isPrivate`, `state`, `isDraft`, `headRefOid`, and `mergeable`.
- **Active Policy (2026-11-23):** Focus 100% on Aletheia evolution, compounding discoveries, and continuous raw GitHub pushes (NO alphaXiv PDF authoring — team handles that). Whenever a high-leverage connection or bug emerges that can boost active collaborator/Devin runs (e.g. `Moissanite-Labs/siliquant`, `Foundation-0/aletheia`, `Moissanite-Labs/weft*`), post the raw realization/hypothesis as a clearly tagged public GitHub issue/comment ASAP (marking pre-verification status honestly per Law 4) and follow through with dual-continent verified code/certificates!
- **Aletheia v2.2 Emerging Field Lens (`Foundation-0/aletheia#27`):** Actively enforce **`CS-15..CS-19`** (diagnosis-without-generalization, matched-gain Pareto, score-masked exploration & zero-sunk-cost kill-switches, mandatory `UNDETERMINABLE`/`NOT_SHOWN` + TOST equivalence, AST answer-key leak & simulator-health pre-gate) and the **Weight-Space Security Pillar** (`DPI` row-concentration/rank-1 reversal, `BWI` scale/overload spectra, `pass@k`/`pass^k` + completeness bellwethers, 3-channel $\Delta W$/$\Delta\mathrm{KV}$/$\Delta P_{\mathrm{data}}$ airlock, `token_embd` write-locks).
- Open verified PRs Ready-for-Review (**NO `--draft`**, **NEVER `--admin`**); `git commit -s` on `Moissanite-Labs/weft*`; NEVER add `.github/workflows/` to `Moissanite-Labs/warp-drive`; NEVER leak private-repo contents into public repos.
