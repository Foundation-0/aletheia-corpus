# Brief: Post-Compaction Portal Excavation — Math / Physics / Proofs Shard (`portal-scout-math`)

## Mission
Excavate 4 newly submitted portals under The Aletheia Method (Laws 1-5; SOPs 9, 10, 12, 16, 18, 19, 20, 22, 23). Do NOT modify any shared ledger (`frontier_portals.md`, `AUDIT_LOG.md`, `EXPERIMENTATION_QUEUE.md`, `UPSTREAM_PR_QUEUE.md`) or any other active worker's workspace (`astra-lean-sprint`, `astra-ws-sprint`, `wc-opti`, `meta_wave2_synth`). Write ONLY to your dedicated dossier & DAG files in `$HOME/Projects/expedition/scratch/`.

## Portals (Shard 1 — Math / Physics / Formal Proofs)
1. `https://github.com/lukehutch/gr-qc`
2. `https://github.com/LuminaBench/solved-conjectures`
3. `https://github.com/kolinhuang0427/open-math-results/tree/main/targets/find-1304.0513-sum-or-gap`
4. `https://arxiv.org/html/2611.22820v2`

## Required Protocol (Zero Skips, Lightweight `<300 MiB` RAM, `$0` API/GPU Spend)
1. **Fetch & Excavate (SOP-9, SOP-10, SOP-18):**
   - For each GitHub repo: use `gh api` (public-only, verify `private == false`) to inspect README, directory tree, commit HEAD, ALL non-default branches & open PRs (`SOP-9`), and the author/org's other public repos (`SOP-10`, top high-signal siblings).
   - For `find-1304.0513-sum-or-gap`: inspect the target files, proofs/scripts/status, AND sibling targets / open PRs / recent commits in `kolinhuang0427/open-math-results`. (Note: `astra-lean-sprint` may already be inspecting `open-math-results` in its own directory; stay strictly read-only on anything outside your scratch files.)
   - For `arxiv.org/html/2611.22820v2`: fetch cleanly (curl + tiny Python HTML-to-text script in `$HOME/Projects/expedition/scratch/` — never dump raw HTML to stdout!), extract title, authors, abstract, core theorems/equations/algorithms, and outbound links (GitHub/HF/datasets/code) to depth 1->2 (`SOP-18`, cycle-safe, public-only, zero CAPTCHA bypass).
   - Follow depth 1->2 outbound links from all 4 portals (e.g. linked Lean repos, papers, datasets, benchmarks) and save the link DAG to `$HOME/Projects/expedition/scratch/PORTAL_DAG_DEC05_MATH.json`.
2. **Law 2 Steelman + Law 5 Stage A->B Domain-Stripping & Own-Terms-First:**
   - Never dismiss unconventional claims (e.g. `gr-qc` or conjecture claims) as "symbolic theater." Split prototype/framing friction from exact mathematical/physical structure.
   - Strip domain labels (`Stage A`) to raw primitives (metric/curvature/action/holonomy, extremal combinatorics/number theory, Lean proof obligations, minimax/covering/sparsity/transport, etc.) and extract coord-/unit-/radix-free invariants & exact operators (`Stage B`).
   - Tag every finding honestly (`N0`/`N1`/`N2`, oracle type, scope, and minimal obstruction/falsification test if fragile).
3. **Turn-0 Domain-Stripped Interposition (SOP-19 + SOP-16):**
   - For each of the 4 portals, run:
     `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "<TITLE>" --text "<DOMAIN_STRIPPED_PRIMITIVES>" --json`
     (redirect JSON to a scratch file if >40L and summarize top hits).
   - Explicitly check all 7 pillars (`SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`/`HoloEmit`/`SiliSense`, `math0`/`quotient-lp`/`incentre`/`point-charges`, `S102`, `OptiFab`, `Aletheia`, and `Bayt al-Ḥikma` `SOP-16`) and record exact-operator transfer OR sharp obstruction for each hit (zero vocabulary smuggling).
4. **SOP-23 Upstream Contribution & Formal-Verification Triage (Read-Only):**
   - Check each GitHub repo (especially `solved-conjectures`, `open-math-results/targets/find-1304.0513-sum-or-gap`, `gr-qc`, and any repo linked from `2611.22820v2`) for:
     - Lean `sorry`/custom axiom/`native_decide`/vacuous statement/unverified claim checks
     - Concrete bugs, numerical/symbolic defects, missing proofs, or `N1`/`N2` Lean `4.36.0` lift candidates
   - Record concrete `SOP-23` candidates (DO NOT push/open any PR or issue!).
5. **SOP-12 / SOP-22 Actionable Strike Proposals (Ranked by EV/Cost):**
   - Propose the top 3-5 falsifiable exact-operator experiments, Lean `4.36.0` clean-room proofs (ideal for our Devin `fusion` / `swe-2-1` sprint before the ~02:03 CST weekly reset!), or cross-pillar braids (`SOP-22b`) with explicit kill gates & matched nulls.

## Deliverables
1. `$HOME/Projects/expedition/scratch/PORTAL_DOSSIER_DEC05_MATH.md` (concise, structured, clickable `file://` & https links, 0 raw HTML dumps, 0 secret/home-path leaks in reusable summaries).
2. `$HOME/Projects/expedition/scratch/PORTAL_DAG_DEC05_MATH.json` (depth 1->2 outbound link DAG + branches/PRs/author-graph metadata).

## Hygiene & Exit (SOP-17, SOP-20)
- Keep context `<200K`: use `rg -n`, `<=120L` slices, small scratch parsers, `PYTHONDONTWRITEBYTECODE=1`, no multi-line `python3 -c`, no PyTorch/GPU.
- Final turn: call `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, dossier path + `sha256`, top 3 high-EV findings/strikes & any urgent link to active `astra-lean-sprint`) AND `swarm_wait(since=<head>, mentions_only=True)` in the same turn.
