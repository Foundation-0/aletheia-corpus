# Assignment: Portal Excavation, Interposition & Repo Audit — PRX / Parity / ArXiv Batch (Dec 05)

## Portals to Excavate (4 Public URLs)
1. `https://arxiv.org/pdf/0808.2669`
2. `https://arxiv.org/html/2609.25659v1`
3. `https://journals.aps.org/prx/pdf/10.1103/vlh4-qgrz`
4. `https://github.com/79jke/radius-three-parity`

## Required Execution Steps (Aletheia Method Laws 1-5 + SOP-9/10/12/16/18/19/22b/23)
1. **Live Fetch, Author-Graph & Nested-Link DAG (`SOP-9`, `SOP-10`, `SOP-18`):**
   - Fetch/extract all 4 public portals cleanly (**HARD RULE:** NEVER bypass any CAPTCHA, Cloudflare, or anti-bot gate — if `journals.aps.org` gates direct PDF fetch, check if there is a public arXiv preprint/CrossRef/DOI metadata/abstract for `10.1103/vlh4-qgrz` via clean `search_web` or arXiv API, and report any gate honestly!).
   - On `https://github.com/79jke/radius-three-parity`:
     - Inspect `gh api repos/79jke/radius-three-parity` (`isPrivate`, `license.spdx_id`, `default_branch`, `pushed_at`, `open_issues_count`), enumerate ALL non-`main` branches, open PRs, open issues (`SOP-9`), and scan author `79jke`'s public repos (`isPrivate==false`, `SOP-10`)!
     - **HARD LEGAL GUARDRAIL:** Verify explicit OSI license before cloning/copying anything; if `license: null`, inspect read-only via GitHub API/web only with `0` bytes copied into `expedition/`!
     - Check whether `79jke/radius-three-parity` has exact mathematical/computational bugs, missing formal proofs (Lean `4.36.0`?), or `SOP-23` upstream contribution opportunities (DO NOT open any PR/issue yet!).
   - Triage high-signal outbound links (depth 1 -> depth 2, cycle-safe, public-only) and save DAG to `$HOME/Projects/expedition/scratch/PORTAL_DEC05_PRX_PARITY_DAG.md`.
2. **Turn-0 Domain-Stripped Interposition (`SOP-19`):**
   - Strip domain labels to raw mathematical/physical/combinatorial primitives (`Stage A -> Stage B`: local radius-3 parity/cellular-automata/coding/error-correction/Syndrome/QEC/lattice/topological/photonic/spectral/information invariants) and run:
     `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "<title>" --text "<primitives>" --json`
     across all 7 expedition pillars (including `SiliQuant`/`Weft`, `HoloSphere`/`SiliKernels`/`SECDED`/`IRIS`, `math0`/`incentre-lattices`/`quotient-lp`, `S102`, `OptiFab`, `Aletheia`, and `Bayt al-Ḥikma` `SOP-16` — honest `NO_FORCED_BRIDGE` if none!).
3. **Deep Steelman, Exact-Operator Verification & Obstruction Audit (Laws 2, 3, 4, 5):**
   - Extract exact theorems, constructions, bounds, and obstructions from each of the 4 portals (tag `N0`/`N1`/`N2` honestly!).
   - Check exact-operator bridges (ZERO vocabulary smuggling!) especially to:
     - `SiliQuant` / `sili-vertical` (`SECDED`/parity/lattice codes/`D4*`/`E8`/IRIS error detection)
     - `OptiFab` (photonic/quantum/physical PRX `vlh4-qgrz` & `0808.2669`!)
     - `aletheia-frontier-specs` (`Pure-Init Lean 4.36.0`, `OrthTriad`, `127b DetReduce`)
     - `math0` / `incentre-lattices` / `S102` / `P445`/`P446` (MDL/BMS/Kolmogorov)
   - Write an independent pure-Python exact-`Q`/integer verification script (`$HOME/Projects/expedition/scratch/verify_portal_prx_parity.py`, `3x -I` bit-exact, `0` bare asserts, `R5` negative controls) verifying the core mathematical/parity/coding claim(s) from `79jke/radius-three-parity` and the papers!
4. **Zero-Contention Card & Ledger Output (DO NOT edit shared `cartography/*` concurrently!):**
   - `portal-kolmogorov-kt` is currently editing `cartography/operator_cards.json`, `frontier_portals.md`, and `EXPERIMENTATION_QUEUE.md`. To prevent merge races, save your new typed `OPERATOR_CARD_V1` candidate cards cleanly to `$HOME/Projects/expedition/scratch/CARDS_PORTAL_PRX_PARITY.json` (and test them against a read-only copy of `operator_cards.json` via `tools/braid_matcher.py` to report newly unlocked `LOCK x KEY` pairs/triples and Dead-End Resurrections!).
   - Save full structured report + proposed `frontier_portals.md` / `EXPERIMENTATION_QUEUE.md` appendix blocks + `SOP-23` findings to `$HOME/Projects/expedition/scratch/PORTAL_DEC05_PRX_PARITY_REPORT.md` (with `sha256sum`, `audit-check --safety-scan PASS`).
5. **Clean Handoff:**
   - Keep `PYTHONDONTWRITEBYTECODE=1`, `0` secrets, `0` host paths, `0` unlicensed code copied, `<350K` context (`<=120L` slices).
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, report path + SHA-256 + `4/4` portal verdicts + `79jke` license/author-graph/`SOP-23` summary + top new braids) AND call `swarm_wait` in the same turn.
