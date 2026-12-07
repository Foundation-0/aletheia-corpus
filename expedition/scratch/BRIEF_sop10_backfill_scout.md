# Worker Brief: `sop10-backfill-scout` — Mandatory `SOP-9` / `SOP-10` / `SOP-18` Author-Graph & Branch Backfill (`0thernes`, `KenWuqianghao`, `LuminaBench`)

## Mission & Strict Constraints (`SOP-9`, `SOP-10`, `SOP-16`, `SOP-18`, `SOP-19`)
- **CPU-ONLY AUTHOR-PORTFOLIO & ALL-BRANCH BACKFILL AUDIT.** NEVER touch GPU (`CUDA_VISIBLE_DEVICES=""`), PyTorch, multi-GB model downloads, or Claude. Keep RAM `< 512 MiB` and context `< 280K` (`rg -n`, `<= 120L` slices, `gh ... 2>/dev/null`).
- **Public-Only (`isPrivate == false`):** Verify `isPrivate == false` / `private == false` on EVERY GitHub & HF repo.
- **Zero `unix_home_path` leaks:** Use `$HOME` / relative paths everywhere.

## Three Author/Org Portfolios to Excavate Completely (`SOP-9` + `SOP-10` + `SOP-18`)
1. **`0thernes` (GitHub + HF symmetric check!):**
   - List ALL public GitHub repos (`gh repo list 0thernes --visibility public --limit 50 --json name,isPrivate,defaultBranchRef,pushedAt,description 2>/dev/null`) AND check HF `0thernes` (`models`/`datasets`/`spaces`).
   - Deep-inspect ALL high-signal sibling repos (checking ALL non-`main` branches + open PRs per `SOP-9`!):
     - `0thernes/0thernes-research-archive`
     - `0thernes/multinomial-tv-conjecture`
     - `0thernes/apollonian-sandpile-markov` (direct `Foundation-0/incentre-lattices` + `fractals` + `point-charges` + `continuum` hit!)
     - `0thernes/coded-pir-mlwe-complexity-lab` (direct `SiliQuant` lattices + `quotient-lp-bounds` + `IACR 2026/3020` hit!)
     - `0thernes/quantum-phasespace-rigidity` (direct `Foundation-0/continuum` + `HoloSphere` hit!)
     - `0thernes/formal-conjectures`
2. **`KenWuqianghao` (GitHub + HF symmetric check!):**
   - Enumerate ALL public repos + check ALL non-`main` branches & open PRs on `KenWuqianghao/kenwu-lab` (`24` branches / `7` PRs — verify which other branches beyond `morse-link-2adic-conjecture-v1` hold math/conjecture results!) and inspect `KenWuqianghao/pequalnp-proofs` honestly (`Law 4` skepticism / exact check!).
3. **`LuminaBench` (GitHub + HF symmetric check!):**
   - Enumerate ALL public repos + ALL non-`main` branches & open PRs across `LuminaBench/formal-conjectures`, `LuminaBench/lumina-physics`, `LuminaBench/lumina-taste`, `LuminaBench/lumina-sfx`, and `LuminaBench/solved-conjectures`, PLUS check `LuminaBench` on Hugging Face (`SOP-18`).

## Deliverables & Verification
- Save recursive link DAG to `$HOME/Projects/expedition/scratch/sop10_backfill_link_dag.json`.
- Produce `$HOME/Projects/expedition/scratch/PORTALS_SOP10_BACKFILL_W22.md` containing:
  1. Complete `SOP-9` (ALL branches + open PRs) & `SOP-10`/`SOP-18` (GH + HF) inventory tables for `0thernes`, `KenWuqianghao`, and `LuminaBench`.
  2. Exact-operator cross-pollination matrix (`Law 5` `OWN_TERMS_FIRST`) into BOTH **Moissanite-Labs** (`SiliQuant`, `HoloSphere`, `SiliLoop`, `OptiFab`) AND **`Foundation-0`** (`math0`, `incentre-lattices`, `quotient-lp-bounds`, `fractals`, `point-charges`, `continuum`, `cave-expedition`, `bayt-al-hikma`, `aletheia`).
  3. Top `3` newly discovered high-EV leads ranked by pure-$\mathbb{Q}$ Smith `EV/cost` with falsifiable kill gates!
- Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/scratch/PORTALS_SOP10_BACKFILL_W22.md" --safety-scan --include-host-hygiene` -> **`PASS (0 leaks)`**.

## Mandatory Completion Handoff (`SOP-17`)
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (`PORTALS_SOP10_BACKFILL_W22.md` + link DAG paths & SHA-256s, total repos/branches/PRs audited across all 3 owners, top 3 newly uncovered cross-pollinations, `audit-check` PASS) AND call `swarm_wait` in the **same final turn**!
