You are executing **Pass 2 (bounded, fast completion) of `LPI-298`**: sweeping for genuinely **NEW recent math solves / conjecture resolutions** (Dec 12–22, 2026) that have **NOT YET been ingested** into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`.

STRICT BUDGET DISCIPLINE (avoid timeout!):
- NEVER fetch recursive GitHub git trees (`?recursive=1`) or huge files! Always bound queries to `per_page=20..30`, `head`, or `jq` slices!
- Target finishing ALL searches, dedup, interposition, and writing all 3 output files within **15 turns / 3 minutes**!

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi298_recent_math_solves/`
Pass 1 already harvested notes & URLs in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi298_recent_math_solves/PASS1_HARVEST_SUMMARY.txt` (read it first!).

### Fast Bounded Sweep Checklist (do in 4–6 compact shell calls):
1. **Read `PASS1_HARVEST_SUMMARY.txt`** and build a quick Python dedup helper that loads all URLs, arXiv IDs, repo names, and Erdős problem numbers already present in the last 1,500 lines of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch/LATEST_DELTA_SUMMARY.md`.
2. **Query 5 focused live sources (one bounded Python script or curl/gh batch!):**
   - **GitHub repo search** (`gh api`):
     - `search/repositories?q=erdos+lean+pushed:>2026-12-15&sort=updated&per_page=25`
     - `search/repositories?q=conjecture+solved+lean4+pushed:>2026-12-15&sort=updated&per_page=25`
     - `search/repositories?q=formalized+proof+conjecture+pushed:>2026-12-15&sort=updated&per_page=25`
   - **Key active proof trackers / authors (`gh api`, last 10 commits/PRs only):**
     - `repos/teorth/erdosproblems/commits?per_page=15` and `repos/teorth/erdosproblems/pulls?state=all&per_page=15`
     - `repos/openai/math/commits?per_page=15` (if public) and `users/Harmonic-Math/repos` / `users/borisalexeev/repos` / `users/YaelDillies/repos` / `users/lsernau/repos` / `users/0thernes/repos` / `users/dawncx0825/repos` (sorted by `pushed`, top 5 each).
   - **arXiv API (`export.arxiv.org/api/query`)** for Dec 14–22, 2026 papers (`cat:math.NT OR cat:math.CO OR cat:math.AG OR cat:math.GR OR cat:math.CA OR cat:math.MG`) containing `"conjecture"` or `"Erdos"` or `"Erdős"` or `"disprove"` or `"counterexample"` or `"resolution"` in title/abstract (`max_results=40`, `sortBy=submittedDate`).
   - **Web / RSS checks (`curl -sL --max-time 15`):**
     - `https://erdosproblems.com/forum` or `https://erdosproblems.com/changes` / `https://erdosproblems.ai/problems` (check if ANY solves beyond `#361,#535,#1017,#1132,#1160,#1162,#1163` landed!)
     - `https://terrytao.wordpress.com/feed/` (top 5 recent posts)
     - `https://deixiv.org/` (newest math entries if not already portalled).
3. **Deduplicate strictly against `frontier_portals.md`** (verify each surviving candidate with `rg` so ONLY genuinely unportalled solves or brand-new deltas appear in the main list!).
4. **Assign Law-4 verification tags** (`LEAN_VERIFIED`, `PREPRINT_PEER_TRACK`, `CLAIM_UNVERIFIED`) + **Law-5 Stage A->B bare operators** + check collisions with our 14 active Erdős targets (`#151,#195,#243,#273,#311,#361,#600,#616,#628,#642,#644,#686,#1056,#1082`) and pillars (`math0`, `continuum`, `incentre-lattices`, `bayt-al-hikma`, `verge`, `aletheia alg-sieve`).
5. **Run `portal_ingest_interpose.py`** on the stripped operator summary of the top P0/P1 hits -> save to `INTERPOSE_HITS.json`.

### Required Outputs (write ALL 3 cleanly before exiting!):
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi298_recent_math_solves/RECENT_MATH_SOLVES_SWEEP.json`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi298_recent_math_solves/RECENT_MATH_SOLVES_SWEEP.md` (ranked `P0`, `P1`, `P2` + brief dedup appendix + top 3 recommended immediate strikes)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi298_recent_math_solves/RECEIPT_LPI298_SWEEP.md` (**STRICTLY `<= 25` lines!**):
   - Total sources swept, raw candidates checked, genuinely NEW unportalled solves count (`P0/P1/P2`)
   - Active Erdős target collision status (`0` or exact numbers)
   - Top 5 genuinely NEW unportalled solves (1 line each: title, exact URL, date, verification tag, pillar match)
   - SHA-256 of `RECENT_MATH_SOLVES_SWEEP.md` and `RECENT_MATH_SOLVES_SWEEP.json`.
