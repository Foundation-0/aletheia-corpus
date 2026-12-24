You are executing `LPI-298`: a comprehensive, high-signal sweep for **recent mathematical solves / conjecture resolutions** (especially Dec 10–22, 2026, prioritizing the last 7 days: Dec 15–22, 2026) that we have **NOT YET ingested or portalled** in our workspace.

Output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi298_recent_math_solves/` (create if needed).

### Step 1: Build our Already-Ingested Dedup List
Before searching externally, inspect what we HAVE already ingested so you do not return stale duplicates:
- Read the recent portal headings/URLs from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` (especially the last ~1,200 lines / Dec 2026 entries) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_watch/LATEST_DELTA_SUMMARY.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` (tail ~60 lines).
- Note explicitly what is ALREADY known (e.g., `1337isnot1337/solved-conjectures`, `erdosproblems.ai` batch of 7 solves `#361,#535,#1017,#1132,#1160,#1162,#1163`, `dawncx0825/JSP-000546`, `openai/jillclimb`, `deixiv.org`, `lsernau`, `formal-conjectures` up to `#11357`, `atlas-lean` up to `#61633`, `math0` our own solves). Only include an item from those domains if it is a **genuinely newer solve / newly posted item** NOT already in `frontier_portals.md`!

### Step 2: Broad, Multi-Source Sweep for Unportalled Recent Math Solves
Use your web search / `curl` / `gh api` / GitHub search / arXiv API (`export.arxiv.org/api/query`) tools to sweep ALL of the following surfaces for recent math solves (Dec 2026, especially Dec 15–22, 2026):
1. **Erdős Problems Ecosystem:**
   - `erdosproblems.com` (recent forum / newly solved list / status changes), `erdosproblems.ai` (any solves beyond the 7 `#361,#535,#1017,#1132,#1160,#1162,#1163`), `teorth/erdosproblems` recent commits/PRs/issues, GitHub code/repo search for `"erdos"` + `"lean"` pushed after `2026-12-14` (`gh api "search/repositories?q=erdos+lean+pushed:>2026-12-14&sort=updated&per_page=30"`).
2. **Formalized Proof & Conjecture Repos on GitHub (Dec 14–22, 2026):**
   - Search GitHub repos/PRs pushed after `2026-12-14` matching `conjecture` + `lean4`, `solved` + `lean4`, `formal-conjectures`, `mathlib` breakthrough formalizations, `palomar`, `aristotle`, `harmonic`, `seed-prover`, `alphaproof`, `axiom`.
   - Also check recent notable mathematicians / formalizers on GitHub (`teorth`, `borisalexeev`, `YaelDillies`, `b-mehta`, `plby`, `mo271`, `kim-em`, `0thernes`, `lsernau`, `jacobbudnitz`, `dawncx0825`, `Harmonic-Math`, `google-deepmind`, `facebookresearch`, `openai`).
3. **arXiv / AlphaXiv Recent Conjecture Resolutions & Breakthroughs (Dec 12–22, 2026):**
   - Query arXiv API / search `math.NT`, `math.CO`, `math.AG`, `math.GR`, `math.CA`, `math.PR`, `math.MG`, `math.SP`, `cs.CC`, `math-ph` for papers resolving named conjectures, Erdős problems, Ramsey/Turán/additive combinatorics/sphere packing/matrix multiplication/spectral graph/number theory bounds, or introducing major new proof techniques.
4. **Math News, Blogs, Labs & Benchmark Solves (Dec 12–22, 2026):**
   - Check Terence Tao's blog (`terrytao.wordpress.com`), Gowers, Kalai, Quanta, Lean Zulip highlights, `deixiv.org` newest posts, Harmonic / DeepMind / OpenAI / Anthropic / Qwen / DeepSeek math solve announcements, FrontierMath / Putnam / Erdős AI solve drops.

### Step 3: Rigorous Dedup + Law-4 / Law-5 Triage
For EVERY candidate discovered:
1. Verify via `rg` against `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` that it is **NOT** already portalled (`ALREADY_IN_PORTALS: NO`). Drop or place in a short "already covered / delta-only" appendix anything already ingested.
2. Assign an honest **Law-4 Verification Tag**:
   - `LEAN_VERIFIED` (specify 0 sorry / axioms if checked)
   - `PREPRINT_PEER_TRACK` (arXiv / known author / concrete theorem)
   - `CLAIM_UNVERIFIED` (flag any unverified, incomplete, or suspicious/crank claim honestly!)
3. Strip labels to **Stage A->B bare mathematical operators** (Law 5) and check direct convergence with:
   - Our 14 active Erdős targets: `#151, #195, #243, #273, #311, #361, #600, #616, #628, #642, #644, #686, #1056, #1082`
   - Our active pillars: `math0` (odd-girth, matmul flip-graph, Schur-Plücker, additive combinatorics, extremal graph theory), `continuum` (LiftedConeDefect, trace-1 Gram moment envelope, 4D Ṭūsī simplex, Hadamard/Clebsch), `incentre-lattices`, `bayt-al-hikma`, `verge` (ACO/Bees/Lakatos), `aletheia alg-sieve` (exact integer algebraic objects!), and `Moissanite-Labs` (spectral/routing/quantization bounds).
4. Rank into `P0` (immediate strike / collision / high-value breakthrough), `P1` (strong cross-pollination), `P2` (watchlist).
5. Run `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "LPI-298 recent math solves sweep" --text "<domain-stripped summary of top P0/P1 hits>" --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi298_recent_math_solves/INTERPOSE_HITS.json` if top P0/P1 hits are found!

### Step 4: Write Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi298_recent_math_solves/RECENT_MATH_SOLVES_SWEEP.json` — structured JSON list of all genuinely NEW unportalled solves (`id`, `title`, `url`, `date`, `source`, `erdos_number`, `verification_status`, `priority`, `bare_operators`, `pillar_matches`, `why_it_matters`).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi298_recent_math_solves/RECENT_MATH_SOLVES_SWEEP.md` — clean ranked report (`P0` -> `P1` -> `P2` + dedup appendix + top 3 recommended immediate strikes).
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi298_recent_math_solves/RECEIPT_LPI298_SWEEP.md` (**STRICTLY `<= 25` lines!**):
   - Total sources swept, total candidates found, exact count of genuinely NEW unportalled solves (`P0 / P1 / P2` breakdown)
   - Any collision alerts on our 14 active Erdős targets
   - Top 5 genuinely NEW unportalled solves (1 line each: title + URL + date + verification tag + pillar match)
   - SHA-256 of `RECENT_MATH_SOLVES_SWEEP.md` and `RECENT_MATH_SOLVES_SWEEP.json`.

Work efficiently and cleanly; verify every URL and date directly from tool output (zero hallucinated URLs or arXiv IDs!).
