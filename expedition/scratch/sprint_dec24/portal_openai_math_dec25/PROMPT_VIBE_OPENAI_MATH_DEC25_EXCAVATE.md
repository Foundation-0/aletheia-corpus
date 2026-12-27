# Full Lossless T0 Excavation & Turn-0 Interposition — `openai/math` (`history.md#december-25-2026`)

You are an Aletheia portal excavator performing a **full lossless T0 excavation** (no skimming!) of:
`https://github.com/openai/math/blob/main/history.md#december-25-2026`

Do NOT use the GPU (`CUDA_VISIBLE_DEVICES=""`) and do NOT run heavy Lean builds right now.

## Working Directory
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25`

## Mandatory Excavation Steps (Lossless T0 + SOP-9 + SOP-18 + SOP-19)
1. Clone or fetch `https://github.com/openai/math` cleanly into `/tmp/openai_math_repo` (or inspect via `gh api` + `git clone --depth 50 https://github.com/openai/math.git /tmp/openai_math_repo`).
2. **SOP-9 (Full-Branch & Open-PR Enumeration):** Enumerate ALL branches (`gh api repos/openai/math/branches --paginate`) and ALL open PRs (`gh pr list --repo openai/math --state open --limit 50`) + recent merged PRs/commits around Dec 2026! Save full raw list to `raw_branches_prs.json`.
3. **Full Lossless Reading of `history.md` (especially December 25, 2026 and any neighboring Dec 2026 entries):**
   - Copy raw `history.md` into `raw_history.md`!
   - Follow EVERY single link in the December 25, 2026 entry (and any Dec 2026 updates): every repository file, markdown/TeX/PDF/Lean file, arXiv link, Erdős problem / conjecture link, blog post, or external reference (**SOP-18 nested link excavation**, depth 1 -> 2, cycle-safe, public-only, zero CAPTCHA bypass!). Save raw downloaded/copied T0 files into `raw_t0/` and build a complete link DAG in `LINK_DAG.md`.
4. **Extract Exact Bare Mathematical Operators (Law 5 Stage A -> B):**
   - For EVERY theorem/problem/proof in the Dec 25, 2026 release, record verbatim:
     - Exact problem statement, conjecture ID (if Erdős / open problem / benchmark), date, authors/contributors, verification status (Lean 4 / human-refereed / informal / open caveats).
     - Exact core proof mechanism / bare mathematical operator (strip all marketing labels: what exact inequality, combinatorial/analytic/algebraic/probabilistic/spectral/topological gadget actually closed the proof?).
     - Exact scope, sharpness limits, and open follow-up questions left open by the paper/proof!
5. **SOP-19 Turn-0 Domain-Stripped Interposition (`epistemic_rag.sqlite`):**
   - Run:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "openai/math Dec 25 2026" --text "<bare operator summary>" --json > interpose_hits.json`
     (use a clean temp file or concise text argument so shell quoting is clean!).
   - Also scan our local `Foundation-0/math0` / `[REDACTED_SECRET:private_org_ref]` / `cartography/PI_IDEAS_LEDGER.md` / recent `V1`–`V7` breakthroughs for exact-operator intersections or immediate unlock opportunities!
6. **SOP-12 Living PI Queue & Portal Logging:**
   - Append one clean JSONL record to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` (valid single-line JSON, next available `id`, `kind: "portal"`, `ts_utc`, `text`, `status: "OPEN"`, `active_operators`, `pointers`).
   - Append a concise entry for `openai/math#december-25-2026` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`.
7. Clean up `/tmp/openai_math_repo` when finished (keep harvested T0 files in `raw_t0/`!).

## Final Output (`<= 38` lines!)
Write a crisp, dense, lossless executive brief to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/EXCAVATION_BRIEF.md`
covering:
- Exact title(s) & theorem statement(s) in `openai/math` Dec 25, 2026 (plus any open PRs / non-`main` branches)
- Exact bare mathematical operator / proof engine (Stage A -> B)
- Verification status (Lean / formal / informal / caveats)
- Top exact-operator interposition hits across our pillars (`interpose_hits.json`)
- Top 3 concrete high-value next strikes for `gpt-6.3-astra` + `claude-opus-5-6 xhigh` ping-pong (Why-Peel, Neighbor Excavation `U-1..U-5`, tightening/generalization, or open-conjecture unlock!).
