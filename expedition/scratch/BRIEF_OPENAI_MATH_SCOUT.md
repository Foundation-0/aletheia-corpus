# Ephemeral Scout Brief: `openai-math-scout` — Full `SOP-9/12/18/19` Excavation of `openai/math` Portal (`LPI-44`)

Load profile: `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/profiles/scout.md` (if present). Stay `< 200K` context (`rg -n`, `<= 120L` slices, zero `StartLine=None` on giant files, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).

## Mission
The PI just flagged **`https://github.com/openai/math`** as a high-priority frontier portal ("huge updates recently... solved Schanuel's conjecture apparently!"), with `< 2.5 hours` left until the `GPT 6.3 Astra` 24h reset (`2026-12-12T22:42Z`) and `40%` Astra Ultra quota still available to burn on **high-value force-multiplier builds** across our orgs (`Foundation-0`, `Moissanite-Labs`, `aska-physical`).

## Execute Strictly in Order (Target `< 3 minutes` Total)
1. **Full Repo, Branch & Open-PR Excavation (`SOP-9`, `SOP-18`):**
   - Check `[REDACTED_SECRET:unix_home_path]/Projects/portal-openai-math` (if still cloning or missing, clone `https://github.com/openai/math.git` into `[REDACTED_SECRET:unix_home_path]/Projects/portal-openai-math` cleanly; check `git log -n 20 --stat`, ALL remote branches `git branch -r`, and open PRs/issues via `gh pr list -R openai/math --limit 20` & `gh issue list -R openai/math --limit 20`).
   - Identify **EVERY major recent solve / paper / Lean file / proof directory** in `openai/math` (especially Schanuel's Conjecture and all other recent updates!).
   - Read the actual abstracts, theorem statements, proof architectures, and key mathematical operators/lemmas (NOT just titles! Law 4 & Law 5 Stage A→B: strip labels down to the exact underlying operators — e.g., Ax–Schanuel, o-minimality, Zilber–Pink, Pila–Wilkie, Stepanov/Padé auxiliary polynomials, Baker/linear forms in logs, transcendence/algebraic independence, exponential rings, Picard–Fuchs, Mahler, diophantine, spectral/analytic bounds, etc.!).
   - **Adversarial Audit Check (Law 3 & Law 4):** Explicitly verify whether each claimed solve (especially Schanuel's Conjecture!) is (a) a genuine Lean-checked / complete proof or conditional/special-case/partial/unverified draft, (b) what axioms/assumptions it uses (if Lean, check `axiom` / `sorry` / `admit`!), and (c) what **concrete reusable computational / algorithmic / mathematical operator** can be extracted!
2. **Record Living PI Idea `LPI-44` (`SOP-12`, Zero-Drop):**
   - Append `LPI-44` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (`ALIVE`) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` (`{id: "LPI-44", kind: "portal", ts_utc: "2026-12-12T20:03:00Z", text: "...", status: "ALIVE", active_operators: [...], pointers: [...]}`).
   - Append the `openai/math` portal entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`.
3. **Turn-0 Domain-Stripped Interposition (`SOP-19`):**
   - Run `env CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "openai/math recent solves (Schanuel & frontier updates)" --text "<stripped operator list>" --json` (save JSON output to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/interpose_openai_math_dec12.json` — do NOT dump >40L to stdout!).
   - Map exact Law-5 bare-form cross-pollinations against our active repos & today's 16 builds:
     - `Foundation-0/math0` (just landed **Build 11** `PR #90` Stepanov Hasse–Schmidt curve synthesis + Padé/Wronskian effective irrationality certifier!)
     - `Foundation-0/ground0`, `Foundation-0/verge` (just landed **Build 16** continuous Brillouin torus $\mathbb{T}^d$ Fejér–Riesz Gram-SOS!)
     - `Foundation-0/hist0ria` & `Foundation-0/bayt-al-hikma` (`SOP-16`!)
     - `Moissanite-Labs/siliquant`, `Moissanite-Labs/pc-wsc`, `Moissanite-Labs/hone`, `Moissanite-Labs/transverse-interp`
     - `aska-physical/optifab`, `aska-physical/cfrp-truss`, `aska-physical/funi-floors`, `aska-physical/[REDACTED_SECRET:private_org_ref]`
     - `1337isnot1337/solved-conjectures` / `openai/math` upstream potential!
4. **Produce Concrete Force-Multiplier Action Menu (`<= 30L` `FINDINGS`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_OPENAI_MATH_PORTAL_DEC12.md` (`<= 35L`, dense & exact!) containing:
     - Exact inventory of `openai/math` recent commits/solves/branches/PRs (with exact file paths, Lean/PDF/TeX status, any `sorry`/axioms/conditions!).
     - Exact bare-form mathematical operators extracted from Schanuel & other solves.
     - Top `4–5` concrete, **non-rote, `PRODUCTION_SYSTEM` / `FRONTIER_RESEARCH` `GPT 6.3 Astra (ultra)` build proposals** (naming exact target repo, exact theorem/algorithm/empirical benchmark to build, and WHY it is a force multiplier!).
5. **Clean Exit (`SOP-17`):**
   - Call `post_message` (`<= 8L`, `<= 1,500 B`) starting with `[done] openai-math-scout` including SHA-256 of `FINDINGS_OPENAI_MATH_PORTAL_DEC12.md`, top solves + audit status, and top 3 Astra Ultra build targets, AND call `swarm_wait` in the same final turn!
