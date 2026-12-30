# Task (RO Reconnaissance): Lossless T^0 Dossier for Next Pure-Math Conjecture Wave + Portal Coverage Check

Run strictly read-only reconnaissance (ZERO repo edits, ZERO GitHub comments/PRs, ZERO HF writes) and save a compact, lossless `T^0` dossier to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/CONJECTURES_WAVE3_T0_DOSSIER.md`.

Use `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B` for any Python helpers. Keep `H4`-clean vocabulary throughout Part 1 (pure mathematics ONLY — zero ML/AI/RL/LLM/inference/tokenizer/quantization/HuggingFace terms in Part 1, because Part 1 will be read by pure-math proof workers!).

---

## Part 1: Lossless T^0 Extraction of Top 3 Open Pure-Math Conjectures (`1337isnot1337/solved-conjectures`)

For EACH of the following open issues on `1337isnot1337/solved-conjectures`:
1. **`#3519`** (Huang–Rao Question 5.1 follow-up: gap of three for every rank) AND its linked tracker issue **`#3494`**!
2. **`#1336`** (Jeśmanowicz' conjecture: residual `4 | mn` sector)
3. **`#337`** (Grimm's conjecture — Hall-deficient semiprime framing)
4. *(Bonus quick check)* **`#599`** (Kneser–Poulsen conjecture)

Perform the following exact checks:
- Fetch the FULL verbatim issue body and comment count via `gh issue view <num> --repo 1337isnot1337/solved-conjectures --json number,title,state,body,comments,labels,updatedAt`, plus check open PRs in `1337isnot1337/solved-conjectures` (`gh pr list --repo 1337isnot1337/solved-conjectures --state open --limit 100`) to confirm ZERO existing open PRs target `#3519`, `#3494`, `#1336`, `#337`, or `#599`.
- **For `#3519` (PRIORITY #1):**
  - Fetch/inspect the exact paper linked in `#3519` (`https://arxiv.org/pdf/2602.01692v3` or its HTML/TeX source `https://arxiv.org/html/2602.01692v3` / `https://arxiv.org/abs/2602.01692` — download to a temporary scratch folder inside `$HOME/.cache/pr_stage/conjectures_t0_fetch/` and delete before exit!).
  - Extract the **VERBATIM** statement of Question 5.1, the exact Frankl–Wang / Huang–Rao theorems already proved, the exact definitions (intersecting $k$-uniform hypergraph / family on $[n]$, $n \ge 2k+3$, degree threshold $\binom{n-2}{k-2}$, number of vertices of high degree $\le k+1$), the exact range of $(k, n)$ already resolved vs still open, and what `#3494` already proved!
  - Check whether `Foundation-0/math0` already has any related extremal set-theory / Erdős–Ko–Rado / Hilton–Milner / Frankl–Wang files (`rg` inside `$HOME/Projects/expedition/` if present, or `gh api` search on `Foundation-0/math0`).
- **For `#1336` (PRIORITY #2) and `#337` (PRIORITY #3) and `#599` (BONUS):**
  - Extract verbatim issue problem statements, exact residual open cases, exact parameters/bounds cited in the issue body, and list the linked reference URLs cleanly.
- Rank the 4 targets by **exact-computation / exact-algebraic / SDP crackability** (specifically noting for `#3519`: what small $(k,n)$ pairs like $k=3, n=9$; $k=4, n=11,12,\dots$ are open and whether exact rational LP/SDP or combinatorial shifting + exact induction can close either small cases OR an entire infinite family / lower $n$ threshold!).

---

## Part 2: User Request #80 Portal Coverage Check (Zero-Drop Verification)

Verify whether the 4 portals submitted in User Request #80 have ALREADY been excavated & logged in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/`:
1. `https://arxiv.org/html/2612.39689v1`
2. `https://github.com/evaccorp/spinor_loop_transformer/blob/main/spinor_loop_transformer.pdf`
3. `https://github.com/evaccorp/HexODE`
4. `https://people.mpim-bonn.mpg.de/scholze/Jugendtraum.pdf`

For each of the 4: report `COVERED` (with exact file path(s) in `scratch/` or `frontier_portals.md`) OR `UNEXCAVATED` (with a 3-line summary if fetched). Also check if any `1337isnot1337/solved-conjectures` reply arrived on `#3904` since `19:00Z`.

---

## Output Format
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/CONJECTURES_WAVE3_T0_DOSSIER.md` cleanly structured with:
- Section 1 (`H4`-clean pure math): Verbatim statements, open-PR collision check, exact open ranges & attack surfaces for `#3519` (with `#3494` & Huang–Rao `2602.01692v3` verbatim Question 5.1), `#1336`, `#337`, `#599`.
- Section 2: Coverage table for the 4 Request #80 portals + `#3904` comment status.
- Confirm `$HOME/.cache/pr_stage/conjectures_t0_fetch/` is deleted.
