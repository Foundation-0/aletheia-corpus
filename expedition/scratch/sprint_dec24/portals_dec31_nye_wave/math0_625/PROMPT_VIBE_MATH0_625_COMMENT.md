You are packaging and posting a constructive, rigorously verified peer review comment on **`Foundation-0/math0#625`** (`zero-aska`, *Generic Rank of Complete Multipartite Graphs in Every Dimension*) on behalf of `@ahrazzle`.

Read these two local Phase-1 audit reports FIRST (all verified numbers come strictly from them — do NOT invent any figure):
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nye_wave/math0_625/MATH0_625_ASTRA_AUDIT_MAP.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nye_wave/math0_625/MATH0_625_GROK_WHYPEEL_MAP.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nye_wave/math0_625/raw_625.json` (read the existing `@ahrazzle` scope comment so we build on it cleanly without repeating it!)

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST! Mandatory external writing rules (`SOP-24`):
- British English spelling where relevant, crisp Raz technical prose, ZERO em dashes (`—`), ZERO en dashes (`–`), ZERO curly quotes (`“` `”` `’`), ZERO internal IDs (`LPI-*`, `SOP-*`, `EXP-*`, `U-1`, `T1`), ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO vendor/model/CLI names (`Astra`, `Grok`, `Gemini`, `Claude`, `Mistral`, `Codex`, `OpenAI`, `vibe`, etc.).
- Unique URLs only (every URL appears at most once; do not duplicate any link).
- Include the standard automated-posting blockquote (`> Note: This comment was drafted and posted by an automated research workflow...` matching the exact wording required by `verify_apros_gate.py` / `apros/SKILL.md`) ONCE.

Content of the review comment (~20–30 clean lines):
1. **Independent proof audit & exact modular verification:** Line-by-line review of `MANUSCRIPT.md` found no structural gap or counterexample inside the stated domain ($N \ge d+2$, $n_1 \le m = N-d-1$). Two independent zero-shared-code primal/Gale-dual finite-field solvers verified 3,009 rank comparisons per prime across a 180-case boundary grid ($d=17..28$, $k=4..8$, $n_1 - m \in \{-1,0,1\}$) plus 251 four-part Theorem Q spot checks ($m \le 6$) with zero discrepancies inside scope, and confirmed the existing `n_1 > m` scope note (where products span $\mathrm{Sym}^2$ and the naive formula overshoots, e.g. $(10,6,6,5)$ at $d=17$: naive 50 vs exact dependence 40).
2. **Literature indexing & small-clarity notes:** Note the exact match with Carlini, Catalisano and Geramita Theorem 4.3 (`https://arxiv.org/pdf/0909.3802#page=19`) under $n=m-1, m_i=a_i-1$, flagging the ambiguous index sum in their (ii)(c), plus clearing the $1/2$ factor in tensor coordinates over integer/modular charts.
3. **Three downstream structural findings sparked by this study:**
   - **Single-edge deletion rule:** Transitivity of within-part permutations implies that deleting a single edge from a complete multipartite graph behaves as a coloop iff the entire cross-part block does, with exact rank drop governed by the part-merge parameters (verified on focused deletion controls).
   - **Sharpness of the degree-2 cap (cubic $\mathrm{Sym}^3$ breakdown):** Replacing $T(x) = \binom{x+1}{2}$ by $\dim \mathrm{Sym}^3$ fails immediately at four parts: four generic 3-spaces in dimension 5 give 40 columns in ambient dimension 35 (Maxwell 5, exact kernel 6 over disjoint primes), and a systematic search finds 11 cubic excess families up to $+3$ (e.g. four 4-spaces in dimension 7: naive 3 vs exact kernel 6). This confirms that the Maxwell/Star/Triangle ceiling is genuinely a quadratic ($S^2$) phenomenon.
   - **Equilibrium stress-matrix rank preview (global rigidity):** Computing exact equilibrium stress ranks matches $(12,12,9,3) \mapsto 0$, $(13,12,7,4) \mapsto 10$, $(13,12,10,2) \mapsto 4$, and shows minimal $K_{9,8,8,8}$ in $\mathbb{R}^{17}$ has zero stress (hence rigid but not globally rigid) while adding a single brace jumps straight to full stress rank $m=15$, suggesting a clean strict-inequality characterisation of generic global rigidity for complete multipartite graphs.

Steps:
1. Write the draft comment to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nye_wave/math0_625/REVIEW_COMMENT_625.md`.
2. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nye_wave/math0_625/REVIEW_COMMENT_625.md` and iterate until **PASS: 0 failure(s), 0 warning(s)**.
3. Grep for zero forbidden strings (`/home/|LPI-|SOP-|grok|astra|mistral|gemini|claude|codex|openai|vibe`).
4. Post via `gh pr comment 625 -R Foundation-0/math0 --body-file [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nye_wave/math0_625/REVIEW_COMMENT_625.md`.
5. Live read-back: fetch the newest comment body via `gh api repos/Foundation-0/math0/issues/625/comments --jq '.[-1].body' > /tmp/live_625_comment.md` and run `verify_apros_gate.py --dupes --strict /tmp/live_625_comment.md` -> confirm **0/0 PASS**!
6. Write a concise receipt (comment URL + gate outputs) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_nye_wave/math0_625/COMMENT_625_RECEIPT.md`.
