# Brief: VIBE-FLASH-JL3657-SHIP — Ship Audited Jung–Lew `#3657` Classification ($2 \le d \le 8$ + $d=9$ & $d=13$ Findings) to `Foundation-0/math0` + `math0#54` + `1337isnot1337/solved-conjectures#3657`

## Mission
Package and ship the cross-family blinded-referee-verified (`PASS_WITH_FIXES`, 0 blocking defects) Jung–Lew `#3657` generic $d$-rigidity classification of complete multipartite graphs $K_{n_1,\dots,n_k}$ from:
- Primary bundle: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus60_jung_lew_3657/`
- Blinded audit verdict + verified `review/referee_recheck.py` & `review/supplement.py` ($d=9$ complete 4-exception classification + $K_{17,7,4,4}$ at $d=13$): `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/jl3657_blinded_audit_r1/BLINDED_AUDIT_VERDICT.md`

Target outputs:
1. **Pull Request to `Foundation-0/math0`** on branch `feat/jung-lew-3657-multipartite-rigidity` (inspect `Foundation-0/math0` directory layout first and match the exact convention of recent studies like `#514`/`#515`/`#516`, e.g., `studies/jung-lew-3657/` or `problems/jung-lew-3657/`).
2. **Tracker comment on `Foundation-0/math0#54`** summarizing the verified PR (linking the live `Foundation-0/math0` PR URL).
3. **External comment on `1337isnot1337/solved-conjectures#3657`** (pre-approved by user) reporting the complete verified classification for $2 \le d \le 8$ (`91,977` window tuples: `91,648` rigid, `329` flexible; unique reduced exception $K_{10,6,4}$ at $d=8$ with exact rational rank `123/124`), the complete $d=9$ reduced exception list ($K_{12,6,5}$, $K_{13,6,5}$, $K_{14,7,4}$, $K_{15,7,4}$, plus inherited $K_{10,6,4,1}$), the $d \ge 10$ counterexamples ($K_{15,7,5}$, $K_{13,7,7}$, $K_{21,8,6}$, $K_{15,6,6,2}$), and $K_{17,7,4,4}$ at $d=13$ disproving joint sufficiency of pairwise + overlap + tight-split conditions (`324/325` exact rational rank, Bolker–Roth/Sun–Ye split gives $F=3 > 2$ surplus), linking the live `Foundation-0/math0` PR URL!

## Mandatory Audit Fixes (`N1..N8`) & Packaging Rules
1. **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST!** Every shipped Markdown file (`README.md`, `REPORT.md`), PR body, `math0#54` comment, and `solved-conjectures#3657` comment MUST pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` with **0 failures, 0 warnings** (staged AND live via `gh`!).
2. **Stage ONLY in `$HOME/.cache/pr_stage/math0_jl3657`** (NEVER `/tmp`). Verify in a fresh clone `$HOME/.cache/pr_stage/math0_jl3657_verify`. Delete BOTH staging directories after full verification and BEFORE writing the receipt.
3. **Apply ALL `N1..N8` from `BLINDED_AUDIT_VERDICT.md` cleanly:**
   - **N1:** Regenerate `R4_PARITY.json` and `SHA256SUMS.txt` on the EXACT shipped files after all edits (no stale source digests!). Omit `BRIEF_*.md`, `*.log`, `prior_art_sources/`, `scratch/`.
   - **N2 (Honest Law-4 Attribution):** Attribute the split stress mechanism in Lemma Q (`\Omega = \alpha\beta^T + \beta\alpha^T`, $F = (A-d-1)(B_0-d-1)$) to **Bolker–Roth Theorem 1** (`N0`) and discuss **Sun–Ye Proposition 5.3** (`N0`, balanced-join quadric matrix `45` cols vs `44` rows for $K_{10,6,4}$); fix the conflation of Bolker–Roth $Q(C)$ with Gale quadrics; keep `N1_provisional` for the multipartite application, explicit exceptions, $2 \le d \le 8$ (and $d=9$) classifications, and $K_{17,7,4,4}$ $d=13$ obstruction.
   - **N3:** Add **"all parts at least 2"** explicitly to the tight-split exhaustive list (noting singleton-augmented examples like $(12,6,5,1)$ at $d=10$, $(15,7,5,1)$ at $d=11$, $(13,7,7,1)$ at $d=12$, and $(10,6,4,1)$ at $d=9$).
   - **N4:** Ensure `verify_jung_lew_3657.py` checks the four-part $d=12$ counterexample $(15,6,6,2)$ too (not only the 4 triples), AND include a clean standalone check (or bundle `verify_extensions.py` adapted cleanly from `review/supplement.py` with zero internal IDs) certifying the 4 reduced $d=9$ exceptions ($K_{12,6,5}$, $K_{13,6,5}$, $K_{14,7,4}$, $K_{15,7,4}$) and $K_{17,7,4,4}$ at $d=13$ (`324/325` exact rational rank)!
   - **N5:** State affine-span & size hypotheses in summaries, choose $n_1 = \max n_i$ in Lemma R4, initialize empty overlap penalties to zero, include the constant-rank chart openness argument in Lemma O, and explicitly discharge $N' = 0$ before referring to the window.
   - **N6:** Say the study leaves the general $d \ge 10$ criterion unresolved (do NOT claim every remaining window tuple is open; note our $d=9$ complete reduced classification & $d=13$ $K_{17,7,4,4}$ result!).
   - **N7:** Remove broken local links to `prior_art_sources/`; cite public arXiv/DOI/journal references; accurately note that Whiteley 1984 and Raymond 1984 full texts were not checked locally and that Garamvölgyi–Jackson–Jordán–Villányi (`arXiv:2511.00298`) discusses complete tripartite graphs $K_{m,m,d-2}, K_{m,m,d-1}$ for related matroids and connects completability to bar-joint rigidity.
   - **N8:** Fix the `--dmax 2` `KeyError` in `verify_jung_lew_3657.py` by guarding the $d=3$ examples with `dmax >= 3` (test `python3 -I -B verify_jung_lew_3657.py --dmax 2` exits `0`!).
   - Scrub any internal docstring reference (e.g. `OPUS60_JUNG_LEW_3657_REPORT.md` -> `REPORT.md`) BEFORE running `3x R4` and generating `R4_PARITY.json` & `SHA256SUMS.txt`!
4. **Strict Verification Gates (BOTH in Staging AND in Fresh Clone Post-Push):**
   - `sha256sum -c SHA256SUMS.txt` -> `RC=0`
   - `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on ALL shipped `.py` scripts (`verify_jung_lew_3657.py`, `independent_recheck.py`, `mutate_jung_lew_3657.py`, plus `verify_extensions.py` if added): `0` stderr, byte-identical stdout across all 3 runs, `30/30` (`100%`) mutations killed, and `verify_jung_lew_3657.py --dmax 2` exits `0`!
   - `0` bare `assert`s across ALL shipped `.py` files via Python `ast.walk`!
   - `0` floats in verification/certificate code (`int`/`Fraction` exact arithmetic only).
   - Full recursive leak scan across shipped directory AND all PR/comment bodies: ZERO `/home/`, `shahid`, `ASTRA-`, `OPUS-`, `LPI-`, `SOP-`, `EXP-`, `K-0`, `CS-`, `AUDIT-`, `codex`, `claude`, `vibe`, `mistral`, `gemini`, `anthropic`, `openai`, em-dash `—`, en-dash `–`, `@`-mentions -> **0 hits**!
   - `verify_apros_gate.py --dupes --strict` -> **0 failures, 0 warnings** on `README.md`, `REPORT.md`, staged & live PR body, staged & live `math0#54` comment, and staged & live `solved-conjectures#3657` comment!
   - End EVERY GitHub PR body and issue comment with the exact final line:
     `Posted via an automated research workflow on behalf of ahrazzle.`
   - Clean commit message with zero CLI/vendor co-author trailer.
5. **Deliverable:**
   Write concise ship receipt to:
   `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus60_jung_lew_3657/JL3657_SHIP_RECEIPT.md`
   containing: live `Foundation-0/math0` PR URL & commit SHA, live `math0#54` comment URL, live `1337isnot1337/solved-conjectures#3657` comment URL, shipped file table + SHA-256s, confirmation that `N1..N8` + $d=9$/$d=13$ findings were applied, staging + fresh-clone `3x R4` & mutation counts, leak scan `0`, staged + live `apros 0/0`, and confirmation both staging dirs were deleted.
