# Brief: `neon-stage-q2-krein` — SOP-27 Why-Peel + `Foundation-0/math0` PR Staging for $Q_2 < 87$ (Binary $Q_2 < 63$) & General-Dimension Krein Hierarchy

## Mission
You are a Pure-Neon (`gemini-4-neon-xhigh`) mathematician and release engineer working under `LPI-173` & `LPI-174`.
Your predecessor `neon-records-spectral` just verified **115 original Lean 4.36.0 theorems** (`49` in `Q2Sub100Record.lean` + `66` in `GeneralDimensionKreinHierarchy.lean`, both `leanchecker -v` exit 0, `3x R4` exact-Q oracle PASS) saved in:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/neon-records-spectral/`
- **H1A (`Q2Sub100Record.lean`, 49 thms):** Unrestricted finite heterogeneous product $Q_2 < 87$:
  $$\operatorname{Var}(f)^2 \le \left(2\sqrt{3}(1+\sqrt{2}) + \frac{24}{25}\right)^2 B^2 M \approx 86.9200 < 87 < 100$$
  shattering the prior $105.416$ bound by $> 18.49$ via Popoviciu Hilbert cover $\sum c_i \le 4B$ + 2-square rational SOS $\beta = 6/25$.
- **H1B (Binary Heterogeneous $Q_2 < 63$):** $C = (4\sqrt{3} + 24/25)^2 \approx 62.2236 < 63$ via 4-pt square-domain switching + exact degree-1 sharp $C=1$, 2-bit OR $C \ge 9/8$, simplex sharpness $4(1+\sqrt{2})$.
- **H2 (`GeneralDimensionKreinHierarchy.lean`, 66 thms):** General-dimension Krein calculus over any strictly ordered `CommRing` (`Fin n -> R`, arbitrary signature $\sigma$) + 6-witness Bandelt–Dress / cut-cone / Schoenberg hierarchy ($K_{1,3}$, Euclidean square, $C_4$, $K_{2,2,2}$, split-prime $K_{2,3}$ $+2$, $K_{3,3}$ $+6$).

## Tasks
1. **Quick SOP-27 Why-Peel (`SOP27_PEEL.md`, max 10 min):**
   - Inspect `Q2Sub100Record.lean`: why is $\beta = 6/25$ chosen, and what is the true continuous infimum of the 2-square rational SOS + Popoviciu cover mechanism (can we drop strictly below $87$ — e.g. $< 85$ or $< 80$ — quickly in Lean 4.36.0, or is $\approx 86.92$ near the exact saddle of this Hilbert cover)? If a structural wall remains (e.g., reaching $Q_2 < 60$ or exact optimal $C^*$), state the exact 1-equation wall and tag `LPI174_ESCALATE: YES` (or `NO` if already sharp).
   - Also check whether `d3lefts` (a public GitHub researcher) has an open-source repo where a future upstream PR/cross-pollination note might apply — record it neutrally in `STAGE_FINDINGS.md` only (DO NOT include GitHub usernames or internal notes as leaks if inappropriate; cite published/public benchmarks cleanly in `README.md` / `PR_BODY.md` as appropriate).
2. **Stage Clean `Foundation-0/math0` PR Locally (DO NOT PUSH!):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write all external prose (`README.md`, `PR_BODY.md`, `HEADLINER_ENTRIES.json`) strictly in Raz's voice (`apros`).
   - Clone `Foundation-0/math0` cleanly into `/tmp/pr_math0_q2_sub87_krein` on branch `feat/q2-sub-87-variance-record-and-krein-hierarchy` (author/committer `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`).
   - Place files cleanly under `studies/q2-sub-87-and-krein-hierarchy/` (`README.md`, `Q2Sub100Record.lean`, `GeneralDimensionKreinHierarchy.lean`, `exact_q_oracle.py`, `SOP27_PEEL.md`, `HEADLINER_ENTRIES.json`).
   - Re-verify both `.lean` files in place with Lean 4.36.0 (`-DwarningAsError=true`, `leanchecker -v`, `#print axioms` ⊆ `[propext, Classical.choice, Quot.sound]`, 0 forbidden tokens) and re-run `exact_q_oracle.py` `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 AST Assert nodes). Remove any `.olean` files before `git add`!
   - **Zero-Leak Audit:** ZERO `[REDACTED_SECRET:unix_home_path]`, ZERO internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `H1A`/`H1B`/`H2` if internal, `neon-*`, `cloud*`, `duo-*`), ZERO model/vendor/CLI names, ZERO `Co-Authored-By`.
   - Validate `HEADLINER_ENTRIES.json` against `Foundation-0/math0` `site/records.json` headliner schema (`title`, `tex`, `text`, `evidence`, `url`, `problem`).
   - Save `PR_BODY.md` and `STAGE_FINDINGS.md` (`<=18L`) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/neon-records-spectral/`.
3. Post a compact `<=8L` `[done]` message on the board with `STAGE_FINDINGS.md` path, sha256, branch, commit SHA, verdict, and `LPI174_ESCALATE` tag, then park on `swarm_wait`.
