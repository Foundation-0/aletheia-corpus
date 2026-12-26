# External CLI Task (`SOP-11c` + `SOP-24` `apros` — ZERO Gemini Tokens): Upgrade AlphaXiv Paper Package (`v2`) with `WHY_PEEL_AND_UNLOCKS.md` + `ASTRA_SELF_METAREFLECTION.md`

## Guardrails (`SOP-24` `apros`, `Law 4`, `PRIV=0`)
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md` FIRST!
- Maintain Raz's exact `apros` voice (dense, direct, honest scope & limitations, ZERO boilerplate AI prose, ZERO internal IDs like `EXP-*`/`Track *`/`SOP-*`/`LPI-*`/`AUDIT-*`, ZERO host `/home/<user>` paths, ZERO private repo mentions).
- Strict Law-4 epistemic labeling throughout: cleanly distinguish **proved theorems** (`Theorem B`, exact algebraic lemmas), **verified exact-arithmetic findings / falsifications** (exact grid counts, genus-1 ASD & $\binom{dk}{k}$ tests), and **open conjectures / methodology observations**.

## Primary `T^0` Sources to Integrate
Read:
1. Existing `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/alphaxiv_paper/paper.tex`, `paper.md`, `METADATA.json`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/WHY_PEEL_AND_UNLOCKS.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/ASTRA_SELF_METAREFLECTION.md`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/FINDINGS.md` (to ensure zero contradiction with Sections A/B!)

## Upgrades to Apply to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/alphaxiv_paper/`
1. **Upgrade Section 5 (Structural Origin, Spectral Curve Geometry & Exact Generalizations):**
   - Weave the verified exact-$\mathbb{Z}$ results from `WHY_PEEL_AND_UNLOCKS.md` on the genus-0 ($s \in \{1,2\}$) vs genus-1 ($s \in \{3,4\}$) / hyperelliptic ($s \ge 5$) boundary, the exact locus of passing cases, any verified Atkin–Swinnerton-Dyer / $d \in \{3,4\}$ $\binom{dk}{k}$ tests (reporting falsifications just as prominently as confirmations!), and the four independent symmetry locks (`p >= 5`, `c = -4`, `s <= 2`, `3r`) + zero-moduli rigidity isolation.
2. **Add Dedicated Section / Subsection (Basis-Collapse Principle, Open Questions & Epistemic Discovery Note):**
   - Distill the sharpest, most falsifiable structural & methodological insights from BOTH `WHY_PEEL_AND_UNLOCKS.md` and `ASTRA_SELF_METAREFLECTION.md` — explicitly incorporating the newly verified quantitative results: (a) `192/192` exact CM ASD tests (`108` original + `84` independent replay, explicitly labeled conjectural for all depths $r \ge 3$ while $r=2$ is proved), (b) the exact $p=5$ base-class derivation modulo $5^{R+2}$ through depth $R$, (c) the unconstrained interior counterexample $F = -237988544$ demonstrating the essential role of the planar incidence constraint, (d) the degree localization of all `16,295` negative monomials strictly to degrees `19–23` and sharpened Handelman threshold `[5.36351384, 5.36351385)`, (e) exact formalization honesty (`14+9` theorem `#print axioms` checks vs `40` total `[]`-axiom declarations including helpers; full universal theorems are written/computer-assisted proofs, not yet fully formalized in Lean), and (f) the methodological finding that two algebraic proof defects ($s=2$ ratio & $c=0$ endpoint) survived the `2,430`-case grid and were caught only by directed symbolic self-audit, plus the four falsifiable open questions.
   - Keep the tone strictly mathematical and unsentimental (publishable on arXiv/alphaXiv without sounding like AI self-congratulation or mentioning vendor/CLI/model names!).
3. **Add Complete `references.bib` + Sync `paper.tex`, `paper.md`, and `METADATA.json`:**
   - Ensure every citation in `paper.tex` matches `references.bib` cleanly, braces & `\begin/\end` environments are 100% balanced, and `METADATA.json` is valid JSON (`author: Ahraz Arifuddin`).
4. **Verify Hygiene:**
   - Run `PYTHONDONTWRITEBYTECODE=1 "$HOME/.local/bin/aletheia" audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/alphaxiv_paper --safety-scan --include-host-hygiene` (MUST report `0` safety findings, `0` path findings!).
   - Write a <=10-line summary receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_alphaxiv_v2_weave_receipt.txt`.
