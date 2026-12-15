# External CLI Task (`SOP-11c` + `SOP-24` `apros` — ZERO Gemini Tokens): AlphaXiv Standalone Paper Prep for Bala Supercongruence Classification (Theorem B) & Companion Section on Hyperbolic Atiyah–Sutcliffe

## Guardrails (`SOP-24` `apros`, `Law 4`, `PRIV=0`)
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md` FIRST! Every sentence of the paper MUST match Raz's `apros` register (dense conceptual flow, exact mathematical precision, honest scope & limitations, British/natural prose where fitting, ZERO boilerplate AI intros, ZERO internal IDs like `EXP-*`/`Track *`/`SOP-*`/`LPI-*`, ZERO AI/model names, ZERO host paths).
- Read ALL primary `T^0` sources in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/`:
  - `FINDINGS.md` (full Sections A & B + adversarial self-audit)
  - `WHY_PEEL_AND_UNLOCKS.md` (if present — weave the `SOP-27` genus-0 vs genus-1 curve insight and any verified exact-$\mathbb{Q}$ ASD / $s=3,4$ findings cleanly into Section 5 Discussion/Open Problems!)
  - `BalaSupercongruence.lean` and `HypAtiyahSutcliffe.lean` (cite exact theorem names & literal `[]` axiom verification!)
  - `verification/bala.1.log` (exact grid counts & sharp exponent $\Delta = 2250 = 18 \cdot 125$).
- Author attribution (already confirmed by PI): **Ahraz Arifuddin** (`Foundation-0`).

## Deliverable: Publication-Ready AlphaXiv Manuscript Package
Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_aty_bala/alphaxiv_paper/` containing:
1. **`paper.tex` (clean, self-contained LaTeX — `amsart` or clean `article` with `amsmath,amssymb,amsthm,booktabs,hyperref`):**
   - **Title:** Crisp, mathematician-grade (e.g., *Complete Classification of a Two-Parameter Family of Binomial Supercongruences Modulo $p^{3r}$*).
   - **Abstract:** Concise, sharp statement of Theorem B ($\Delta = v_{m,s}(np^r; c) - v_{m,s}(np^{r-1}; c) \equiv 0 \pmod{p^{3r}}$ iff $c=0$ or $(c=-4, s\in\{1,2\})$), resolving Bala's $v_m(n)$ for all $m \in \mathbb{Z}$ (`OEIS A363986, A363988, A363990`) and proving no nonzero $p$-adic deformation rescues $s \ge 3$.
   - **Section 1 (Introduction & Prior Art):** Exact historical positioning — Bala (OEIS A363985/A363986/A363988/A363990), Coster (1988), Osburn–Sahu (2012), Osburn–Sahu–Straub (2016), Wentao Li (Lean formalization of A363985), DiscoCharlie (Nov 2026 Lean proof of $m=2$ A363986 via a different sum), and clearly separating what is newly proved here (uniformity for all $m \in \mathbb{Z}$ AND exact if-and-only-if classification over all $(s, c) \in \mathbb{Z}_{\ge 1} \times \mathbb{Q}$).
   - **Section 2 (Bivariate Generating Function & The Quadratic Identity):** Full proof of $S(1-y)^2 - 4z = (1-yS)^2 - 4zSy^2$ and reflected sums $U_j, T_j$.
   - **Section 3 (Proof of Sufficiency Modulo $p^{3r}$):** Complete 4-part elementary $p$-adic proof (negative-integer $p$-adic continuity, $\nu_p(A_j) \ge 2(r-t)$ carry bound, nested half-block $\sum j^{-2} \equiv 0 \pmod q$ cancellation, and joint Jacobsthal $R(x+y)$ precision $r+2t$).
   - **Section 4 (Proof of Necessity & Non-Existence of $p$-adic Deformations):** Exact first-digit formula $E_m(c)/p \pmod p$, $p=5$ obstruction for $s=3,4$, Bertrand's postulate for $s \ge 5$, perturbation rigidity around $b=0,-4$, and explicit falsification of $c = -27/4$ at $s=3$.
   - **Section 5 (Geometric & Structural Origin — Genus-0 vs Genus-1 Spectral Curve):** Clean exposition of why $w^2 = S(S(1-y)^s - 4z)$ transitions from genus 0 ($s \in \{1,2\}$) to genus 1 ($s \in \{3,4\}$) and hyperelliptic ($s \ge 5$), weaving any verified exact-$\mathbb{Q}$ findings from `WHY_PEEL_AND_UNLOCKS.md` with honest Law-4 distinction between proved theorems and conjectures!
   - **Section 6 (Machine-Checked Verification & Reproducibility):** Exact `2,430`-case grid table, sharp exponent $\Delta = 2250$, Pure-`Init` Lean 4.36.0 theorem table (`13` zero-axiom theorems), and explicit scope note on full universal Lean formalization in progress.
   - **References** (clean BibTeX `references.bib`).
2. **`paper.md`:** Clean Markdown twin for GitHub / AlphaXiv preview.
3. **`METADATA.json`:** Exact AlphaXiv metadata (title, author `Ahraz Arifuddin`, abstract, MSC 2020 codes `11A07, 11B65, 33C20, 68V15`, keywords, repo link placeholder).
4. **Compile & Hygiene Check:** If `pdflatex` or `tectonic` is installed, compile `paper.tex` cleanly (`0` undefined refs / `0` errors) and verify `aletheia audit-check` PASS on the entire `alphaxiv_paper/` directory!
5. **Receipt:** Write <=12-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_track1a_alphaxiv_paper_receipt.txt`.
