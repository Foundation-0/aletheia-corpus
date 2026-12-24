# Wave 2 Frontier Strike W2-1: Adversarial Tomography of hexagonmath.org/2612.02490v1 (ECDLP L[1/2] + ec-dlog-lean-v1 + Thm A.1 Lattice Gaussian)

Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_ecdlp_audit/`. Create the directory if needed.
Prior Turn-0 excavation is at:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_hexagon_2612_02490/REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_hexagon_2612_02490/raw_paper.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_hexagon_2612_02490/link_dag.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_hexagon_2612_02490/eprint3145.html`

## Mission (Aletheia Laws 2, 3, 4, 5 — Steelman First, Then Exact Adversarial Tomography)
Kaiyi Zhang's preprint `hexagon:2612.02490v1` ("Elliptic Curve Discrete Logarithms in L[1/2] Time", self-labeled "Primarily AI-generated / human understanding: no parts") makes three extraordinary claims:
- **Theorem 1.1:** Machine-checked $L_q[1/2, c]$ ECDLP algorithm in Lean 4.30.0-rc2 (`ec-dlog-lean-v1`, 508 modules).
- **Theorem 1.2:** Deterministic single-tape TM worst-case bit time $L_q[1/2, \sqrt{12}]$ for *arbitrary* elliptic curves over $\mathbb{F}_q$.
- **Theorem A.1 (and Thm 9.1):** Unrestricted dim-$s$ lattice Gaussian computation in $2^{O(s)}(N+P)^{O(1)}$ time (claiming improvement over Elkies–Kieffer's $2^{O(s \log s)}$).

Execute four surgical, falsifiable checks — zero handwaving, exact file:line citations and reproducible code witnesses for every verdict:

1. **Formalization Claim-to-Witness Audit (`ec-dlog-lean-v1`):**
   - Locate the actual `ec-dlog-lean-v1` GitHub repo/release from `link_dag.json` / `REPORT.md`, shallow-clone/fetch it into `./ec_dlog_lean/` (bounded disk/RAM), and inspect the EXACT Lean 4 statement of Theorem 1.1 and every supporting definition/hypothesis!
   - Check:
     * Are there custom axioms, `sorry`, `native_decide`, or uninstantiated typeclass/structure hypotheses?
     * Does Theorem 1.1 actually prove ECDLP on a genuine computational model (single-tape TM / arithmetic circuit) for arbitrary curves over $\mathbb{F}_q$, OR is there a definitional gap (e.g., TM-vs-clock discrepancy, oracle/black-box free cost, vacuous hypothesis, non-uniform advice, existential $c$ hiding an unsatisfiable premise, or proving only a toy/degenerate property)?
     * Check Lean toolchain/imports/buildability (do NOT OOM the 31 GiB host; inspect AST/statements first, and only run targeted `lean` / `lake` checks if `ec-dlog-lean-v1` uses a compatible installed toolchain or fast single-module check).

2. **Shoup Generic-Group Lower-Bound Barrier on Proposition 3.2 ($\Omega(v)$):**
   - Examine Proposition 3.2's elliptic-net telescoping weight $\Omega(v)$ (`\Omega(v) \neq 0 \iff R_v = \mathcal{O}`) and Sections 3–5 carefully.
   - Test rigorously: can $\Omega(v)$ (or the algorithm's query/evaluation trace) be simulated in Shoup's Generic Group Model (GGM)?
     * If YES -> construct the clean generic-group reduction showing a direct contradiction with Shoup's $\Omega(\sqrt{r})$ lower bound (killing the algorithm outright!).
     * If NO -> pinpoint the EXACT non-generic algebraic data used (e.g. coordinate/Weierstrass representation, Weil pairing, elliptic-net division polynomials, field arithmetic) AND determine whether that non-generic step actually survives bit-complexity / coefficient-size / cancellation analysis!

3. **Saroha-Style Proof & Parameter Audit of Sections 6–10 ($\sqrt{12}$ Bound):**
   - Audit every inequality leading to Eq. (10.5) ($T \le D^* Y^{10} + Y^6 n^{d/2}$) and the claimed $L_q[1/2, \sqrt{12}]$ asymptotic.
   - Distinguish: (a) genuine mathematical errors / hidden circularities / missing dependence on $q$ or $d$ (which falsify Theorem 1.2 outright), vs (b) merely galactic implied constants (as in Saroha ePrint 2026/3145). If galactic, compute explicit crossover thresholds; if mathematically broken, give the exact broken lemma/equation and minimal counterexample!

4. **Independent Audit & Salvage Check of Theorem A.1 ($2^{O(s)}$ Unrestricted Lattice Gaussian) & Lemma 6.1 (Common Weights):**
   - Steelman Theorem A.1 & Theorem 9.1 thoroughly: even if ECDLP fails, is the $2^{O(s)}(N+P)^{O(1)}$ lattice Gaussian algorithm mathematically sound (genuinely beating Elkies–Kieffer $2^{O(s\log s)}$), OR does it have a hidden flaw / missing factor of $s^s$ / Voronoi-cell count blowup?
   - Write an exact-$\mathbb{Q}$ / exact-integer Python verification script (`verify_hexagon_claims.py`, run with 3x R4 parity `-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s, zero `__pycache__`) testing small instances of Prop 3.2, Lemma 4.1, Lemma 6.1, and Theorem A.1!

## Required Outputs
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_ecdlp_audit/verify_hexagon_claims.py` (3x R4 parity PASS)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_ecdlp_audit/REPORT.md` (complete proof-level audit with exact file:line citations, Lean statement excerpts, counterexamples/repaired verdicts, and Law-4 novelty/status tags)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_ecdlp_audit/FINDINGS.md` (**strictly <=35 lines**: crisp verdicts on (1) `ec-dlog-lean-v1`, (2) Shoup GGM / Prop 3.2, (3) Sec 6–10 $\sqrt{12}$ bound, (4) Thm A.1 lattice Gaussian salvageability, exact counterexamples/file:lines, and whether this warrants a public formal refutation / `math0` PR or Theorem A.1 salvage strike)

Do NOT push to GitHub or open PRs. Keep Python clean (`python3 -I -B`, zero `__pycache__`).
