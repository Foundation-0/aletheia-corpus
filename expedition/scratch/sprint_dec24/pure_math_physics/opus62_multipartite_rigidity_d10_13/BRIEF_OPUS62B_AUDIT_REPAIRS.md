# OPUS-62B: Surgical Repair of All Blinded Audit Findings (Blockers 1–7 & Warnings 1–5) for Generic $d$-Rigidity of Complete Multipartite Graphs ($2 \le d \le 16$)

ALETHEIA-SCOPE: pure-lean · CPU only · exact `int` / `fractions.Fraction` / modular arithmetic · zero floats · zero Lean build · 2026-12-31

## Mission

An independent, adversarial read-only audit of your complete multipartite generic $d$-rigidity classification (`OPUS62_MULTIPARTITE_RIGIDITY_D10_13_REPORT.md`, `classify_opus62.py`, `verify_opus62.py`, `mutate_opus62.py`, `run_r4.py`, `OPUS62_DATA.json`) returned **`PASS_WITH_FIXES`**:

- **Survived independent zero-shared-code verification:** Theorems 1, 2, 3; all `1,110/1,110` rigid bases attain full primal rigidity-matrix rank independently; headline ranks `184/185` ($K_{11,7,6}$ in $\mathbb{R}^{10}$), `389/390` ($K_{17,7,4,4,2}$ in $\mathbb{R}^{15}$), `439/440` ($K_{17,8,6,5}$ in $\mathbb{R}^{16}$), `487/488` ($K_{20,9,5,5}$ in $\mathbb{R}^{16}$); exact wedge spans `1/1`, `2/2`; exhaustive windows through $d=14$ and bounded $d=15,16$ with zero discrepancies; all `1,015` exception deficits corroborated.
- **Must be repaired completely to `PASS`:** Read the complete audit report at `BLINDED_AUDIT_RIGIDITY_D10_16_VERDICT.md` in your working directory (`426` lines) and resolve **EVERY SINGLE** Blocker (1–7) and Warning (1–5) raised across Sections 1–5:
  1. **Blocker 1 (Theorem 4 field quantifier):** Fix the field quantifier in Theorem 4 — over arbitrary real placements $p_v \in \mathbb{R}^d$, the linear system $\sum_i w_i \otimes \sum_{v \in V_i} \lambda_v \hat{p}_v = 0$ defines $\Lambda$ over the placement field (e.g., $\mathbb{R}$, or any subfield $F \subseteq \mathbb{R}$ containing the coordinates of $p$, with $\mathbb{Q}$ for rational placements). State and prove this cleanly over any placement field $F$.
  2. **Blocker 2 (2-direction and 3-direction wedge characterizations):** Fix the overstated characterizations of 2-direction and 3-direction wedge stresses as flagged in Section 1 (`Theorem 4 — REQUIRES CORRECTION`) so every claim is exact and proved.
  3. **Blocker 3 (Split-Q gap identity under truncated $D$):** Fix the Split-Q gap identity in Section 3 / report so it holds strictly under the stated truncated $D(x) = \binom{x+1}{2}$ for $x>0$ and $0$ for $x \le 0$ convention (including every sign/boundary condition), and verify it directly in `verify_opus62.py`!
  4. **Blocker 4 (Explicit singleton-reduction & size hypotheses):** Make the explicit hypotheses (`parts >= 2`, $N \ge d+2$, $n_i \le m$, singleton reduction / coning) completely explicit in the statements of universal `STAR` necessity (Theorem 2) and the first whole-split failure dimensions (`d=15`, `d=16`) so zero edge cases with singletons or $n_i > m$ fall outside the hypotheses.
  5. **Blocker 5 (Reject malformed negative-index reduction certificates):** Harden `verify_opus62.py` so every merge/contraction index is strictly validated (`0 <= idx < len(parts)`, distinct, valid types) — rejecting Python negative-index wraparound — AND add dedicated mutations in `mutate_opus62.py` proving malformed negative-index merge and contraction certificates are strictly KILLED!
  6. **Blocker 6 (Reject incomplete 4-part wedge spans):** Harden `verify_opus62.py` Section S7 so every wedge-span check requires the exact claimed span dimension (not silently accepting incomplete 4-part wedge spans, as demonstrated by the auditor's adversarial mutation!) AND add dedicated mutations in `mutate_opus62.py` proving incomplete 4-part wedge spans are strictly KILLED!
  7. **Blocker 7 + All 5 Warnings:**
     - Clarify the truncated binomial coefficient convention in Theorem 1 (defining $\binom{x}{2}_+ = x(x-1)/2$ for $x \ge 2$ and $0$ for $x \le 1$, or writing $D(n_j - p)$ explicitly and showing $D(n_j - p) = \binom{d+2-q+n_j}{2}_+$).
     - Expand Lemma E's stopping and pruning justifications in full mathematical detail (proving every loop bound and monotonicity step in `violating()` and `find_bases()`).
     - Fix every tautological or incomplete regression check flagged in Section 4 (`Demonstrated verifier weaknesses` and `Mutation suite and provenance`), and verify exact source hashes inside `run_r4.py` / `R4_PARITY.json` on the FINAL canonical scripts!
     - Supply the complete unbounded-surplus argument for arbitrarily many parts (Section 3: `Arbitrarily many parts`).
     - Preserve honest provisional novelty attribution (`N1_provisional`) and explicitly keep $d \ge 17$ (all parts $\le d$) scoped as a conjecture.

## Strict Hygiene & Deliverables

- Keep ALL code strictly zero-float (`0` float literals, `0` bare `assert` statements, standard library only).
- Keep the mathematical report clean and publication-ready (do NOT reference any model names, vendor names, or audit runner identifiers).
- Re-run `classify_opus62.py` (only if data changes), `verify_opus62.py`, `mutate_opus62.py` (confirming `100%` kill rate including the new adversarial mutations for Blockers 5 & 6 and regression fixes), `run_r4.py` (recording exact SHA-256 hashes of the final scripts in `R4_PARITY.json`), and regenerate `SHA256SUMS.txt` covering all canonical files (excluding `BLINDED_AUDIT_RIGIDITY_D10_16_VERDICT.md` and `.log` files) and verify `sha256sum -c SHA256SUMS.txt` `RC=0`.
- Write a concise repair report `OPUS62B_REPAIR_REPORT.md` (your required `--expect` deliverable) mapping EVERY Blocker (1–7) and Warning (1–5) to the exact file, section/lines, theorem fix, verification check, and mutation ID that resolves it.
