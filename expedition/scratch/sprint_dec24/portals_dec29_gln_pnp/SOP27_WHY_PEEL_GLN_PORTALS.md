# SOP-25 × SOP-27 why-peel: LPI-422 portal batch (2026-12-29)

**Classes:**
- **T1** — a name or label only
- **T2** — true only relative to a chosen definition or representation
- **T3** — true under stated conditions or within a stated scope
- **T4** — certified bedrock, or an explicitly open boundary

Each claim is peeled by asking "why believe it?" until the answer is something checkable. Details are in `OPUS56_GLN_SEMANTIC_AUDIT_REPORT.md`.

## Portal 1: `constantterm/gln`

| # | Claim | Why-peel | Class |
|---|---|---|---|
| G1 | The audited files are the challenge | SHA-256 matches the brief. Git blob hashes equal the live repo's. The repo has had no commits since the README. | **T4** |
| G2 | No escape hatches in the challenge | Zero `axiom`, `opaque`, `unsafe`, `extern`, `implemented_by`, `native_decide`. Comparator permits only `propext`, `Quot.sound`, `Classical.choice`. | **T4** (textual) |
| G3 | Every `sorry` is a proof obligation | All 516 sorry owners are exact comparator targets. None is in a `def` or `structure`. | **T4** (textual) |
| G4 | `new_file` opens no soundness gap | It only resets elaborator caches and the module name. Comparison is on rechecked kernel exports. | **T3**: by reading, not tested |
| G5 | The theorem implies classical RH | Conjunct `_root_.RiemannHypothesis` at line 37637 is Mathlib's definition about `riemannZeta`. No intermediate definition. | **T4** for the statement |
| G6 | GRH, Ramanujan–Selberg, λ = 1/4, reciprocity both ways, Hasse–Weil, section conjecture, p-curvature, Arthur–Ramanujan are stated faithfully | Traced to Mathlib leaves. Conclusions are not baked into definitions. Witnesses fit. Anti-vacuity clauses exist. | **T3**: one auditor's reading, limited to the traced clauses |
| G7 | GRH covers Dirichlet L-functions as Mathlib defines them | The file uses its own Euler products, not Mathlib's `LSeries`. The match was checked by eye, not stated in Lean. | **T2** until a Mathlib-only corollary is checked |
| G8 | "Cusp forms are covers", "points are zeros", "shtukas" | Stated in the author's own structures (`World`, `Theta`, `Cover`, …). They are non-vacuous only via the file's own existence theorems. No textbook counterpart. | **T2** |
| G9 | Names like `shtukas_definition` and `points_are_zeros_definition` describe classical objects | They name existence theorems about the author's objects. | **T1** |
| G10 | The theorems are proved | MIT receipts: 4 of 8 checks pass, comparator and paranoid still running, nothing rejected. Not reproduced here. | **T3**: third-party, pending |
| G11 | The RH proof is correct mathematics | Final step is classical: Weil bound plus Landau. The core is a continuous-rank curve built from ultraproducts of combinatorial models; nobody I know of has checked it by hand. | **T4 open boundary**. Only a completed kernel check would close it. |
| G12 | `constantterm` is Andrew Sutherland (earlier worker report, line 130) | Unsupported. The MIT page refers to "the author" separately. | **T1, false**. Retract. |

## Portal 2: `helenristov/pnp-lab` Note 41

Source: `research-notes/LockLab-Note-41.pdf`, 7 pages, dated 17 Dec 2026, read with `gh api`.

| # | Claim | Why-peel | Class |
|---|---|---|---|
| N1 | Proposition 1: a decision-only rewrite exists with q = 0 | Pick the constant-true or constant-false circuit according to the right answer. This exists for each input but cannot be found by any procedure. | **T2**: existence without uniformity; the note says so itself |
| N2 | Theorem 2: a uniform poly-time rewrite with q ≤ c·log N exists **iff** P = NP | Checked. For C ⇒ A, enumerate the 2^q ≤ N^c points of the translate P(ker A). A ⇒ B: decide, then output a constant. B ⇒ C: trivial. The equivalence is correct. It restates "3-SAT ∈ P" and does not move P vs NP. | **T3**: a conditional equivalence, correctly scoped |
| N3 | Corollary: F_k needs q ≥ n when one affine interface must answer every restriction | Checked. The model count 4^k + 3^k is odd and exceeds 2^{n−1} = 4^k, verified numerically for k = 1, 2, 4, 8. A nonzero translation of F₂ⁿ pairs points, so B(W) = 0. Rank–nullity gives n ≤ q. | **T4**: elementary, restricted family |
| N4 | The earlier worker report's "Note 41: log-dimension rewrite ≡ P=NP" | Accurate as a summary of N2. Its link from P=NP to CTCs and RH (line 167) has no support. | Summary T3; the link is **T1** |

## Portal 3: arXiv:0808.2669v1 (Aaronson–Watrous) CTC resolvent

| # | Claim | Why-peel | Class |
|---|---|---|---|
| C1 | R_z = z(I − (1−z)M)⁻¹ for z ∈ (0,1), and R = lim_{z↓0} R_z is the superoperator of the fixed-point projection Λ | Primary text, lines 510–560 of `raw/arxiv_0808.2669v1.txt`. Neumann series. Entries are bounded rational functions of degree ≤ N² (Cramer's rule), so the limit exists. ΦΛ = Λ. | **T4**: published theorem |
| C2 | R can be computed in NC | Determinants of polynomial matrices in NC. The limit is the lowest nonzero coefficient ratio. | **T4** (relies on cited NC algebra) |
| C3 | Earlier worker report, line 113: "the fixed-point is the limit as z → 1" | **Wrong.** The paper says z ↓ 0, and R_1 = I. Example: M = [[1/2, 1/3], [1/2, 2/3]]. At z = 10⁻⁶ the columns of R_z are (0.4, 0.6), the fixed point. At z = 1, R_z = I. | **T2 error** in the worker report. Correct to z ↓ 0. |

## Batch summary

- **T4 bedrock:**
  - G1–G3 (file identity and cleanliness)
  - G5 (the RH statement is Mathlib's)
  - N3 (Note 41's restricted lower bound)
  - C1–C2 (the CTC resolvent)
- **T4 open boundary:** G11, whether the gln RH core is correct. The pending comparator and Lean paranoid runs are what would settle it.
- **T3:** G4, G6, G10, N2.
- **T2:** G7, G8, N1, C3.
- **T1:** G9, G12, the N4 link.
- **Corrections to carry forward:**
  - G12: retract the Sutherland attribution.
  - C3: the limit is z ↓ 0, not z → 1.
  - N4: drop the P=NP/CTC/RH link.
- **Next action:** kernel-checked, Mathlib-only corollaries of the gln headlines. GRH for Mathlib's Dirichlet L-functions (closes G7) and |τ(p)| ≤ 2p^{11/2} for Δ. These need Lean, so run them after the GPU job.
