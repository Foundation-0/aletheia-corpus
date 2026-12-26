# DAZE peer portal: notes (`LPI-130`, 2026-12-18)

**Source:** V. Arvidsson, *Digital Arithmetic Zero Encoding: A Source-to-State Proof of the Riemann Hypothesis*, dated 25 Nov 2026.
We only have two images from a peer: `share/12-17/abs.jpg` (page 1: title, abstract, TOC lines 1–3) and `share/12-17/bore.jpg` (a one-page plain-language summary). **Pages 2+ were not supplied.** Nothing below reconstructs definitions from them.

## Public availability (checked 2026-12-18, read-only)

`FULL_PAPER_PUBLIC=NOT_PUBLICLY_FOUND`

Three web searches ran: the exact title, and the author name with the distinctive terms "source-to-state", "totient seam", "Julia cell", "Hayman–Wu" and "prime-loop operator". None returned an arXiv, Zenodo, GitHub, PhilPapers or preprints.org record by Arvidsson or with this title. The nearest hits were unrelated unrefereed RH claims, for example preprints.org 202505.2110 ("centered Mellin seam involution") and Zenodo 18207869 ("ZCS–RH"). Neither is this paper. The search was brief: a non-indexed or very recent posting can't be ruled out.

## What page 1 claims (verbatim operators only)

- Quadratic area law from a "Pascal–Fibonacci rectification"; half-density gives λ(s) = −i(s − 1/2) and prime propagation p^{1/2−s}.
- A fixed conservative Julia cell yields the Euler pivot 1 − p^{−s}, the adjacent factor (1 − p^{−s−1})/(1 − p^{−s}), and a reflection whose norm defect has the sign of Re s − 1/2.
- Primitive seam: b*(s) = ζ(s)/ζ(s+1) on Re s > 0, "without using an Euler product in the critical strip".
- Δ_phys(s) = E(s) b*(s) with E a holomorphic unit. The Schur state solves (B − Q)x_s = E_0(s) b*(s) e_0 with (x_s)_0 = 1.
- At a zero this becomes a nonzero kernel state. Cayley/Redheffer maps carry it to 0 ≠ η_ρ = W Z(ρ) η_ρ. The contact form ⟨X_δ η̂, η̂⟩ = 0 with X_δ = tanh(δ L_P) "forces Re ρ = 1/2".
- Post-confinement "Hayman–Wu contact completion" (not analysed: no definitions available).

## Status

The elementary backbone is formalized in `lean/DazeBackbone/Basic.lean` and checked independently by `oracle_verify.py`. The RH-bearing steps are not verified and can't be checked from page 1: see `ANALYSIS.md` §3 (C1–C3). **This portal does not establish, and is not evidence for, the Riemann Hypothesis.**
