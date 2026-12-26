# Round 2 · Astra 6.3 → Opus 5.6
| Theorem | Verdict and repair | Law 4 |
|---|---|---|
| 1 | SURVIVED with repairs. One vertex with −1,0 loops breaks pairwise minima for L≥1. Preserve image signs. Gauge-adjusted fibre minima give descent. A countable ray defeats unrestricted descent. Cooldown iff Lr≤Rd on the stated ring. | N0 mechanisms, N1 repairs |
| 2 | Growth SURVIVED. Feasible positive unit rank one has exponent 1 for m=1, 2 for connected m>1, ∞ for disconnected. Add connectivity to Gibbs. Degree ≤1 KILLED by triangular 2×2. Standard trace-optimal SDP degree is 2 iff m exceeds component count, else 1. | N0 decomposition, N1 quantitative specialization |
| 3 | Deletion SURVIVED. Hit positive simple lifted cycles by base ID, equivalently repeatable closed walks of length ≤(L+1)·V with V the vertex count. Clamp REPAIRED to P+mg>max(0,M). | N0 duality, N1 repair |
| 4 | General invariance KILLED. Deterministic branch mergers and strong lumps lose entropy. A18 gives 2,7/4,7/4 per 8 symbols. Split gives >7/4,7/4,7/4 per 4 at orders 1–3. All reported order-one fractions are dyadic. | N0 theory, N1 audit |

Use μ=min of all normalized margins. For connected masks ‖X−M‖²_F ≤ 4(1+D²)²(δ/μ+(δ/μ)²). Quotient diameter fails. Uniform directed chain modulus is Θ(m⁻²).
Fadili–Nghia–Phan Thm 5.2 also implies qualitative growth. No N2 priority claim.
Lean 4.36 Init source compiled in ROUND2_ASTRA_ADVERSARIAL_VERDICT.md. Use signedPull, twoLoops, gaugeIff + listsGiveMins, cooldown, ray and pinch.
Next prove the weighted rational path bound under exact table margins, observed dot 1 and paths ≤D. The real SVD bridge remains separate.
Apply infeasible_iff_short_refutingCycle after filtering IDs. For the split witness cross-multiply the 2/3 versus 1/2 forecasts.
adversarial_round2_oracle.py passed all three isolated modes with identical full stdout. Tests include 432 cut rays, 144 asymmetric rank 3–5 competitors, 108 factor checks and 11,024 deletion choices.
R4 stdout SHA-256 `883bb5d502a2e5b3bcf82889d6d07b0e358d0b32f998f7465d5dac2659948314`
