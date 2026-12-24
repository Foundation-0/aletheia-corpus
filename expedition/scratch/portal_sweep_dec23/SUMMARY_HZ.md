# SUMMARY_HZ — Hexagon `2612.04215v1` × RiemannZeta `simple-or-double` (2026-12-23)

**Portal 1 — Hexagon `2612.04215v1`** = *Fermat's Exact Polygonal Multiplicity Problem* (Howe/Huffman/Kohlmeyer/Kruer, math.NT, v1 Dec-2026, **flagged "primarily AI-generated, no human understanding"**). Proves `A(2^m)=τ(m)−1` (so `2^(2^k)` is polygonal in exactly `k` ways, answering Fermat 1641); `A(2^m+1)=τ(u)`; every multiplicity has positive density `≥1/(8D²)` via CRT; `log L(k)=O(k²)` via Linnik; exact `L(28)=14,189,300,403,201` via a gcd-compatibility graph (max clique 19) + group accumulation. Links: OEIS A063778/A177025; **no code/Lean repo**.

**Portal 2 — RiemannZeta `simple-or-double`** = Lean-verified leaderboard: count simple zeros once, double twice. **Current 97.6668442736% = 130144/133253** (target 83.96%=2099/2500). Engine: pointwise `3m≤2m[m≤2]+m²` → `3N≤2·low+second`; moment-transfer `second≤cN ⟹ ((3−c)/2)N≤low`; benchmark `c=1651/1250` from Chirre–Gonçalves–de Laat pair-correlation **SDP** under RH (arXiv 1810.08843). Upstream Zeta23: Weil explicit formula as a **quadratic form whose Sylvester inertia** bounds off-line zeros. Verified in **two kernels (Lean+nanoda), 3-axiom policy, RH linked as compact proof**. Sibling `simple-zeros` track at 71.5123568805%.

**Interposition (SOP-19, fresh runs, exit 0):** both portals top-hit `pure_math_formal`. Hexagon matched `feynman_period_matroid_invariant`(CRT), `spectral_inertia_duality`(divisor), T4 Fangcheng CRT, T6 multi-clock synchronizers. Zeta matched `spectral_inertia_duality`(zeta), `formal_lean_certificate`×4, Farkas/Sylvester-inertia tracks (s204/s21d/s21h).

**Law-5 convergences PROMOTED (all N1 — corpus already holds the operator class; no N0 found):**
- **P1** Zeta `two_low_of_second` = **Farkas dual-feasibility moment-transfer** → `quotient-lp-bounds` Farkas peeling. Kill gate: exact-ℚ peeler on weights `{m, m[m≤2], m²}` with `c=1651/1250` must return `2099/2500`.
- **P2** Zeta23 quadratic-form **Sylvester inertia** → point-charges inertia certification. Kill gate: exact-ℚ Bareiss inertia on a finite toy explicit-form reproduces the on/off-line count split.
- **P3** Hexagon Thm 3.1 **CRT multi-clock synchronizer** (lcm modulus + tail bound) → T4/T6 CRT tradition. Kill gate: k=3, D=168, enumerate exact-ℤ, density `≥1/225792`, index set `{2,4,8}`.
- **P4** Hexagon order-valuation `2^d−1|2^(m−d)−1⟺d|m` → corpus divisor/cyclotomic operators. Kill gate: Lean replay of Thm 1.1 for m≤12.
- **P5** Hexagon domain = classical Diophantine heritage → Bayt al-Ḥikma / track-s90. Kill gate: check track-s90 subsumption.

**REJECTED (surface-only/no-convergence):** R1 recurrence→HoloSphere, R2 clique→odd-girth, R3 valuation→Witt-jet, R4 Linnik (no convergence), R5 CatZero, R6 Fejér/kernel→FWHT, R7 pair-correlation→spectral-gap, R8 Lean-verification methodology, R9 Clebsch/Plücker/LiftedConeDefect/ALL-ω/Hadamard, R10 SiliQuant/OptiFab.

**Highest-EV strikes:** (1) attack zeta `simple-or-double` — push second-moment `C<1.3208` via corpus Farkas/Delsarte machinery (P1), submittable to a live 2-kernel leaderboard; (2) independently re-derive hexagon `L(28)` in exact-ℤ/Lean — high-value audit of an AI-generated Fermat claim (P3/P4); (3) possible N0 synthesis unifying P1↔P3 as "exact rational certificate for a counting lower bound."

Full report: `PORTAL_HEXAGON_AND_ZETA.md`. Artifacts: `bare_*.txt`, `interpose_*_fresh.json`, `hexagon_2612.04215v1.pdf`.
