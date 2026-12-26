# thomasprellberg — Portal Excavation Summary

**Profile:** Thomas Prellberg, Prof. of Mathematics, QMUL. Account created 2026-02-04. 7 public repos, 0 gists, 0 followers. 135 publications (lattice walks, no-three-in-line, polyominoes, dilogarithm).

**Top math repos:**
| Repo | Stars | Lang | Pushed | Branches | PRs |
|---|---|---|---|---|---|
| `no-three-in-line-wavefront-certificate` | 1 | TeX | 2026-12-19 | main | 0 |
| `ntil` (catalogue) | 1 | Python | 2026-12-19 | main | 0 (17 issues) |
| `optimizationproblems` (fork of teorth) | 0 | — | 2026-12-19 | main + 7 `ntil-98a-*` | 0 |
| `no-three-in-line---CP-SAT` | 1 | Python | 2026-02-07 | main | 0 |
| `checkerboard-no-three-in-line-cert` | 0 | — | 2026-12-08 | main | 0 |
| `no-three-in-line` (CUDA fork) | 0 | Cuda | 2026-02-06 | master | 0 |

**Core operators (A→B bare):** Ordered wavefront sweep T(x,y)=√x+√y+Φ(x,y) on ℤ² → density H on mesh cells, M=∫H → line load A_L≤2-ε → earlier-pair kernel R_v≤(1-2ε)log n → angular integral J(p)=∫₀^π(∫F_p dt)²dθ → lemma: liminf D(n)/n ≥ M·min{2/A, π/√(3K)} → Möbius inversion over primitive directions (ζ(2)=π²/6) → two-stage mod-17 sweep → exact rational certificates (Fraction/int128) → LP duality w/ convex quadratic supporting planes → modular slope hashing mod 2³¹-1 → CP-SAT w/ rotational symmetry ρ(i,j)=(j,n-1-i).

**Interposition (4/7 pillars):**
- `math0` — **EXACT**: asymptotic lower bound constructive certificates + Möbius/ζ(2). Already connected: peeling/README.md refs `Foundation-0/math0/tree/46ddfa8/teorth_c98a`.
- `quotient-lp` — **CONDITIONAL**: LP duality w/ convex quadratic supporting planes.
- `continuum` — **CONDITIONAL**: angular integral J(p) (squared chord/X-ray transform); checkerboard continuum-to-discrete.
- `point-charges` — **CONDITIONAL**: exact rational witness format (not Lean-native).
- HoloSphere/SiliKernels, SiliQuant, Bayt — **NO-TRANSFER**: vocabulary-only ("kernel"=integral, "cuda"=fork, "lattice"=ℤ²).

**Top 3 strike candidates:**
1. **Lean formalization of ordered-sweep Theorem 2** (arXiv:2612.12629) → `Foundation-0/math0`. Kill gate: bounded-variation + Möbius error terms formalizability. C_98>1.56832 rests entirely on this unformalized theorem.
2. **Independent replay of prime-tail certificate** (C_98≥1.568320049862615) → publish replay log. Kill gate: pinned upstream SHA-256 availability.
3. **Mod-prime slope-hashing collinearity checker** (`ntil/tools/verify.cpp`) as Lean-verified tool → `Foundation-0/math0`. Kill gate: hash-collision-freedom proof cost.

**Key gap:** Zero Lean files across all 7 repos. All verification is computational (Python/C++ exact rational), not proof-assistant-based. Every C_98 bound asterisked "pending independent outside verification." Full report: `EXCAVATION_thomasprellberg.md`.
