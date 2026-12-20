# SUMMARY_SAVANT_FALSE_BEDROCK (LPI-160 · 2026-12-19)

Packet: CORPUS_FALSE_BEDROCK_PACKET_COMPACT.md (6,623 lines; 7 ledgers + 359 scratch summaries). Sieve: T1–T4 + True-Bedrock test.
Verdicts: 15 False-Bedrock resurrections (T1=3 · T2=7 · T3=3 · T4=2) · 8 confirmed True Bedrocks.

## Top 10 ranked misses (citation · false wall -> peeled operator · yield)
1 · cartography/CONVERGENCE_WEAVES.md:L934 · `all 16²–64² grids pass, interior fails` -> interval Krawczyk certificate `K(Y)=y₀−C·f(y₀)+(I−C·J(Y))(Y−y₀) ⊆ int(Y)` · HIGH
2 · cartography/PI_IDEAS_LEDGER.md:L613 · `W-I: 280182²+1≡0 mod 5⁸ kills order/Farkas in Z₅` -> tropical Farkas `min_i(λ_i+a_ij)=c_j` (min attained 2×); `(280182−i)(280182+i)` gives `v₅=4+4`, a graded relation · HIGH
3 · cartography/frontier_portals.md:L2185 · `equal scalar diffusion cannot break symmetry` -> matrix diffusion `det(J−qD)=(4q−1)(q−1)<0` on `q∈(1/4,1)` for `J=[[2,1],[−7,−3]]`, `D=diag(1,4)` · HIGH
4 · cartography/frontier_portals.md:L2340 · `817.72 GB/s = 2.30× Peak` -> cache-regime roofline `P(W)=min(P_c, B_L2 if W≤L2 else B_HBM)`; `L2 wall` was a working-set label · HIGH
5 · cartography/UNLOCK_FRONTIER.md:L244 · `L_margin KG-1..3=F` -> `L_ans + lm_head r=8` readout law `66.15%` (`+2.06 pp`, `p=.003`); margin is not the sufficient statistic · HIGH
6 · verification/AUDIT_LOG.md:L4761 · `H7b BLOCK_INVALID_DESIGN: Quat-SU2-Rel secretly Abelian half-freq RoPE` -> faithful frequencies; in `C²`, `[diag(e^{iθ},e^{−iθ}), [[cosφ,−sinφ],[sinφ,cosφ]]]` has `‖·‖_F² = 8 sin²θ sin²φ` · HIGH
7 · cartography/CONVERGENCE_WEAVES.md:L83 · `RTN beats Had.16.3 below p_nnz*∈(0.0625,0.10) 2b / (0.20,0.50) 3b` -> per-tensor phase boundary `argmin(MSE_H, MSE_RTN)` · HIGH
8 · cartography/PI_IDEAS_LEDGER.md:L238 · `V2B2_FAIL_CLOSED (1 mode, 8.91 bpw)` -> support erasure, not an entropy law: `π_ε=(1−ε)π+ε/N ⇒ pass@k ≥ 1−(1−ε/N)^k > 0` · HIGH
9 · cartography/frontier_portals.md:L6226 · `Model Specializer Δ≤0 on TNER BC5CDR (−5.94 pp raw; ~90% background)` -> balanced `Δ_bal=max(0,M_bal(opt)−M_bal(base))`, `M_bal=(TPR+TNR)/2` · HIGH
10 · cartography/UNLOCK_FRONTIER.md:L529 · `raw Δ³ collapses under noise; 0 gain on quadratics` -> filtered jerk; `ker Δ³={1,n,n²}`, noise gain `20σ²`, cubic signal `6c₃` ⇒ SNR≥1 iff `c₃≥√(5/9)·σ` · HIGH

## Remaining 5 resurrections
11 · cartography/PI_IDEAS_LEDGER.md:L979 · `U-2 FALSIFIED by a Pythagorean unit witness` -> parent discriminant `Δ=n⁴(32n²−27m²t²)` + 5-adic `v₅(j)=−2(a+1)` at `j=3·5^a` · MED
12 · cartography/CONVERGENCE_WEAVES.md:L497 · `H14a FALSIFIED_EVEN_WITH_CONTRACTION` -> mixture-stability halting `Δ_t=KL(π_t‖π_{t+1})`; exact Jensen gap `L_Exp-CE=L_DMO+KL(π‖r)` · MED
13 · cartography/PI_IDEAS_LEDGER.md:L1009 · `Erdős #311 record 0.81272134509199892` (655-term product) -> variational stationarity `aF'(a)=F(a)`; Richardson limit as kill gate · MED
14 · cartography/frontier_portals.md:L5698 · `printed Cor. 1.4 fails at b₆(144)=792577≡1 mod 3` -> exact repair `2^{dp−1}=(p+1)^p/2`, then re-derive the family · MED
15 · cartography/PI_IDEAS_LEDGER.md:L254 · `al-Kāshī >2k+2-bit cancellation; sin1° = 18 sexagesimal vs 17 binary64 digits` -> exact algebraic `4s³−3s+sin3°=0`, `sin3°∈Q(√2,√3,√5)`, Sturm isolation in radix 60 · MED

## Confirmed True Bedrocks: 8 (do NOT reopen)
cell-probe `lg lg N` lower bound; Rice; Plancherel; `|F_p^×|=p−1`; Bhat–Bernstein SO(3); Schwartz product of distributions; entropy subadditivity; P≠NP barriers (relativization/natural proofs/algebrization).

## Top cross-corpus blind spot
We treat the first non-invariant scalar as the wall. 10/15 stops here are representation/metric/lift artifacts (T2+T3), and most were logged as terminal verdicts rather than as `SURPRISE` data. Fix: mandatory SOP-25 inversion at the first surprise — name the transformation under which the failed test is not invariant, invert it, re-test there, and only then kill.
