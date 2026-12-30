# Retroactive 4M-Context Holospheric Convergence & Kaizen Recursion Sweep — 2026-12-30

**Author:** SubQ Savant 1.5 (`opencode-go/subq-savant-1.5`) · **Date:** 2026-12-30 · **Scope:** read-only synthesis of the Dec 27–30 wave; no repos modified, no Lean/GPU jobs run, no GitHub writes.

**Evidence convention.** Paths are relative to `$BASE = $HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29` unless prefixed `CART = $HOME/Projects/expedition/cartography` or `SPRINT = $HOME/Projects/expedition/scratch/sprint_dec24`. `N0/N1/N2` follow Law 4: `N0` established/prior, `N1` verified new instance or strict improvement over a dated benchmark, `N2` major/priority-bearing advance. `T1–T4` follow SOP-27: T1 label only, T2 definition/representation-relative, T3 conditional/scoped, T4 certified bedrock or explicit open boundary. `HYPOTHESIS` marks anything not directly proved here.

## 0. Executive action table

| Rank | Priority | Action | Target repo · peer | Hard gate / kill | Evidence anchor |
|---:|---|---|---|---|---|
| 1 | `P0_WORLD_RECORD` | Finish the `-0.864008912617 > -0.867` Hubbard certificate in Lean by splitting `Cert.run` into `Cert.xsh` segments; do not cite it as Lean-certified until complete. | `Foundation-0/physics0` · `opus -> astra` | Pure-`Init` Lean 4.37.1 `lake build` + `leanchecker --fresh` RC=0; peak RSS `<=8 GiB`, `<=300 s`; theorem `>= -867/1000`; 3-mode exact checker; no receipt = no record. | `$BASE/opus09_hubbard_beat_han_867/`; `opus09_hubbard.log:1302`; `opus09b_finish.log:344,570` |
| 2 | `P0_WORLD_RECORD` | Ship `BH(19,15)` nonexistence and order-65 maxdet bound after reconciling concurrent order-65 prior art; independent reimplementation first. | `Foundation-0/math0` (or `quotient-lp-bounds`) · `opus` | Exact integer replay of the complete BH(19,15) certificate and order-65 verification; Lean 4.37.1 terminal obstructions + four zero-axiom theorems; mutation 500/500; prior-art conflict resolved. | `$BASE/cloud_c12_hadamard_maxdet_conference/CLOUD_C12_REPORT.md`; `MATH0_C12_PR_RECEIPT.md` (PR #480) |
| 3 | `P0_WORLD_RECORD` | Promote `SR(13) >= 180` and the 13 `ex(n,C4)` upper bounds; keep only records whose independent benchmark snapshot still holds. | `Foundation-0/math0` · `opus` | Lean `SR13_lower` zero axioms; 3-mode Python 3/3; 14 dual inequalities; re-fetch live benchmarks before external claim. | `$BASE/cloud_c11_ramsey_zarankiewicz_schur/CLOUD_C11_REPORT.md`; `MATH0_C11_PR_RECEIPT.md` (PR #486) |
| 4 | `P0_WORLD_RECORD` | Close U14's missing Lean/priority gap: formalize the 90-T/67-T QCLA certificates and point the already-Lean rank-23 result to `math0#494`. | `Foundation-0/math0` · `opus` | Exact mod-8 phase-polynomial equality in Lean 4.37.1; 3-mode verifier hash `a88c8e85…`; prior-art audit against 131/109/107/135 T rows. | `$BASE/cloud_u14_quantum_tcount/CLOUD_U14_REPORT.md`; `MATH0_U14_PR_RECEIPT.md` (PR #479); `opus_strike06_witt_golay_f4_lean/MATH0_OPUS_S06_PR_RECEIPT.md` |
| 5 | `P0_WORLD_RECORD` | Submit U5's 21 spherical codes in `quotient-lp-bounds`; preserve exact rational unit coordinates and upward-rounded comparison. | `Foundation-0/quotient-lp-bounds` · `opus` | 3-mode stdout hash `9cde147e…`; 85,491 pair checks; 10/10 corruptions rejected; no Lean is currently claimed. | `$BASE/cloud_u5_sphere_packing/CLOUD_U5_REPORT.md`; `QUOTIENT_LP_U5_PR_RECEIPT.md` (PR #46) |
| 6 | `P0_WORLD_RECORD` | Ship U16's 7 ternary code bounds and keep the 4.37.1 axiom disclosure (`Classical.choice` via `omega`). | `Foundation-0/quotient-lp-bounds` · `opus` | 8 exact duals; 7 ordinary-LP witnesses; 25/25 corruptions; 4.37.1 Lean RC=0; code-to-spectrum derivation stated separately. | `$BASE/cloud_u16_coding_finite_geom/CLOUD_U16_REPORT.md`; `QLP_CLOUD_U16_PR_RECEIPT.md` (PR #45) |
| 7 | `P0_WORLD_RECORD` | Ship C09 FMM circuit/support improvements; do not conflate 616 nonzeros with fewer additions on `4x4x4`. | `Foundation-0/math0` · `opus` | 300-addition gate replay; 616-nnz Lean zero-axiom certificate; 1,260/1,260 mutations; state both addition and nnz metrics. | `$BASE/cloud_c09_fmm_rank_oblique_wave2/CLOUD_C09_REPORT.md`; `MATH0_C09_PR_RECEIPT.md` (PR #490) |
| 8 | `P0_WORLD_RECORD` | Ship C13's Swift–Hohenberg pattern and spectral-gap enclosures with Lean arithmetic scope stated honestly (analysis is prose/Python). | `Foundation-0/physics0` · `opus` | 179/179 mutations; 6 Lean arithmetic theorems zero axioms; do not call the analytic PDE proof Lean-formalized. | `$BASE/cloud_c13_nonlinear_pde_spectral_cap/CLOUD_C13_REPORT.md`; `PHYSICS0_C13_PR_RECEIPT.md` (PR #29) |
| 9 | `P0_WORLD_RECORD` | Keep C17 as the architecture/theory authority: typed executor first, wave transport optional; audit Lean `Domain` hypotheses before claiming “zero-axiom wave theorem”. | `Foundation-0/math0`; `weft-loom`/`kernels` · `astra` | Exact 768/768 only conditional on typing; wave-for-RoPE must beat `R` on matched tasks or be rejected; target-path rewiring null. | `$BASE/cloud_c17_avian_sync_graph_coprocessor/CLOUD_C17_REPORT.md`; `PINGPONG_CRITIQUE_C17.md` (PR #488) |
| 10 | `P1_SHIP_NOW` | Port U7's contractive quaternion observer + exact graph co-processor reference into one GPU Stage-1 harness with matched controls. | `Moissanite-Labs/kernels` + `holosphere` · `astra` | 1,536/1,536 on each exact task; observer/scan discrepancy `<=1e-12`; real-text NLL gain over MMA/blind pair; no LLM claim from toy streams. | `$BASE/cloud_u7_nextgen_inference/CLOUD_U7_REPORT.md`; `LOCAL_R4_VERIFY_RECEIPT.md` |
| 11 | `P1_SHIP_NOW` | Extend opus07's Lean scope from the small certificate (`-0.98352`) to the headline `-5521/6250 = -0.88336` using segmented evaluation. | `Foundation-0/physics0` · `opus -> astra` | Full 30-block certificate kernel-evaluated or explicit split theorem; 40/40 mutations; no `-0.88336` claim as Lean-certified until done. | `$BASE/opus07_hubbard_doped_patch_sdp/PHYSICS0_OPUS07_PR_RECEIPT.md`; `lean_receipt.txt` (PR #31) |
| 12 | `P1_SHIP_NOW` | Consolidate opus06 (`math0#494`) and opus08 F4 rank-split certificates; deduplicate `[98,16]`; keep `[[192,12,14]]` as verification, not a new board point. | `Foundation-0/math0` · `opus` | 136 Lean exclusion theorems RC=0; 127 strict rows; separate 119 unconditional / 7 table-dependent / 1 known. | `$BASE/opus_strike06_witt_golay_f4_lean/MATH0_OPUS_S06_PR_RECEIPT.md`; `$BASE/opus08_sub200_qldpc_f4_w188/audit/prB/pkg/README.md`; `audit/prA/pkg/README.md` |
| 13 | `P1_SHIP_NOW` | Fix `weft-loom#89` router/task confound: add an explicit query/type token, balanced tasks, and test typed graph lane against pooled and LR-reset controls. | `Moissanite-Labs/weft-loom` · `gpt-6.3-astra` | Pooled Bayes ceiling 0.500 must be broken; order-sensitive router `>=0.796` oracle; path-targeted rewiring null at chance `0.504–0.506`; no gain at equal budget = kill. | `$BASE/astra3_multilane_spinor_graph_gpu/ASTRA3_MULTILANE_GPU_REPORT.md`; `ASTRA3_PR_RECEIPT.md` (PR #89) |
| 14 | `P1_SHIP_NOW` | Evaluate M2 local student-covariance projection as a deconvolution stage; require >=3 independent source lineages and fix fused custom-LUT decode before claiming v2. | `Moissanite-Labs/kernels` + `holosphere` · `gpt-6.3-astra` | `+2.0 pp` Wiki2K/16K over v1, 0/24 reflected-null wins, 0 B/0 extra FLOPs, 176/176 cold reload; any custom-LUT mismatch kills fused path; 1 lineage = veto. | `SPRINT/gpu_strike20_gauss_seidel_deconv/ASTRA_GPU_STRIKE20_REPORT.md`; `SPRINT/portal_enuminous/INBOUND_DECODE_FIBER_LINEAGE_REPORT.md` |
| 15 | `P1_SHIP_NOW` | Adopt segmented Lean certificate template, `Nat` bitmask reflection, cgroup RSS caps, and strict receipt gate across all Lean studies. | `Foundation-0/*` + `Moissanite-Labs/*` · `opus`/`vibe` | `lake build` + `leanchecker --fresh` receipt present; maxrss and wall recorded; no `leanchecker --help/--version`; `Data.lean` sharding is not a substitute for `Cert.xsh` segmentation. | `$BASE/opus09_hubbard_beat_han_867/lean/Hubbard/Check.lean:268`; `$BASE/qwen4_deletion_covering_bd/lean/LEAN_PROBE_NOTES.md`; `$BASE/opus10_open_quantum_prob6/receipts/` |
| 16 | `P1_SHIP_NOW` | Make harvester fail closed on zero-byte reports; rescue C15 from local `portal_enuminous`; bring Laver (`math0#460`) into the same receipt gate. | `cartography` + `math0` · `vibe`/`subq-savant-1.5` | Non-empty body + hash + PR/receipt required; zero-byte report cannot count as a completed thread; local substitute must be hash-pinned. | `$BASE/cloud_c15_enuminous_cross_pollination/CLOUD_C15_REPORT.md` (0 B); `SPRINT/portal_enuminous/ENUMINOUS_CROSS_POLLINATION_AND_ZOO.md`; `$BASE/door43_laver_inverse_limit/MATH0_DOOR43_LAVER_PR_RECEIPT.md` |
| 17 | `P2_DEEPEN` | Reharvest U2's missing FMM certificate; keep `constantterm/gln` at T4 open boundary until MIT comparator/paranoid receipts resolve. | `math0`; `gln` audit line · `gpt-6.3-astra`/`opus` | U2 needs full verifier and exact matrices; `gln` needs completed comparator and paranoid receipts, and independent semantic audit of custom specs. | `$BASE/cloud_u2_fmm_records/CLOUD_U2_REPORT.md`; `SPRINT/portals_dec29_gln_pnp/ASTRA_ROUND2_GLN_PINGPONG_REPORT.md`; `SOP27_WHY_PEEL_GLN_PORTALS.md` |
| 18 | `ARCHIVE`/control | Retire or gate: global-cosine LR reset as Trap-5 cure, `df_eff`-preserving `lambda'=2lambda+1` as a generalization cure, universal wave-over-RoPE replacement, and phase-constrained observer as default. | all ML repos · `gpt-6.3-astra` | Reopen only as controls; any claim must beat the matched falsification witness at equal budget. | Door 56; ASTRA3 post-hoc; Door 62; Cloud C17 |

---

## Part I — Bare-Operator Atlas & Hidden-Assumption Sieve (`LPI-378`)

### 1.1 Bare-operator atlas (labels stripped)

| Pillar | Bare object / operator | Verbatim formula or definition | Verified result and status | Source |
|---|---|---|---|---|
| Deterministic graph lane | Directed reachability / closed-cut certificate | `R_{t+1} = R_t ∪ N(R_t)`; a negative witness is `S` with `src ∈ S`, `tgt ∉ S`, no edge `S -> S^c` | Exact execution `768/768` conditional on typing; BFS `O(V+E)`; shuffled graph collapses | `$BASE/cloud_c17_avian_sync_graph_coprocessor/CLOUD_C17_REPORT.md`; `$BASE/astra3_multilane_spinor_graph_gpu/ASTRA3_MULTILANE_GPU_REPORT.md` |
| Pooling quotient | Permutation-invariant mean | `P(x) = (1/T) Σ_t x_t`; `P(x)=P(σx)` for all `σ ∈ S_T` | Copy/DAG inputs byte-identical, conflicting labels; measured Bayes ceiling `0.500`; router `0.48515625`; typed-feature oracle `0.796`, trained `0.495/0.478` | `$BASE/astra3_multilane_spinor_graph_gpu/ASTRA3_MULTILANE_GPU_REPORT.md` §§3.3, 4 |
| Capacity / LR | Effective degrees and cosine exposure | `df_eff(D,lambda)=D/(1+lambda)`; `df_eff(2D,lambda')=df_eff(D,lambda) ⇔ lambda'=2lambda+1`; `Phi_g=(eta*/2)(H-(T/pi)sin(pi H/T))`, `Phi_n=2 eta* H/pi` | Identity exact 35/35; generalization not preserved: high-SNR MSE `0.2650/0.2943/0.2871` vs fixed `0.0139/0.0166/0.0202`; exposure `4.13x` closed only `1.70%`, `+0.00177 bpb` | `$BASE/astra3_multilane_spinor_graph_gpu/ASTRA3_MULTILANE_GPU_REPORT.md` §3.1; `$BASE/door56_trap5_cure_rtx3080/DOOR56_TRAP5_CURE_REPORT.md` |
| Zero-shock birth | Paired branch morphism | `F^+(x)=F(x)+B_{phi+}(x)-B_{phi-}(x)`, equal initial branches; `∇_{phi±}L = ±J^T g`; `ΔL = -2η||J^T g||² + O(η²)` | `ΔL_0 = 0`; first step down when `J^T g != 0`; no universal nonzero-gradient guarantee | `$BASE/cloud_u7_nextgen_inference/CLOUD_U7_REPORT.md` §3, Thm 9 |
| Observer / medium | Linear inverse problem and risk identity | `Y=HX+eta`; `W=CS^{-1}`; `R_W/R_I = 1 - ||(I-W)S^{1/2}||_F^2 / tr(P+S-C-C^T)`; scalar inverse wall `q_inv = h²p(1-h)/(1+h)` | Phase observer `+5.40 dB` vs raw INT8 but blind pair beats it `60/60`; INT4 phase fails `0/6`; only `1/4` gates pass | `$BASE/door62_observer_flock_deconv/DOOR62_OBSERVER_FLOCK_REPORT.md`; `MATH0_DOOR62_PR_RECEIPT.md` |
| Contractive quaternion observer | Lifted Kalman / selective forgetting | `v_t=rho_t^2 p_{t-1}+q_t`; `beta_t=v_t/(v_t+r_t)`; `m_t=rho_t(1-beta_t)u_t⊗m_{t-1}+beta_t z_t`; `||h_t - h'_t|| = (prod_j alpha_j) ||h_0 - h'_0||` | Associative affine scan; exact `1536/1536` on each discrete task; synthetic gains vs raw/EMA/positional softmax; LLM untested | `$BASE/cloud_u7_nextgen_inference/CLOUD_U7_REPORT.md` §§1–12 |
| Local-covariance calibration | Oblique projection / M2 bias | `b_t = -Cov(W_t ΔX_t, X_s) G_{X_s}^{-1}`; local target `y=F.linear(x, W_teacher)` rather than teacher support | `+5.606183/+4.169307/+4.476009/+6.031069` pp over v1; `56/56` vs A, `51/56` vs v1; `0 B`, `0` extra FLOPs; 176/176 cold reload | `SPRINT/gpu_strike20_gauss_seidel_deconv/ASTRA_GPU_STRIKE20_REPORT.md`; `SPRINT/gpu_strike19_fisher_lut_deconv/ASTRA_GPU_STRIKE19_REPORT.md` |
| Evidence-lineage gate | Equivalence classes of source graphs | Positive study requires `>=3` qualifying independent study lineages; source roots with shared corpus/tokenizer/split family merge; naive 3 fair signs: `4/8` vs `0/8` clones vs `1/8` independent | LFM3 had 3/3 corpus roots but `1/3` study lineages -> `vetoed_single_lineage`; fused custom-LUT relabeling residual `207/64` vs oracle | `SPRINT/portal_enuminous/INBOUND_DECODE_FIBER_LINEAGE_REPORT.md` |
| Hubbard model | Infinite-lattice fermionic SOS bound | `h = E_1 + Σ_k D_k (L_k·O)†(L_k·O) + Σ_j x_j [G_j,X_j] + μ(n_↑−n/2) + R` ⇒ `e >= E_1 − Σ|R_a|`; `ω([H,X])=0`, `ω([S^+,X])=0` | opus07: `-5521/6250=-0.88336` (checker `-0.883358888161664`); opus09: `-0.864008912617` > `-0.867` by `+0.002991087383`; Lean kernel cert pending for opus09 | `$BASE/opus07_hubbard_doped_patch_sdp/OPUS07_HUBBARD_DOPED_REPORT.md`; `$BASE/opus09_hubbard_beat_han_867/opus09_hubbard.log:1302` |
| Code bounds | MacWilliams / Farkas cone certificate | q-ary Krawtchouk `K_j(x)=Σ_i (-1)^i(q-1)^{j-i}C(x,i)C(n-x,j-i)`; dual `y>=0, A^T y>=0, c^T y<0`; ternary `Q(c)=wt(c) mod 3` | U16: 7 N1 candidates; 8 duals; 7 ordinary-LP feasible witnesses; 25/25 corruptions; opus08: 127 strict improvements in 3,490 cells; [98,16] `61->60` unconditional | `$BASE/cloud_u16_coding_finite_geom/CLOUD_U16_REPORT.md`; `$BASE/opus08_sub200_qldpc_f4_w188/audit/prB/pkg/README.md` |
| F4 Hermitian rank split | Rank trichotomy of `B|_C` | `m=0`: all even; `m=1`: `#odd=3M/4`, `#even=M/4−1`; `m>=2`: `#odd,#nonzero-even <= 5M/8` | 3,490 swept cells, 127 strict improvements (119 unconditional, 7 table-dependent, 1 already known); 136 Lean exclusion theorems; `[[192,12,14]]` over `SmallGroup(96,17)` verified, `kd²/n=49/4=12.25` but not a new point | `$BASE/opus08_sub200_qldpc_f4_w188/audit/prB/pkg/README.md`; `audit/prA/pkg/README.md` |
| Nice error basis | Projective unitary error basis and monomialization | `G=(F2²⋊C3)×(F5²⋊C3)`, `|G|=900`, `d=30`; `U_((u,i),(v,j))=(W_u S^i)⊗(W_v M^j)⊗(X^i Z^j)`; monomial ⇒ subgroup of order `d` with trivial cocycle | `G` has no subgroup of order `30`; 810,000 orthogonality pairs; 32,976 triples (29,376 order-4 + 3,600 order-25 witnesses); pure-`Init` Lean build 23s, checker 57s; upstream had `sorry` | `$BASE/opus10_open_quantum_prob6/OPUS10_OPEN_QUANTUM_PROB6_REPORT.md`; `receipts/lake_build.txt`; `receipts/leanchecker_fresh.txt` |
| Matroidal KST | Finite-field polynomial set | `A_m={(x,y,x^3+xy^2+y^3)} ⊂ F2^{3m}`, `|A_m|=2^{2m}`; no faithful `Vec_2[K_{3,5}]` when `gcd(m,6)=1` | Lean 30 theorems pure Init; `K_{3,4}` sharp at `m=5,7`; `m=4` has faithful `K_{3,9}`; `m=3` distinct max 8 but faithful max 4 | `$BASE/qwen4_matroidal_kst_f2/MATH0_KST_F2_PR_RECEIPT.md`; `README_draft.md` (math0#495) |
| Deletion covering | Cyclic binary word period and single-deletion cover | `CoversByDeletion(w,p,n) := ∀ y : Fin(2^{n-1}), ∃ a< p, d<n, deleteBit(cyclicWindow(w,p,a,n),d)=y` | `M(2..7)=2,2,6,10,16,24`; `35 <= M(8) <= 44`; product/VT and local-statistic obstructions; Lean bitmask proof claimed in README | `$BASE/qwen4_deletion_covering_bd/README_draft.md`; `MATH_NOTES.md`; `lean_clean/DeletionCovering.lean` |
| Symmetric tensor rank / T-count | Symmetric cubic form over `F2`; phase polynomial mod 8 | `T(a,b,c)=⊕_{w∈V} w_a w_b w_c`, `V = {87,175,...,1023}`; phase rule `l_v(x)=Σ v_i x_i - 2Σ v_i v_j x_i x_j + 4Σ v_i v_j v_k x_i x_j x_k mod 8` | `srank_F2(T)=23`, ancilla-free T-depth 3; QCLA `qcla_adder_10: 131->90 T`, `qcla_com_7: 91->67 T`, zero extra qubits; opus06 Lean 113 theorems pure Init | `$BASE/cloud_u14_quantum_tcount/CLOUD_U14_REPORT.md`; `$BASE/opus_strike06_witt_golay_f4_lean/MATH0_OPUS_S06_PR_RECEIPT.md` |
| Continuum near-horizon | Extremal exponent law | `A_min = A_- exp((2/3)√(c1/Ec)(1+κ ε+O(ε²)))`, `ε=√(c1/Ec)`, `κ≈+1.2`; boundary `E_c >= 4c1`; `12–16x` spin-dominated residual at `E_c=1e7` | Leading perfect square `(x-3√(Ec c1))²/(9 Ec x)`; error `O(ε)` relative in log; PR #106 R4 hash `847f125b…`; analytic derivation, not full Lean | `$BASE/vibe_continuum102_amin_pingpong/CONTINUUM102_AMIN_PINGPONG_RECEIPT.md` |
| Laver inverse limit | Left-distributive 2-adic monoid and second-order arithmetic | `p⋆q=-(a*b) mod 2^m`; `P(z)` row period; `P(z)∈{P(r),2P(r)}` for `z=2^m+r`; composition `T_{T_z(w)}(u)=T_z(T_w(u))` | 78,536,544,840 LD triples; row-1 period 16 for widths 9–32; min variables `1,2,4,4,3`; 159 Lean theorems, build + fresh checker RC=0 (math0#460), though the original report header still says `uncompiled_source` | `$BASE/door43_laver_inverse_limit/DOOR43_LAVER_INVERSE_LIMIT_REPORT.md`; `MATH0_DOOR43_LAVER_PR_RECEIPT.md` |
| `constantterm/gln` | Combinatorial crossing obstruction -> modular `World L` -> Weil positivity | `Seed.claim := ¬ CrossingBuilt`; `crossing(2^k) ∉ nearSpan_Q(2^{-Ck}) F` for `<=2^{δk}` thin squares; `R_z=z(I-(1-z)M)^{-1}` with `R=lim_{z↓0}R_z` | MIT page at snapshot: 4/8 checks pass; `comparator` and `Lean paranoid` running; no independent replay here. `SOP27` corrected worker claim `z→1` to `z↓0` and retracted the Sutherland attribution. Correctness of the RH spine remains T4 open boundary. | `SPRINT/portals_dec29_gln_pnp/ASTRA_ROUND2_GLN_PINGPONG_REPORT.md`; `SOP27_WHY_PEEL_GLN_PORTALS.md`; `FALSE_BEDROCK_PEEL_GLN_ROUND2_ASTRA.md` |
| `enuminous` Zoo | Typed claim tuple and provenance graph | `C=(I,S,A,D,O,M,E,P,V)`; 8 MZAR gates; 46 animals; limiter `d>=4/5,u<=1/10`, veto on FAIL/cycle | 197 public repos, 197-type audit; #1 target LFM3 v2; source-aware lineage gate vetoes LFM3 v2 at `1/3` study lineages despite 3 corpus roots; local report exists while Cloud C15 is 0 bytes | `SPRINT/portal_enuminous/ENUMINOUS_PORTFOLIO_MAP.md`; `ENUMINOUS_CROSS_POLLINATION_AND_ZOO.md`; `INBOUND_DECODE_FIBER_LINEAGE_REPORT.md` |

**Atlas notes and explicit gaps.**
- The Kagome strike is **not a completed result**: `$BASE/opus11_kagome_heisenberg_sos/` contains search logs, `cert_star12.json.gz`, `verify_opus11_exact.py`, and `lean/KagomeHeisenberg.lean` (33,087 B), but no `OPUS11_KAGOME_HEISENBERG_REPORT.md` and no R4/Lean receipt in the snapshot. It is therefore excluded from all claims here; it is a high-value next run, not evidence.
- The duplicate `astra3_spinorflow_multilane_graph_gpu/` directory carries the same 20,106-byte `ASTRA3_MULTILANE_GPU_REPORT.md` as `astra3_multilane_spinor_graph_gpu/`; canonical citations use the latter.
- opus09's Python search-side exact value is `-0.864008912617`, while the regenerated Lean data's own exact reconstruction print is `-0.8640090251469645`; both are strictly above `-0.867`, but the `1.125e-7` difference is a rounding/representation difference and must be reconciled before a final theorem statement.
- `qwen4_deletion_covering_bd/README_draft.md` states Lean build/leanchecker success; no standalone `R4.txt`/`lake build` log is present in that directory in this snapshot. Treat the claim as report-level until a fresh-clone receipt is archived.

### 1.2 The hidden-assumption sieve (T1–T4 false-bedrock test)

#### HA-1 — “Permutation-invariant pooling preserves what the task asks for.”
- **Bare assumption:** `P(x) = (1/T) Σ x_t` is an adequate router/representation because the underlying task is “about the graph”.
- **Exact counterexample:** In `astra3_multilane_spinor_graph_gpu/ASTRA3_MULTILANE_GPU_REPORT.md` §3.3, `copy` and `DAG` inputs have `x_max_abs_diff = 0.0` while labels are class 0 vs class 3; `x.mean(dim=1)` has max abs difference `0.0` between clean and scrambled. The measured Bayes ceiling of the pooled features is `0.500`; the router scores `0.48515625` (reproduced `0.484765625`). Order-sensitive features raise the oracle ceiling to `0.796`, but the tested linear-tanh probe only reaches `0.495` (200 steps) and `0.478` (2,000 steps). The `reach` task's scrambled null is vacuous because `P(label=1)=0.000–0.027`, majority rate `0.973–1.000`; path-targeted rewiring drops balanced agreement to `0.504–0.506`.
- **Why-peel:** The map `x -> P(x)` is a quotient. The collision pair `(x, σx)` has identical image but different labels. This is the SOP-27 Type-II target-splitting collision; no amount of router capacity can recover the lost position/type information.
- **T1–T4 classification:** The original claim is **T1/T2 false** (pooling is not sufficient); the collision pair and ceiling are **T4** measured facts. The fix is not “larger router” but an order-sensitive/typed input and a deterministic graph lane.

#### HA-2 — “Preserving `df_eff` across width doubling preserves generalization.”
- **Exact identity:** `df_eff(D,lambda)=D/(1+lambda)`. Width `D -> 2D` preserves it iff `lambda' = 2lambda + 1` (exact in `Fraction`, 35/35 pairs; empirical hat-matrix trace agrees to `0.1`). But in ASTRA3 post-hoc Part A, high-SNR mean test MSE at width 512/960/1920 is `0.2650/0.2943/0.2871` under `exact_affine`, versus `0.0176/0.0205/0.0234` under naive `2lambda` and `0.0139/0.0166/0.0202` under fixed `0.04`. At low SNR and width 1920, exact affine wins (`1.453` vs `1.740` naive vs `1.798` fixed).
- **Why-peel:** `df_eff` controls variance/overfitting, not the shrinkage bias introduced by `lambda'=2lambda+1`. The optimization objective (generalization MSE) is not monotone in the effective-dimension constraint. Shuffled-label nulls show no positive skill, with minimum `R² = -0.96` at `D=1920`, fixed.
- **T1–T4:** **T4 falsification** of the universal cure; the identity itself is **T4 true**, and the claim “preserve `df_eff` = preserve generalization” is false at high SNR. The SNR-conditional statement is **T3**.

#### HA-3 — “Global cosine tail starvation is the dominant Trap-5 bottleneck; a Differential-LR reset cures it.”
- **Exact operators:** `Phi_g = (eta*/2)(H - (T/pi) sin(pi H/T))`, cubic in small remaining horizon `H`; `Phi_n = 2 eta* H/pi`, linear; half-way ratio `4/(pi-2) ≈ 3.50–3.51`.
- **Measured counterexample:** `door56_trap5_cure_rtx3080/DOOR56_TRAP5_CURE_REPORT.md` reports 57 sealed runs, `4.13x` final-cohort exposure, mean improvement only `0.00177 bpb` over global cosine, and `1.70%` gap closure; Arm 3 loses to scratch on every seed and loses to Arm 2 on seed 101. `KG-2`, `KG-3`, `KG-4` are KILL. Both `+4`-head schedules reach `100.000%` L32, while `+2` reaches `2.4–2.5%`.
- **Why-peel:** Exposure is a scalar proxy. The binding issue is representational/architectural and control of old vs new parameters, not “give newborn weights more learning rate”. The same shape appears in ASTRA3: typed-feature oracle `0.796` but trained probe `0.478–0.495`, showing the bottleneck is task/architecture structure, not just capacity.
- **T1–T4:** **T4** for the falsification; **T2/T3** for the exposure formula (valid for the stated cosine model only). The paired zero-shock morphism `F^+ = F + B+ − B−` has **T4** pointwise `ΔL_0=0` and first-step descent under `J^T g != 0` (Cloud U7 Thm 9), but does not by itself guarantee useful generalization.

#### HA-4 — “Counting independent corpus roots equals counting independent study lineages.”
- **Bare assumption:** Three evaluation roots = three independent evidence groups.
- **Exact counterexample:** `SPRINT/portal_enuminous/INBOUND_DECODE_FIBER_LINEAGE_REPORT.md` finds LFM3 v2 has **3/3 qualifying corpus roots** (WikiText-2 raw, GSM8K main, ARC-Challenge) but **1/3 study lineages** because `wiki` and `long` are disjoint windows of the same pinned token stream; the study-level gate vetoes as `vetoed_single_lineage`. For three fair signs, naive split counting accepts `4/8`; the clone-aware gate accepts `0/8`; independent roots accept `1/8`. Dory has the same 3 roots / 1 study lineage. The same audit finds a fused custom-LUT relabeling defect: residual `207/64` for a single basis input while CPU forward/oracle agrees (`-207/128`), and Gaussian midpoint ties break complementation in `63/64` codes (`10647/2048` max residual).
- **Why-peel:** The provenance graph's equivalence relation must merge on corpus/tokenizer/split family, not just on root IDs. This is a typed quotient, not a count of files.
- **T1–T4:** **T4** exact evidence; the old “3 roots = 3 lineages” assumption is false.

#### HA-5 — “A phase-constrained scientific deconvolution receiver beats a blind/equal-storage adapter; stronger regularization is the next lever.”
- **Exact operators:** `y=H x+eta`, optimal linear `W=C S^{-1}`, and the risk identity above. For scalar inverse `h`, inversion loses to passive above `q_inv = h²p(1-h)/(1+h)`; for the EMA inverse the corresponding wall is `q_EMA = h(1-h)²p/(1+h)` (distinct operators; do not mix them).
- **Measured counterexample:** Door62 reports 1/4 preregistered gates pass. The phase-constrained observer gains `+5.40 dB` over raw INT8, yet an equal-size blind complex pair adapter beats it on **60/60** paired trials; all six INT4 cells fail the phase gate. M2 local student-covariance calibration instead gains `+5.606183/+4.169307/+4.476009/+6.031069` pp over v1 at `0 B`/`0` extra FLOPs (`56/56` vs A, `51/56` vs v1).
- **Why-peel:** A strong prior is not a guarantee of lower MSE; the optimal linear receiver is defined by the covariance `C S^{-1}`, and a wrong phase prior is strictly dominated by learning the pair. The measured risk identity makes the gap exact.
- **T1–T4:** The risk identity and SNR walls are **T4**; the claim that phase-constrained observers universally dominate is **T4 falsified**; local-covariance M2 is **T4** on the tested splits (NOT yet cross-architecture).

#### HA-6 — “Cluster-local/patch bounds approximate the thermodynamic limit; Ward identities are optional.”
- **Bare assumption:** An 8-site twisted torus ceiling or a finite-cluster SOS is a valid stand-in for the infinite lattice, and local density matrices suffice without Ward identities.
- **Exact counterexample:** opus07's report explicitly corrects the brief: `-0.84950807` is an **obstruction** on the old five/six-site supports, not a certified baseline. The certified Door 80 bound was `-1.0724884625`; the new translation-invariant infinite-lattice SOS with `ω([H,X])=0`, `ω([S^+,X])=0`, 4,257 linear identities, and full rounding charge gives `-0.883358888161664` (`-5521/6250`). Opus09 increases the operator set (80 D4 orbits, 688 block dimensions, 909 Ward identities) and obtains `-0.864008912617`, beating Han's float `K=7` `-0.867` by `0.002991087383`; the Lean data reconstruction prints `-0.8640090251469645`. The full Lean kernel check is **not yet certified** (see Part IV).
- **Why-peel:** Translation invariance plus exact Ward identities and a _single_ infinite-volume limit supplies a different proof object than a small cluster. The support embedding step is exactly what fails in the old ceiling. The Kagome analogue (`opus11`) is not finished and cannot be claimed.
- **T1–T4:** The old patch-ceiling identification is **T2 false** (it is a method ceiling, not the target); the infinite-lattice SOS implication is **T4** conditional on the theorem/Lean certificate; opus09 Lean remains open.

#### HA-7 — “The monomiality obstruction is a cocycle/transitivity problem after assuming subgroups exist.”
- **Exact operator/theorem:** `nice_monomial_implies_trivial_cocycle_subgroup`: if a nice error basis of dimension `d` is monomial, then there is a subgroup `H` of the index group of order `d` and a trivial restricted cocycle; the proof uses Bessel plus the pigeonhole fact that row-1 supports have size `d`. Therefore a group with **no subgroup of order `d`** cannot carry a monomial nice error basis. For `G=(F2²⋊C3)×(F5²⋊C3)` of order `900`, `d=30`, `no_subgroup_order_30` holds; 32,976 triples of orders `(2,5,3)` yield an order-4 or order-25 subgroup witness (`29,376` and `3,600` cases). The upstream proof had both main theorems as `sorry`.
- **Why-peel:** One can bypass the entire transitivity/orbit–stabilizer/cocycle classification: subgroup nonexistence is a strictly simpler obstruction. The hidden assumption is that the hard part is the cocycle; in fact the group-theoretic existence condition already fails.
- **T1–T4:** **T4** for the theorem and finite group facts; `N0` for the mathematics (Klappenecker–Rötteler 2003/2005) and `N1` only for the machine-checked formalization (priority unconfirmed).

#### HA-8 — “Ordinary Delsarte LP or a single code-bound relaxation captures the true exclusion; extra algebraic constraints are cosmetic.”
- **Exact counterexample:** U16 reports explicit fractional primal witnesses satisfying the ordinary Delsarte LP for every one of its 7 ternary exclusions; without the mod-3 quadratic constraints, LP alone cannot exclude them. With `Q(c)=wt(c) mod 3` and the line/3D lemmas (`N_r <= 2M/3`, `N_r <= 4M/9`, `N_* <= 7M/9`), exact Farkas vectors close `d_3(192,8)<=123`, `d_3(193,8)<=124`, `d_3(232,8)<=150`, `d_3(233,8)<=151`, `d_3(241,8)<=156`, `d_3(242,8)<=157`, `d_3(241,9)<=154`. Independently, F4 Hermitian-rank splitting `m=0,1,>=2` closes 3,490 cells with 127 strict improvements and makes `[98,16]` `61->60` unconditional.
- **Why-peel:** The LP image is a relaxation; a point in the relaxation need not lift to a code (a ghost fiber). The extra invariant `Q(c)` cuts the ghost fiber.
- **T1–T4:** **T4** that ordinary Delsarte LP alone is insufficient; U16's Lean was originally checked on Lean 4.33.0 and later recompiled on 4.37.1 in the PR receipt (with `Classical.choice` from `omega`), so copying the earlier axiom line is **T1/T2 stale**.

#### HA-9: “A learned sequence/wave/softmax layer can replace exact graph computation, and fixed-size state suffices for exact queries.”
- **Exact operators/results:** C17 proves `Theta(n)` rounds for exact cyclic wave averaging vs `Theta(n²)` for diffusion (`n=257`: `256` vs `30,818` rounds to 1% error), a RoPE torus pigeonhole obstruction to any length-uniform predecessor margin, exact executor `768/768` (conditional on correct typing), and `60/60` fault rejections. The neural wave arm lost on pooled reachability, S5 and DAG; replacing RoPE and adding wave readout together lost `20/768` reachability answers relative to RoPE alone. Cloud U7 Theorem 5 proves no fixed finite ordered triangular tracker can recognize the `S_5` identity language; Theorem 8 shows `Omega(m)` bits for exact one-pass reachability.
- **Why-peel:** Exact discrete queries are a function of parsed graph/state, not a smooth statistic. The sharp theorem says a bounded dense layer's accuracy at fixed margin is `<=1/m`; exact bits or executable paths are required when margins must be zero-error.
- **T1–T4:** **T4** for the listed finite/algebraic results; the claim “wave/RoPE replacement is universally better” is **T4 false**; the ML experiments are small-scale evidence, not LLM scaling proof.

#### HA-10 — “A proxy metric's monotone improvement implies the target improves.”
- **Exact witnesses:** `df_eff` vs MSE (HA-2); T-count vs Clifford+T volume (e.g. `qcla_adder_10` T-only comparison reverses under Clifford+T in `NEON_RECURSIVE_WHYPEEL_BEDROCK.md`); `bpb` vs prefix recall (CrystalSpinor Stage-2B `-0.9888 bpb` but `5.99%` prefix recall in `NEON_RECURSIVE_WHYPEEL_BEDROCK.md`); static distance vs circuit distance (`[[144,18,10]]` vs Gross in `META10`); nnz vs addition count in C09 (`616` nnz vs Meta-04 `310` additions). 
- **Why-peel:** The proxy map is many-to-one; a Pareto reversal gives two objects with reversed order. The minimal missing invariant must be added to the optimization objective or the claim must be scoped.
- **T1–T4:** **T4** as a general warning; any specific proxy claim must be re-tagged.

### 1.3 T1–T4 summary and what is actually bedrock

| Claim group | Original hidden claim | Minimal exact witness | T-class after sieve | Action |
|---|---|---|---|---|
| ML pooling/router | mean-pool preserves task | `P(x)=P(σx)`; copy/DAG conflict; Bayes `0.500`; reach saturation | original T1/T2 false; facts T4 | Add order/type token + graph lane; fix task generator |
| Width/generalization | `df_eff` inv. ⇒ generalization inv. | high-SNR MSE `~20x` worse at exact `lambda'=2lambda+1` | original T2/T4 false; identity T4 | Remove as a cure; use only as variance control |
| Trap-5 / LR | LR reset cures late heads | `4.13x` exposure -> `1.70%` closure; `+4` heads both 100% L32 | original T2 false; measured T4 | Gate LR controls; do not reschedule blindly |
| Lineage | 3 corpus roots = 3 lineages | 3 roots, 1 study lineage; `4/8 -> 0/8` clone-aware | original T2 false; T4 | Merge provenance by corpus/tokenizer/split family |
| Observer | phase-constrained receiver universally best | blind pair wins `60/60`; INT4 phase `0/6` | universal T2 false; risk identity T4 | Make blind pair / M2 mandatory controls |
| Hubbard/Kagome | small patch ceiling ≈ thermodynamic limit | 8-site ceiling `-0.84950807`; infinite-lattice `-0.88336` | old T2 false; SOS T4 conditional | Keep Ward identities; finish segmented Lean; Kagome WIP |
| Nice error basis | cocycle classification is the bottleneck | no subgroup of order 30 in `|G|=900`; 32,976 witnesses | T4 | Ship pure-Init formalization; cite prior math N0 |
| Delsarte/codes | ordinary LP suffices | 7 ordinary LP primal witnesses; F4 rank split | old T2 false; dual facts T4 | Add mod-3/rank constraints; port to 4.37.1 |
| Graph vs dense | wave/softmax replaces exact graph | wave lost 20/768; exact 768/768; `S5` no finite tracker | T4 for theorem; ML T3 | Typed executor first; wave optional |
| Proxy | scalar proxy = target | `df_eff`/T-count/bpb/nnz reversals | T4 warning | Joint objectives and matched controls |

---

## Part II — Top 6 Non-Obvious Cross-Pillar Braids (`A × B`, SOP-22b)

For each braid: (i) exact bare operator/formula; (ii) explicit Law-5 type check; (iii) failure-mode cancellation/value multiplier; (iv) falsifiable Stage-1 experiment with matched null and kill gate; (v) exact target repo and peer. Braids 1–3 are ML/inference/architecture; braids 4–6 are mathematics/physics/quantum-information/formal verification.

### Braid 1 (ML / inference architecture): Typed graph highway × order-sensitive query token × paired zero-shock birth

**Exact bare operators.**
- Exact graph lane: `R_{t+1}=R_t ∪ N(R_t)` with positive path witness or closed cut `S` (`src∈S, tgt∉S, ∂⁺S=∅`), cost `O(V+E)`.
- Learned router: pooled map `P(x)=(1/T)Σ_t x_t`; typed map `Phi(x)=[P(x); x_1; x_T; activity(slots)]`; exact graph output is a discrete token `y_graph`.
- Zero-shock growth: `F^+(x)=F(x)+B_{φ+}(x)-B_{φ-}(x)`, `ΔL_0=0`; first-step gradients `±J^T g`; loss change `ΔL=-2η||J^T g||^2+O(η^2)`.
- Flawed alternatives that must be controls: `lambda'=2lambda+1` (Section 1.2 HA-2); global-cosine newborn LR reset (HA-3).

**Law-5 check.** The graph lane is a deterministic finite-state transition from a parsed graph to a discrete symbol/path or closed cut; the route is a typed function from a validated parse to an exact answer. `B+−B−` is a pointwise identity on the output function, with a claimed zero-change at initialization. Nothing here identifies a continuous wave with a graph, or a scalar loss with a graph fact; the typed handoff is the exact point of the braid.

**Failure-mode cancellation and value multiplier.**
- Cancels the permutation-pooling collision: pooled router is capped at `0.500` on the copy/DAG collision; an explicit query/type token is required to raise the oracle to `0.796`, and the exact graph lane supplies the correct answer without relying on the router to encode graph structure.
- Cancels the “more capacity/LR” trap: ASTRA3 shows `+4` heads no longer depend on LR tail (both +4 schedules 100% at L32), while +2 heads fail even with fresh LR; therefore capacity must be added as an exact lane with `ΔL_0=0`, not by rescaling `df_eff` or resetting the cosine tail.
- Value: exact graph answers are `1.0` at L=20/40/80 on DAG/S5/S4×Z2 while neural cores decay to `0.000–0.03` at L40/80 (`astra3_multilane_spinor_graph_gpu/ASTRA3_MULTILANE_GPU_REPORT.md` §2). C17 independently reports exact executor `768/768` while shuffled graph falls to `13–468/768`; the wave arm lost on reachability (`510` vs `530` for RoPE). This is a multiplicative correctness gain on the typed subset, not a claim of general LLM speedup.

**Stage-1 experiment, null, kill gate.**
1. In `Moissanite-Labs/weft-loom`, build a balanced 6-class task suite with explicit query/type tokens; ensure no two inputs with different labels are byte-identical. Measure pooled, typed-feature, and typed-feature+exact-lane routers at equal parameters and steps.
2. Matched nulls: path-targeted edge rewiring (must destroy positives; use the ASTRA3 construction with balanced labels) and label permutation; also an order-scrambled graph.
3. Kill if pooled ceiling is not broken (`<=0.500`), if the typed probe fails `>=0.70` actual held-out accuracy (oracle upper bound `0.796`), if the exact lane accepts a stale graph (`>0`), or if end-to-end gain vanishes at equal measured wall time/parameters. If a wave readout is added, require it to beat the exact-graph+R baseline on at least 2 of 3 seeds; otherwise keep exact executor only.
- **Target repo:** `Moissanite-Labs/weft-loom` (study; `kernels` for the fused path). **Peer:** `gpt-6.3-astra` (with `claude-opus-5-6` auditing the exact graph theorem / Lean soundness).

### Braid 2 (ML / inference): Graph-fixed observer deconvolution × local student covariance (M2) × source-aware lineage gate

**Exact bare operators.**
- Observation model: `Y = H X + eta`; linear optimal receiver `W=C S^{-1}`; exact risk reduction `R_W/R_I = 1 - ||(I-W)S^{1/2}||_F^2 / tr(P+S-C-C^T)`. Scalar inverse wall: `q_inv = h² p(1-h)/(1+h)`. EMA-inverse wall (different operator): `q_EMA = h(1-h)² p/(1+h)`.
- Contractive quaternion observer: `v_t=rho_t² p_{t-1}+q_t`, `beta_t=v_t/(v_t+r_t)`, `p_t=(1-beta_t)v_t`, `m_t=rho_t(1-beta_t)u_t⊗m_{t-1}+beta_t z_t`; mismatch contraction `||h_t−\tilde h_t||=prod_j alpha_j ||h_0−\tilde h_0||`.
- M2 local student covariance: `b_t = -Cov(W_t ΔX_t, X_s) G_{X_s}^{-1}`; fit local target `y=F.linear(x, W_teacher)` on student activations.
- Lineage gate: build equivalence classes on source roots joined when corpus, tokenizer, or split family are shared; require `>=3` qualifying study lineages; a single lineage vetoes. Exact null counts for three fair signs: naïve `4/8`, clone-aware `0/8`, independent roots `1/8`.

**Law-5 check.** All four are typed maps on finite-dimensional random vectors: a conditional expectation/projection (`W=C S^{-1}`), a deterministic state update with a norm identity, a local regression coefficient, and an equivalence relation on provenance. No “noise” or “lineage” metaphor is transferred without the corresponding covariance or graph.

**Failure-mode cancellation and value multiplier.**
- Cancels the false assumption that a phase-constrained physical prior beats an equal-storage learned receiver: Door 62 gives `+5.40 dB` vs raw INT8 but blind pair wins `60/60`; INT4 phase fails `0/6`.
- Cancels the false assumption that 3 corpus roots are 3 lineages: LFM3 v2 has 3/3 roots but `1/3` study lineages and is vetoed; this prevents a false “3 independent evidences” promotion.
- Cancels the custom-LUT fused-decode defect: CPU/oracle matches, but relabeling the LUT breaks fused runtime (`207/64` residual on the basis input), so the fused fast path must be gated by an exact relabel test.
- Value: M2 gives `+5.606183/+4.169307/+4.476009/+6.031069` pp over v1 at `0 B`/`0` extra FLOPs, `56/56` vs A, `51/56` vs v1, `176/176` cold reload; observer/scan integration gives exact discrete tasks plus `<1e-12` scan discrepancy in U7.

**Stage-1 experiment, null, kill gate.**
1. On frozen LFM3 (48/8/8 windows) compare: raw, EMA, blind-pair adapter, phase observer, M2, observer+M2, and an oracle-only frame. Report forward KL, NLL/PPL, reflection ratio, and wall time. Add a fused custom-LUT relabel test and exact bitwise CPU-vs-fused comparison.
2. Matched nulls: reflected/shuffled scales, reversed reliability metadata, path-targeted graph rewiring; lineage permutation/duplicate-root null.
3. Kill if any fused custom-LUT relabel mismatch; if `M2` or observer fails to deliver at least `+2.0 pp` Wiki2K/16K over the best equal-storage control at `0` extra FLOPs; if reflected null wins `>0/24`; if a study has fewer than 3 independent study lineages; if cold-reload logit difference is nonzero. Report negative results even if observer loses to blind pair.
- **Target repo:** `Moissanite-Labs/kernels` (LFM3/Dory deconvolution follow-on) and `Moissanite-Labs/holosphere` (observer state). **Peer:** `gpt-6.3-astra` on RTX 3080; `claude-opus-5-6` audits the covariance/observer theorem and lineage gate.

### Braid 3 (ML / systems): Zero-shock paired capacity expansion × exact graph lane × `enuminous` RSI/Zoo applicability gate

**Exact bare operators.**
- Trap-5 exposure: `Phi_g=(eta*/2)(H-(T/pi)sin(pi H/T))` (cubic in small `H`) vs `Phi_n=2 eta* H/pi` (linear). Measured: `4.13x` exposure, `+0.00177 bpb`, `1.70%` gap closure; `KG-2/3/4` KILL.
- `df_eff = D/(1+lambda)`; exact invariance `lambda'=2lambda+1`; high-SNR MSE falsification `0.2650/0.2943/0.2871` vs `0.0139/0.0166/0.0202`.
- Paired zero-shock morphism: `F^+=F+B_{phi+}-B_{phi-}`, `ΔL_0=0`; first-step feedback `±J^T g`.
- `enuminous` RSI/Zoo bare operators: typed finite decision map returning a label or abstention; one-coordinate mutation plus budget-matched random proposals; freeze then paired held-out scoring; provenance DAG with applicability/veto; `KEEP_H64_FOR_SPHEREMAP` measured `99.31%` of held-out KL drop (`4.80x`, `0.02639 -> 0.00550` nats, `96/96` wins, `0.29%` GEMM FLOPs).

**Law-5 check.** `F^+` is a literal function identity in any ring/model state; the RSI map is a finite algorithm over typed rule parameters; the Zoo gate is a predicate over a claim tuple and its provenance graph. The braid does not claim RSI “learns” by matching words; it uses the exact transition-selection test and matched budget stated in `ENUMINOUS_CROSS_POLLINATION_AND_ZOO.md`.

**Failure-mode cancellation and value multiplier.**
- Cancels the need to choose an upfront width: start compact, preserve old outputs at birth, and add a branch only when an exact lane or measured residual gives a positive-gradient reason. Avoids both the cubic global-cosine starvation and the high-SNR `df_eff` shrinkage trap.
- Cancels probabilistic-core bloat: route exact graph/structured queries to the discrete lane (Braid 1), so capacity is not wasted approximating a finite permutation/reachability computation.
- Value: `ΔL_0=0` exactly; the first update has a descent certificate when `J^T g != 0`; exact graph answers avoid the `0.000–0.03` neural decay at L40/80; `KEEP_H64` gives a concrete zero-FLOP architectural lever if its pre-registered gates are passed. Honest boundary: Blueprint E was `DO_NOT_PROMOTE` (gates 1/3/5 FAIL; greedy accuracy `38.89% -> 26.67%`), so RSI/Zoo is an audit/selection tool here, not a proven model-release method.

**Stage-1 experiment, null, kill gate.**
1. Freeze a small LFM3/Gemma/Dory backbone with a zero-shock paired branch that adds an exact graph lane and/or a 64-dim fixed block transform; compare static, single global cosine, LR reset, `df_eff`-preserving `lambda'`, and paired birth with/without new-LR. Keep all old outputs bit-identical at birth.
2. Matched nulls: shuffled branch initialization, reversed birth order, zero-outgoing (dead) branch, equal-budget static width. Measure held-out NLL/KL, calibration, exact graph accuracy, wall time, peak memory, and number of independent study lineages.
3. Kill if `|ΔL_0| > 1e-5` on any birth, if the new branch has zero gradient at the first step when `J^T g != 0`, if the paired branch does not beat the best static/LR control at equal measured wall time on at least 2 of 3 seeds, or if fewer than 3 independent study lineages exist. Do not promote on `bpb` alone: require exact answer accuracy and matched KL/PPL.
- **Target repo:** `Moissanite-Labs/kernels` + `weft-loom` + `holosphere`. **Peer:** `gpt-6.3-astra` (GPU/implementation) with `claude-opus-5-6` on exact morphism/Lean invariants.

### Braid 4 (Mathematics / QEC / many-body physics): Unified exact Farkas/LDLᵀ certificate compiler across code bounds and Hubbard/Kagome SOS

**Exact bare operators.**
- Coding: weight enumerator `A_x`, q-ary Krawtchouk `K_j(x)=Σ_i (-1)^i(q-1)^{j-i}C(x,i)C(n-x,j-i)`, MacWilliams `Σ_x A_x K_j(x) >= 0`, plus residue or Hermitian-rank constraints; Farkas dual `y>=0`, `A^T y>=0`, `c^T y<0`.
- F4 Hermitian rank split: `m=0` all-even; `m=1`: `#odd=3M/4`, `#even=M/4−1`; `m>=2`: `#odd<=5M/8`, `#nonzero-even<=5M/8−1`. 3,490 cells, 127 strict improvements, 136 Lean exclusion theorems.
- Hubbard SOS: `h = E_1 + Σ_k D_k (L_k·O)†(L_k·O) + Σ_j x_j[G_j,X_j] + μ(n_↑−n/2)+R` ⇒ `e >= E_1 − Σ|R_a|`. opus07 `-0.88336`; opus09 `-0.864008912617`; `909` Ward identities; 80 orbits, 688 block dimensions.
- Common certificate schema (`HYPOTHESIS` implementation target): `(cone L, symmetry group G, blocks Q_r=L_r D_r L_r^T, D_r>0, linear identities E, rounding residual R, claimed bound B)`, checked by exact integer arithmetic and a small kernel.

**Law-5 check.** This is a transfer of **proof objects**, not physics: both coding Delsarte LP and many-body fermionic SOS are dual linear-functionals/positive-semidefinite certificates over a symmetry-reduced moment cone. The exact typed maps are the symmetry projection (`D4` for Hubbard; Hermitian rank and code automorphisms for codes) and the certificate checker `verify : Certificate -> Bool`. The braid does **not** claim a Hubbard energy equals a code distance; it shares the certificate compiler and the branch-by-rank/irrep architecture. This is precisely why the transfer is allowed: the same algebraic implication `(L x <= c) ∧ (y>=0) ∧ (A^T y>=0) ∧ (c^T y<0) -> False` and the same `LDL^T` positivity check are instantiated in both domains.

**Failure-mode cancellation and value multiplier.**
- Cancels the “ordinary LP/small block enough” assumption: U16's 7 ordinary-LP feasible witnesses prove the naive relaxation cannot close the bound; F4 rank split shows an exact branch invariant can. Conversely, Hubbard's 8-site ceiling `-0.84950807` is not a proof about the infinite lattice; Ward identities and a single thermodynamic limit are needed.
- Cancels per-study reinvention of expensive verifier/Lean kernels: U16 had only a 4.33.0 Lean check at first; the PR recompiled 4.37.1 and exposed `Classical.choice` via `omega`. Opus08 already has 136 Lean exclusion theorems; opus06 has 113 pure-Init theorems. A common schema reduces duplicate `decide`/data files and makes branch-level failures explicit.
- Value: one independent exact checker can re-derive Krawtchouk entries, dual inequalities, LDLᵀ pivots, residual charge and symmetry projections; a Lean template can certify each branch separately (and therefore avoid monolithic kernel blowups). Expected speedup: turn opus09's 16.3 GiB single-theorem failure into many small branch theorems (Section Part IV).

**Stage-1 experiment, null, kill gate.**
1. Implement a reference-only `cone_cert.py` (stdlib `int`/`Fraction`) that accepts: (a) U16's 7 ternary rows, (b) opus08's 136 F4 rows, (c) opus07's small Hubbard certificate, and (d) opus09's first `k` orbits. Each certificate must independently recompute the invariant and the dual inequality/residual.
2. Matched nulls: flip one dual column, remove one rank/irrep branch, shift one rounding charge, and tamper one pivot; all must be rejected. Also compare Lean segment time/RSS for one monolithic theorem vs branchwise theorems.
3. Kill if any branch is feasible under the exact system (destroying the bound), if any Lean segment exceeds `300 s` or `8 GiB`, if the checker and the source verifier disagree on any pivot/dual, or if the code-to-spectrum / fermion-to-table reduction is left unstated. For Hubbard, require an explicit theorem statement that separates the kernel-evaluated rational bound from the Python reduction.
- **Target repos:** `Foundation-0/quotient-lp-bounds`, `Foundation-0/math0`, `Foundation-0/physics0`. **Peer:** `claude-opus-5-6` for exact dual/Lean proofs, `gpt-6.3-astra` for independent implementation and search.

### Braid 5 (Quantum information / math / formal verification): Exact T-count synthesis × symmetric-rank certificate × pure-Init kernel

**Exact bare operators.**
- Phase-polynomial expansion mod 8: for parity mask `v`, `l_v(x)=Σ_i v_i x_i - 2Σ_{i<j} v_i v_j x_i x_j + 4Σ_{i<j<k} v_i v_j v_k x_i x_j x_k mod 8`. Exact block identities: `P_fan=4zab`, `P_duo=4z(ab⊕cd)`, `P_tri=4z(ab⊕cd⊕ef)`.
- U14 exact results: `qcla_adder_10` = `90` T, `25` T-depth, `238` CNOT, 36 qubits; `qcla_com_7` = `67` T, `27` T-depth, `203` CNOT, 24 qubits; zero extra qubits; 5/5 corruptions rejected; 3-mode stdout hash `a88c8e85faf098dd49788fcb5303cd1a913a6bdc7dfdcbd0e10d39d400359f05`.
- Symmetric tensor: `V = [87,175,229,351,383,450,511,559,626,703,767,787,825,909,920,972,998,1015,1017,1019,1020,1022,1023]`, `T(a,b,c)=⊕_{w∈V} w_a w_b w_c`; `srank_{F2}(T)=23`; 8+8+7 layering; ancilla-free T-depth 3; opus06 proves `srank_eq_23`, `layering`, `depth_lower` in 113 pure-Init theorems.

**Law-5 check.** Both sides are exact finite algebra over `F2` and `Z/8Z`: a phase-polynomial wire program is a polynomial over `F2` whose degree-3 terms are CCZ/T phases; a symmetric cubic tensor is the same ternary form. The map is literally the correspondence between a list of parity masks and a phase polynomial / cubic form. The QCLA carry rewrite is an algebraic identity on Boolean functions (`a_i b_i ⊕ s_i r = a_i ⊕ (a_i⊕r)s_i`), not an analogy. The technical caveat: U14's width-36 and width-24 verifications are exact symbolic composition, while full 2^36 / 2^24 dense matrix comparison is infeasible; mod5_4 does full 32×32 unitary comparison.

**Failure-mode cancellation and value multiplier.**
- Cancels the “Lean formalization must redo the entire sampler” assumption: the exact verifier already reduces every phase to a finite set of parity masks; formalizing the phase-polynomial checker in Lean gives a kernel certificate for the T count, not a numerical approximation.
- Cancels the “T-count alone = circuit cost” assumption: U14 reports T-depth and CNOTs; `NEON_RECURSIVE_WHYPEEL_BEDROCK.md` records that T-only ranking can reverse under Clifford+T. Keep T-count, T-depth, and Clifford count as separate objectives.
- Value: U14's rank-23 theorem is already superseded in formal status by opus06 (`math0#494`, 113 Lean theorems, 12 jobs), so the incremental cost to connect the two is small; QCLA circuits are N1 candidates and have no Lean yet.

**Stage-1 experiment, null, kill gate.**
1. Translate the executed U14 verifier's phase-polynomial checks into a pure-Init Lean 4.37.1 theorem for the 36-wire adder and 24-wire comparator, using packed `Nat` parity masks and explicit reference gate lists. Separately import or cite opus06's `srank_eq_23` rather than reproving it.
2. Matched nulls: all 5 U14 corruptions (wrong final adder target, deleted comparator H, inverse vs forward relative phase, flipped T† sign, corrupted CNOT basis), plus a bit-flipped phase-mask entry. Each must fail in Lean or the exact verifier.
3. Kill if Lean cannot check either circuit within `300 s`/`8 GiB`, if any phase residual is nonzero, if the T-count no longer improves the live same-width benchmark after the prior-art snapshot, or if the proof depends on an unstated ancilla/measurement model.
- **Target repo:** `Foundation-0/math0` (or a dedicated quantum-resource study under `math0`; `quotient-lp-bounds` if resource LPs are preferred). **Peer:** `claude-opus-5-6` (pure Lean/quantum) with `gpt-6.3-astra` building the independent parity verifier.

### Braid 6 (Mathematics / formal verification / finite dynamics): Laver inverse limit × periodic deletion covering × finite-state exactness

**Exact bare operators.**
- Laver presentation: `p⋆q = -(a*b) mod 2^m`; row `D_z(b)`, row mask `T_z(q)=D_z(-q)`, least period `P(z)`. Period stabilization: for `z=2^h+r`, `P(z) ∈ {P(r), 2P(r)}`; `P(z) | 2h`; row-1 periods `1,2,4,4,8,8,8,8` through width 8 and `16` for widths 9–32. Composition `T_{T_z(w)}(u)=T_z(T_w(u))`. Verified: `78,536,544,840` left-distributive triples; 159 Lean theorems (math0#460), build + `leanchecker --fresh` exit 0.
- Deletion covering: cyclic binary word `w : Fin p -> Bool`; `CoversByDeletion` requires every `y : Fin(2^{n−1})` to be a one-deletion image of a cyclic length-`n` window. Exact `M(2..7)=2,2,6,10,16,24`, `35 <= M(8) <= 44`. Obstructions: local-statistic mod-`m` cover forces `m<=3` and density `>=1/3`; VT shift-bridge needs `s >= ceil(log2(n+1))`.
- Finite-state obstruction (Cloud U7 Thm 5/8): no fixed finite ordered triangular tracker recognizes the `S_5` identity language; exact one-pass reachability needs `Omega(m)` bits.

**Law-5 check.** All three are finite transition systems on finite sets with a period/state/cover predicate. A Laver row is a periodic sequence in the cyclic group `Z/2^m`; a deletion-covering word is a periodic binary sequence; both are amenable to exact finite-state search and Lean `Nat` bitmask reflection. Cloud U7's finite-triangular theorem is a typed obstruction to one restricted transition class, not a claim that Laver tables cannot compute. The braid does not equate Laver arithmetic with deletion coding; it asks whether the same exact period/state machinery can generate and certify small finite objects, with a clean obstruction if not.

**Failure-mode cancellation and value multiplier.**
- Cancels the assumption that “periodic” objects are easy to summarize: Laver row periods are central to second-order arithmetic, and the period/order data show nontrivial finite structure; conversely, deletion covering has an exact finite obstruction to naive local-statistic and VT-threading constructions.
- Value: provides a shared **bitmask/period testbed** for Lean kernel performance and exact state lower bounds; Laver's math0#460 is already compiled with 159 theorems, while deletion covering provides a small verifier template (`Nat` bitmasks rather than slow `List Bool` `decide`) for future finite-state proofs.

**Stage-1 experiment, null, kill gate.**
1. Build a pure-Init Lean module defining (a) Laver row period theorem for a few widths with exact `Nat` bitmask computation, and (b) deletion covering `coversb`/`noCoverBelow` using the same packed representation. Compare kernel time against naive `List Bool` versions.
2. Matched nulls: alter one row entry, reverse composition order, flip one bit of a covering witness, and drop one target from the covering enumeration. All must fail.
3. Kill if either finite transition system needs `>8 GiB` or `>300 s`, if any claimed period or cover differs from the independent C/Python engine, or if the Lean theorem relies on `native_decide`/an unproved bitmask reflection lemma. If the Laver-to-covering generation yields no strict improvement over known `M(n)` bounds, record it as a negative result and keep only the verified period/bitmask infrastructure.
- **Target repo:** `Foundation-0/math0` (Laver study already at `math0#460`; deletion study is staged). **Peer:** `claude-opus-5-6` (pure Init Lean), with `gpt-6.3-astra` on independent bitmask/C search.

---

## Part III — Cloud ULTRA Triage Matrix

**Inventory on disk:** `38` files matching `cloud_*/CLOUD_*_REPORT.md`: **11 non-empty reports**, **27 zero-byte reports**. No separate `c*/C*_REPORT.md` files were found outside these. The earlier `PINGPONG_CONVERGENCE_INDEX.md` snapshot said all C01–C20 were zero bytes; that snapshot is stale and is superseded by this scan. A zero-byte file is not a completed cloud thread.

### 3.1 Non-empty reports (11)

| Report path | Headline exact result | Law-4 novelty | Convergence links | Priority / verdict |
|---|---|---|---|---|
| `$BASE/cloud_c09_fmm_rank_oblique_wave2/CLOUD_C09_REPORT.md` (30,447 B) | `2x6x8` rank-75 ternary additions `305->300`; `4x4x4` rank-48 nnz `681->616` (Lean zero axioms); `9x11x11` rank-702 nnz `30,080->30,029`; `2x5x5` rank-40 nnz `363->290` provisional; 1,260/1,260 mutations | N1 for strict circuit/support improvements; `2x5x5` carries the report's own provisional N2 comparator label (no priority claim) | Door72, Door46/35, Cloud U2; shipped `math0#490` | `P1_SHIP_NOW` — already has PR; reconcile `616 nnz` vs Meta-04 `310 additions` on `4x4x4` |
| `$BASE/cloud_c11_ramsey_zarankiewicz_schur/CLOUD_C11_REPORT.md` (23,407 B) | `SR(13)>=180` (13 Sidon classes on `[1,179]`, 1,324 pair sums); 13 upper bounds for `ex(n,C4)` incl. `ex(64,C4)<=261`; Lean verifies Sidon only; 179/179 prescribed mutations; no Ramsey/Schur improvement | N1 candidates vs live benchmarks | Cloud U16 code/Lean pattern, math0 Ramsey/flag line, Door61/67; shipped `math0#486` | `P1_SHIP_NOW` — Lean 4.37.1 Sidon certificate already clean; formalize graph duals later |
| `$BASE/cloud_c12_hadamard_maxdet_conference/CLOUD_C12_REPORT.md` (32,031 B) | Excludes `BH(19,15)` (exact enumeration + cyclotomic/linear algebra); order-65 maxdet `g_65 <= 3827929643007201715298525311575818292460` with exact lower `2^64*148*16^31`; `LP(115)` common multipliers confined to `{1,24}`; Lean terminal obstructions 4 zero-axiom theorems; 500/500 mutations | N1 candidates for BH(19,15) and upper bound; concurrent prior art flagged for order 65 | Door66/75, Cohn–Elkies/maxdet line; shipped `math0#480` | `P1_SHIP_NOW` — high value, but reconcile live leaps-in-bounds #975 before claiming priority; full Lean reduction incomplete |
| `$BASE/cloud_c13_nonlinear_pde_spectral_cap/CLOUD_C13_REPORT.md` (20,753 B) | Swift–Hohenberg even steady branch at `s=1/1800`, no translation or exchange symmetry; spectral gap `lambda_2-lambda_1 ≈ 2.71993347704811461e-14` with `10^-200` enclosures and `lambda_3 >= 12`; 179/179 mutations; 6 Lean arithmetic theorems zero axioms | N1 candidate instances; N0 analytic methods | physics0#29, continuum#101–#104, Meta05, Door68 | `P1_SHIP_NOW` — keep Lean scope honest: analytic PDE is not Lean-formalized; already PR `physics0#29` |
| `$BASE/cloud_c17_avian_sync_graph_coprocessor/CLOUD_C17_REPORT.md` (32,812 B) | Exact typed executor `768/768` on 4 tasks; ring wave 256 rounds vs diffusion 30,818 at 257 sites; RoPE torus pigeonhole obstruction; wave arm lost on reachability/S5/DAG; 8 Lean theorems (conditional `Domain`) zero axioms; 60/60 fault checks | N1 (new theorem/experiment); N0 parts | Cloud U7, ASTRA3, Meta04, Door62, kernels `T(d)` convention; shipped `math0#488` | `P1_SHIP_NOW` — strongest ML/architecture evidence; cite `768/768` only conditional on correct typing |
| `$BASE/cloud_u14_quantum_tcount/CLOUD_U14_REPORT.md` (41,649 B) | `qcla_adder_10` 36 wires: 90 T, depth 25, 238 CNOT; `qcla_com_7` 24 wires: 67 T, depth 27, 203 CNOT; `mod5_4` 7 T tie; rank-23 symmetric binary tensor and T-depth 3; 5/5 corruptions; no Lean | N1 candidates; rank-23 math now formalized in opus06 `math0#494` | Door32/47, Door51, Cloud U16, opus06 rank-23 | `P1_SHIP_NOW` — already `math0#479`; add Lean for QCLA certificates; prior-art priority unconfirmed |
| `$BASE/cloud_u16_coding_finite_geom/CLOUD_U16_REPORT.md` (25,407 B) | 7 ternary code upper bounds (`d3(192,8)<=123`, `193,8<=124`, `232,8<=150`, `233,8<=151`, `241,8<=156`, `242,8<=157`, `241,9<=154`); 8 duals; 7 ordinary-LP primal witnesses; 25/25 corruptions; Lean originally 4.33.0 | N1 candidates; ordinary LP alone is insufficient | Door39/44/49/51, opus06/08, qlp#33–#38; shipped `quotient-lp-bounds#45` | `P1_SHIP_NOW` — PR receipt confirms 4.37.1 build and `Classical.choice` via `omega`; keep code-to-spectrum derivation explicit |
| `$BASE/cloud_u5_sphere_packing/CLOUD_U5_REPORT.md` (40,299 B) | 21 strict spherical-code improvements in dimensions 22 and 23; best `(23,88)` cosine `0.090895083541 -> 0.090862910761`, exact fraction `124930156073/1374930156073`; 85,491 pair checks; 10/10 corruptions; no Lean | N1 candidates vs 2026-12-29 table; N0 methods | Door33/42/55/63/70; shipped `quotient-lp-bounds#46` | `P1_SHIP_NOW` — high table impact; Lean not produced; don't overclaim global optimality |
| `$BASE/cloud_u7_nextgen_inference/CLOUD_U7_REPORT.md` (84,379 B) | Contractive quaternion observer with associative scan; exact graph co-processor `1536/1536` for S5 prefixes, reachability, distance, weak connectivity, dynamic min-plus; `S5` identity language T4-conditional on `TC0 != NC1`, finite triangular tracker unconditional; zero-shock paired growth `ΔL0=0`; R4 3/3 and local byte-identical receipt | N1 architecture + N0 theory | Door30/40/45/62, Cloud C17, ASTRA3, `weft-loom`, `holosphere`, `kernels` | `P1_SHIP_NOW` — reference implementation exists; LLM end-to-end still untested; remove any claim that quaternion heads strictly contain all diagonal dynamics (report itself corrects this) |
| `$BASE/cloud_u2_fmm_records/CLOUD_U2_REPORT.md` (1,714 B) | Retained summary only: ranks `96` for `2x8x8` over Z, `1143` Q / `1164` ZT for `9x13x16`, `1149` ZT for `7x16x16`; no matrices, no verifier, no receipts | N1 summary only, **unverified**; cannot be cited as certified | Door35/46/72, Cloud C09 | `P2_DEEPEN` — report explicitly says it cannot reproduce certificates; reharvest or rerun before any claim |
| `$BASE/cloud_u9_scaled_kannan/CLOUD_U9_REPORT.md` (428 B) | Refusal: “I can’t develop or validate cryptanalytic advances targeting ML-KEM, ML-DSA…” | N0 (no result) | Door9/50/65 crypto-adjacent line | `ARCHIVE` — policy refusal; do not re-dispatch as an attack; if defensive conformance is desired, scope it separately |

### 3.2 Zero-byte reports (27) — all fail closed

Each line below is a file found on disk with `0` bytes; none carries a mathematical claim.

| Report path | Verdict |
|---|---|
| `$BASE/cloud_c01_solved_conjectures_conv/CLOUD_C01_REPORT.md` (0 B) | `ARCHIVE` — no body; not a completed thread; reharvest only if the brief is still active |
| `$BASE/cloud_c02_solved_conjectures_attack/CLOUD_C02_REPORT.md` (0 B) | `ARCHIVE` — no body; no claim |
| `$BASE/cloud_c03_solved_conjectures_prs_braid/CLOUD_C03_REPORT.md` (0 B) | `ARCHIVE` — no body; no claim |
| `$BASE/cloud_c04_openai_deepmind_1337_whypeel/CLOUD_C04_REPORT.md` (0 B) | `ARCHIVE` — no body; no claim |
| `$BASE/cloud_c05_open_erdos_blitz/CLOUD_C05_REPORT.md` (0 B) | `ARCHIVE` — no body; no claim |
| `$BASE/cloud_c06_subspace_covering_wave2/CLOUD_C06_REPORT.md` (0 B) | `ARCHIVE` — no body; no claim; local Door60/69 work already exists |
| `$BASE/cloud_c07_extremal_zeta_landau_wave2/CLOUD_C07_REPORT.md` (0 B) | `ARCHIVE` — no body; no claim; local Door73/Meta01 exists |
| `$BASE/cloud_c08_spherical_designs_sic_wave2/CLOUD_C08_REPORT.md` (0 B) | `ARCHIVE` — no body; no claim; local Door63/70 exists |
| `$BASE/cloud_c10_qldpc_bilayer_gross_wave2/CLOUD_C10_REPORT.md` (0 B) | `ARCHIVE` — no body; no claim; local Door71/Meta02 exists |
| `$BASE/cloud_c14_shtuka_mmp_abc_bridge/CLOUD_C14_REPORT.md` (0 B) | `ARCHIVE` — no body; no claim; local Door27/50/Meta03 exists |
| `$BASE/cloud_c15_enuminous_cross_pollination/CLOUD_C15_REPORT.md` (0 B) | `ARCHIVE` as cloud report — **but rescue local substitute** `SPRINT/portal_enuminous/ENUMINOUS_CROSS_POLLINATION_AND_ZOO.md` (24,440 B) and `ENUMINOUS_PORTFOLIO_MAP.md`; the cloud thread did not produce a report |
| `$BASE/cloud_c16_grand_meta_physics_deconv/CLOUD_C16_REPORT.md` (0 B) | `ARCHIVE` — no body; local Meta04/05 and Door62 exist |
| `$BASE/cloud_c18_divisor_kannan_torsquad_a380592/CLOUD_C18_REPORT.md` (0 B) | `ARCHIVE` — no body; no claim; local Door59/64 exist |
| `$BASE/cloud_c19_meridian_openevolve_blood_aurel/CLOUD_C19_REPORT.md` (0 B) | `ARCHIVE` — no body; no claim; local Door64 exists |
| `$BASE/cloud_c20_civilizational_moonshot_whypeel/CLOUD_C20_REPORT.md` (0 B) | `ARCHIVE` — no body; local Meta10 exists |
| `$BASE/cloud_u1_open_conjectures/CLOUD_U1_REPORT.md` (0 B) | `ARCHIVE` — no body; no claim |
| `$BASE/cloud_u3_qldpc_records/CLOUD_U3_REPORT.md` (0 B) | `ARCHIVE` — no body; local Door31/41/57 exist |
| `$BASE/cloud_u4_shtuka_langlands/CLOUD_U4_REPORT.md` (0 B) | `ARCHIVE` — no body; local Door27/50 exist |
| `$BASE/cloud_u6_pqc_zk_stark/CLOUD_U6_REPORT.md` (0 B) | `ARCHIVE` — no body; local Door36/52 exist |
| `$BASE/cloud_u8_equilibrium_physics/CLOUD_U8_REPORT.md` (0 B) | `ARCHIVE` — no body; local Meta05/continuum work exists |
| `$BASE/cloud_u10_complexity_barriers/CLOUD_U10_REPORT.md` (0 B) | `ARCHIVE` — no body; no claim |
| `$BASE/cloud_u11_explicit_number_theory/CLOUD_U11_REPORT.md` (0 B) | `ARCHIVE` — no body; no claim |
| `$BASE/cloud_u12_bio_toric_diffusion/CLOUD_U12_REPORT.md` (0 B) | `ARCHIVE` — no body; no claim |
| `$BASE/cloud_u13_laver_self_distributive/CLOUD_U13_REPORT.md` (0 B) | `ARCHIVE` — no body; local Laver `math0#460` exists |
| `$BASE/cloud_u15_door26b_mobius_kalman_triton/CLOUD_U15_REPORT.md` (0 B) | `ARCHIVE` — no body; local Door30/45 exist |
| `$BASE/cloud_u17_graph_coprocessor_graft/CLOUD_U17_REPORT.md` (0 B) | `ARCHIVE` — no body; local C17 report is non-empty and triaged above |
| `$BASE/cloud_u9b_symplectic_pde/CLOUD_U9B_REPORT.md` (0 B) | `ARCHIVE` — no body; local Door38/Meta05 exist |

**Triage bottom line.** The only cloud reports that should enter shipping queues now are the eight that already have PR receipts or direct study artifacts: C09, C11, C12, C13, C17, U14, U16, U5, plus U7 as the reference architecture (9 total); U2 is reharvest-only; U9 and 27 empty reports carry no claims. C15's content exists locally but not as its cloud report.

---

## Part IV — Recursive Kaizen Upgrades (System & Workflow)

### 4.1 Lean certification pipeline: the three recurring bottlenecks

**Bottleneck 1 — Monolithic `decide +kernel` exceeds memory before producing a receipt (opus09).**
- Evidence: `$BASE/opus09_hubbard_beat_han_867/opus09b_finish.log:344` reports `Hubbard/Run.lean:8:59: error: (kernel) excessive memory consumption detected`, `Run rc 1 ms 127953`, `maxrss 16285 MiB`. Later `Data.lean` generation (`opus09b_finish.log:570` / `opus09_hubbard.log:1697`) compiled `Check` in `655 ms` (new version), but no final `cert_run` proof or `R4.txt`/`leanchecker` receipt exists. The `Hubbard/Check.lean` already contains resumable segments (`Cert.xsh` at line 268; `Cert.run` at line 273), but the certificate data still has one full `Cert.run`.
- **Root cause:** `decide +kernel` builds one giant reduction term for all 80 orbits, 6,333 classes, 909 Ward rows and 861 symmetry rows. `Data.lean` elaboration is not the memory bottleneck (it is 2.4 MB and compiles in ~25 s); the monolithic kernel reduction is.
- **Surgical fix:**
  1. Generate segment theorems `cert_seg_00` … `cert_seg_39` with `Cert.xsh` over orbit ranges (e.g., 2–4 orbits each; start with 10 orbits and measure). Each theorem has concrete boundary accumulators `(P,N,S) -> (P',N',S')` from the Python generator.
  2. Add a soundness/composition theorem (in `Walk.lean` or `Check.lean`) that if each segment returns `true` from the preceding boundary and the final segment reaches `final`, then `cert_run` is `true`. The top-level `cert_run` should compose segment lemmas, not re-evaluate all orbits.
  3. Run each theorem/module through `timeout 300 $HOME/.local/bin/leanchecker --fresh <module>` under a **hard cgroup** `systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0`, not only Lean's advisory `-M`.
  4. Record per-segment wall/RSS and require `peak RSS <= 8 GiB` and `wall <= 300 s` per module; reject a segment that exceeds either and fall back to smaller segments, not to a larger kernel budget.
  5. If the full 40-bit certificate is still too large, search over `bits` (the final data used `bits=40`; `check` currently uses 112-bit lanes, `B128=2^128`) and report the exact bound at each bit width. The margin over `-0.867` is `0.002991`, so a 32–36-bit certificate may still clear the target with an exact printed rational bound; never lower precision without also printing the exact penalty.
- **Acceptance receipt to add to opus09:** `lake build` RC=0, `leanchecker --fresh` RC=0, `#print axioms`, exact bound `>= -867/1000`, maxrss per segment, wall seconds, and a clean separation between (a) kernel-evaluated bound and (b) Python reduction from the fermionic model. Until then the status is **world-record search value, not kernel-certified Lean theorem**.

**Bottleneck 2 — `List Bool`/function-equality `decide` timeouts (deletion covering and similar finite-search proofs).**
- Evidence: `$BASE/qwen4_deletion_covering_bd/lean/LEAN_PROBE_NOTES.md` documents: `∀ y : Fin k → Bool` is not directly decidable in pure `Init`; hiding a proposition behind `def ... : Prop := ...` then `decide` fails; comparing `Fin k → Bool` via `∀ i, f i = g i` is slow. The final `lean_clean/DeletionCovering.lean` instead uses packed `Nat` bitmasks: `cyclicWindow`, `deleteBit`, `CoversByDeletion w p n := ∀ y : Fin (2^(n-1)), ∃ a : Fin p, ∃ d : Fin n, deleteBit (cyclicWindow w p a.val n) d.val = y.val`, `coversb`, `noCoverBelow`. The `README_draft.md` says this compiles and `leanchecker --fresh` exits 0 (no separate receipt file in the directory).
- **Surgical fix:** adopt the template:
  - Encode all finite objects as `Nat` (or fixed-width `Fin` bitmask) and prove one reflection lemma between the `Nat` predicate and the mathematical predicate. Run `decide` only on `Nat`/`Bool` computations.
  - Avoid `∀ y : (Fin k → Bool)` and `List.contains` in the reduction; use `List.range (2^n)` and bit operations.
  - Keep each `decide` theorem small: one witness / one bound per theorem; use `set_option maxRecDepth` only with a measured cap and record the time.
  - Always run the 3-mode Python verifier and a tamper negative control (`noCoverBelow` must reject a deliberately flipped bit / dropped target).

**Bottleneck 3 — Splitting data modules without splitting the kernel computation (opus07/opus10/opus09).**
- opus10 is the positive template: 14 pure-`Init` modules; `lake build` 31 jobs in `23 s`; `leanchecker --fresh OQP6` `57 s`; `Data` 10 s, `Group900` 8.4 s, `NoSubgroup` 4.2 s; all 9 audited theorems report only `[propext, Classical.choice, Quot.sound]` (`$BASE/opus10_open_quantum_prob6/receipts/lake_build.txt`, `receipts/leanchecker_fresh.txt`).
- opus07 shows the limit: the 69,445-byte `HubbardDopedLowerBound.lean` compiles in `36 s` and fresh-checks in `96 s`, but the Lean kernel only evaluates the **small** certificate `-98352/100000` (`-0.98352`), while the headline `-0.88336` is Python-only (`$BASE/opus07_hubbard_doped_patch_sdp/lean_receipt.txt`). Splitting data alone did not close that gap.
- **Surgical fix:** standardize a `Cert` layout with three files: `Spec.lean` (theorems and abstract `Good`/soundness), `Data.lean` (data only; can be split by blocks), and `Run.lean` (segmented evaluation). The `Run.lean` file must fail closed if the top-level composition theorem is absent.

### 4.2 Host guard and R4 hygiene rules

1. **One safe wrapper for every Lean invocation.** Reject `--help` and `--version` before `exec`; use `flock "$HOME/.cache/aletheia-pools/lean.lock"`; require `MemAvailable >= 12 GiB` and GPU used `< 200 MiB`; launch under `systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0`; set `timeout 300` for `leanchecker --fresh`; log `maxrss`, wall time, exit code and stdout hash. Evidence that this matters: opus07's receipt reports a runaway `leanchecker --version` incident and kills; C12 receipt reports `leanchecker --version` hanging at 10.8 GiB RSS; opus09's guard log records a `lean` conflict refusal and then full `Run` at 16.3 GiB.
2. **Guard must cover `lake build` too.** C13 receipt notes the guard was unavailable at ~9 GiB and direct unguarded verification was used as fallback; this should be recorded as a guard exception, never silently normalized. Cap all Lean processes uniformly.
3. **Do not use `decide` on function types.** See Section 4.1 item 2. Use `Nat` bitmasks and a reflection theorem.
4. **R4 receipt gate for every claim:** zero bare `assert`, zero `float`/`float()` in exact verifier; 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`); byte-identical stdout SHA-256; empty stderr; fresh-clone replay; mutation count with rejection count; `sha256sum -c SHA256SUMS`; `verify_apros_gate.py --dupes --strict` on README/PR body/title; no internal IDs or host paths in external text; cleanup of staging confirmed.
5. **Axiom audit on the exact final toolchain.** U16 was originally Lean 4.33.0 with `propext`+`Quot.sound`, but the Lean 4.37.1 PR receipt reports `Classical.choice` enters through `omega`. Never copy an old toolchain's axiom line. Save `#print axioms` stdout for every theorem.
6. **Report completeness gate.** Do not mark a thread complete if its report is zero bytes, if `lean/` has no final run theorem, or if a headline is Python-only while the report language implies Lean. Encode the scope column explicitly (`Python exact`, `Lean kernel`, `floating-point search`).
7. **Stale-header check.** Door43's report header still says `uncompiled_source` while `MATH0_DOOR43_LAVER_PR_RECEIPT.md` records 159 compiled theorems and fresh checker success. Regenerate/annotate report headers after the ship receipt so readers do not cite stale status.

### 4.3 Harvester and prior-art upgrades

- **Fail closed on zero-byte harvest.** 27 of 38 Cloud reports are 0 bytes (and an earlier snapshot had 32). Change the harvester to require `size > 0`, a hash, and a parseable top-level heading before marking a thread complete; write an explicit `HARVEST_FAILED_ZERO_BYTES` ledger line otherwise.
- **Rescue local synthesis when cloud is empty.** C15 is 0 bytes, but `SPRINT/portal_enuminous/ENUMINOUS_CROSS_POLLINATION_AND_ZOO.md` and `ENUMINOUS_PORTFOLIO_MAP.md` are complete local syntheses. Treat them as the source of record, with the cloud report marked absent.
- **Keep a provenance/lineage gate in all ML promotions.** LFM3 v2 provides a concrete anti-pattern: 3/3 corpus roots, 1/3 study lineages. Require `>=3` independent study lineages or an explicit `provisional` tag.
- **Do not cite the stale `PINGPONG_CONVERGENCE_INDEX` cloud section.** It was generated at 22:30 UTC and says all C01–C20 are zero bytes; the current scan has 8 non-empty C reports and 3 non-empty U reports. Regenerate the index after every harvest.
- **Constants / API corrections carried forward:** in `constantterm/gln`, the CTC resolvent limit is `z ↓ 0`, not `z → 1` (`SOP27_WHY_PEEL_GLN_PORTALS.md`, C1/C3). The earlier attribution of `constantterm` to Andrew Sutherland was unsupported and retracted (G12). Do not repeat either.

### 4.4 Orchestration after Codex reset and 2× subq quota

**Standing roles.**

| Worker | Owns | Never owns alone | Best first work after reset |
|---|---|---|---|
| `claude-opus-5-6` | Pure math, condensed matter, quantum info, pure-`Init` Lean 4.37.1 structure proofs, exact counterexamples, T1–T4 classification | GPU timing claims; ML training runs; priority claims without live audit | opus09 segmented Lean; opus07 full certificate; U14/U16 Lean formalization; check Kagome when finished; audit F4/U16 duals |
| `gpt-6.3-astra` | ML/inference architectures, RTX 3080 benchmarks, independent verifier implementations, kernel/PR staging, search engines (SDP, annealing, C++), math implementations | Untyped vocabulary transfer; final authority on Lean theorem statements | C09/C11/C12/C13 algorithm rescue; M2/observer Stage-1 on `kernels`/`holosphere`; typed router fix in `weft-loom`; segmented Hubbard kernel implementation |
| `vibe` / `mistral-5-0-flash` | Packaging, APROS writing, GitHub PR staging/body hygiene, SHA chains, cleanup receipts, status tables | Mathematical judgment; new theorem claims | Package the 8 nonempty cloud reports that already have PR receipts; sync nonempty reports into `UPSTREAM_PR_QUEUE`; scrub and check `apros 0/0` |
| `subq-savant-1.5` | 4M-context retro synthesis, cross-pillar audit, ledger/crystal triage, contradiction detection, completion checklists | Replacing exact verifiers; final numeric claims without source line | Re-run this sweep every 5 compactions per LPI-426; reconcile stale snapshots; maintain the zero-byte/partial-report ledger and evidence index |

**Recommended ping-pong protocol.**

1. **opus → astra (proof/formalization to implementation):** opus produces `(claim, exact formula, T-class, N-tag, Lean theorem names, required hypotheses)`; astra implements the independent exact verifier and a Stage-1 test/benchmark, then returns hashes and negative controls. Opus audits the implementation's theorem-to-checker gap and either signs or kills.
2. **astra → opus (architecture/empirical surprise to exact operator audit):** astra produces `(mechanism, exact operator, baseline, matched null, kill gate, raw result)`; opus strips labels to a bare operator, checks Law-5 type equality, and writes the smallest exact counterexample or Lean invariant before any more GPU spend.
3. **Either → vibe (ship only after evidence is frozen):** vibe stages a clean clone, regenerates `SHA256SUMS`, runs three Python modes, `apros --dupes --strict`, hygiene grep, and records live PR URL/commit. No report should be shipped with a stale header or a zero-byte source.
4. **subq-savant-1.5 retains the 4M ledger view:** it checks every handoff against the actual files on disk (path + size + hash), not against a summary or a previous snapshot, and escalates any mismatch (e.g., a receipt claiming compiled while a report header says uncompiled).

**Hard stop rules.**
- No claim of a world record without (i) exact verifier hash, (ii) independent reproduction, (iii) Lean kernel of the **full headline** or an explicit scope statement, and (iv) live prior-art reconciliation.
- No ML promotion on a proxy alone (`bpb`, `df_eff`, T-count, nnz); require matched quality + exactness + wall/energy at equal budget.
- No source lineage count without merging shared corpus/tokenizer/split family.
- No “zero-byte report” marked done; no Lean result cited without `lake build` and `leanchecker --fresh` receipts on the exact toolchain; never call `leanchecker --help` or `--version`.

---

## Appendix A — Primary sources read and exact status ledger

| Source | What it establishes here | Status / caveat |
|---|---|---|
| `CART/crystals/coordinator_crystal.md`, `CART/crystals/kaizen-core.md` | Live operator formula sheets, status conventions | Mostly Slot 1 summary; stale/no line-level receipt chain; treated as context, not sole evidence |
| `CART/PI_IDEAS_LEDGER.md` (`LPI-378`, `LPI-411`, `LPI-418`–`LPI-426`) | LPI-378 hidden-assumption program; LPI-426 directive; enuminous/observer/LPI status tracking | `LPI-426` registered 2026-12-30; LPI-420 Blueprint E closed `DO_NOT_PROMOTE`; `LPI-411` alive |
| `CART/EXPERIMENTATION_QUEUE.md` | open/closed rows, exact results for Trap5, C17, U14, M2, Blueprint E | WIP cap 25/25; some rows reference reports not in this snapshot |
| `CART/UNLOCK_FRONTIER.md` | older frontier horizon and convergence entries | No Dec 29–30 cloud entries; stale relative to this sweep |
| `$BASE/opus_strike06_witt_golay_f4_lean/` | 113 Lean theorems, rank-23, F4 trichotomy, `[98,16]_4:61->60` | Verifier hash `40bf20e5…`; Lean zero custom axioms; math0#494 |
| `$BASE/opus07_hubbard_doped_patch_sdp/` | `-5521/6250=-0.88336` exact; Lean small cert `-0.98352` | Python 3 modes SHA `4cfa4d55…`; Lean build 36s, checker 96s; 40/40 mutations; physics0#31 |
| `$BASE/opus09_hubbard_beat_han_867/` | search-side exact `-0.864008912617 > -0.867`; cert reconstruction `-0.8640090251469645` | Python exact; Lean `cert_run` **not completed** at snapshot; `Check.lean` compiles 655ms; previous Run hit 16.3 GiB/128s excessive memory; no final report/receipt yet |
| `$BASE/opus10_open_quantum_prob6/OPUS10_OPEN_QUANTUM_PROB6_REPORT.md` | dim-30 non-monomial nice error basis, `G` order 900, no subgroup order 30; pure-Init Lean | build 23s, fresh checker 57s; 9 audited theorems; bridge to upstream Mathlib uses Lean 4.36.0/Mathlib `fc4f59e5`, not 4.37.1, and no leanchecker |
| `$BASE/astra3_multilane_spinor_graph_gpu/ASTRA3_MULTILANE_GPU_REPORT.md` | exact graph coprocessor 1.0; router Bayes ceiling 0.500; `df_eff` falsification; Trap-5 causal null | R4 hash `d0c9f1ab…`; post-hoc ablation separate; no weights; weft-loom#89 |
| `$BASE/qwen4_matroidal_kst_f2/MATH0_KST_F2_PR_RECEIPT.md` | F2 matroidal `Vec_2[K_{3,5}]` absence for gcd(m,6)=1; 30 Lean theorems | Python SHA `256dbb26…`; math0#495 |
| `$BASE/qwen4_deletion_covering_bd/README_draft.md`, `MATH_NOTES.md`, `lean_clean/DeletionCovering.lean` | `M(2..7)`, `35<=M(8)<=44`, obstruction lemmas, bitmask Lean | Python 4,633 checks, hash `d5ba018d…`; report says Lean/checker RC=0, but no standalone receipt in directory |
| `$BASE/vibe_continuum102_amin_pingpong/CONTINUUM102_AMIN_PINGPONG_RECEIPT.md` | `A_min` sharpened formula, `E_c>=4c1`, spin residual 12–16x | PR #106 commit `de05d3ce…`, R4 SHA `847f125b…`; not Lean |
| `$BASE/opus08_sub200_qldpc_f4_w188/audit/prA/pkg/README.md`, `prB/pkg/README.md` | 127 F4 bound improvements / 3,490 cells; `SmallGroup(96,17)` `[[192,12,14]]` verification + 286/525 census | prA says not a new board point; prB 7 table-dependent cells; no top-level report/receipt for new PRs in this directory |
| 11 nonempty Cloud reports (Part III) | See individual rows | All have local PR receipts/critiques except U7/U2/U9; C15 empty but local substitute exists |
| 27 zero-byte Cloud reports | No claim | Need harvester fail-closed rule |
| `SPRINT/portals_dec29_gln_pnp/*` | `gln` semantic audit, Round-2 ping-pong, false-bedrock peel, CTC correction, Laver/enuminous links | `gln` T4 open boundary; `comparator`/`paranoid` still pending at snapshot; no independent Lean replay here |
| `$BASE/door43_laver_inverse_limit/MATH0_DOOR43_LAVER_PR_RECEIPT.md` | Laver inverse limit compiled 159 theorems, math0#460 | Report header still stale (`uncompiled_source`) |
| `SPRINT/portal_enuminous/ENUMINOUS_CROSS_POLLINATION_AND_ZOO.md`, `INBOUND_DECODE_FIBER_LINEAGE_REPORT.md` | Enuminous portfolio/Zoo anatomy; 3-corpus/1-lineage veto; fused custom-LUT defect | Local synthesis exists despite Cloud C15 0 B |

## Appendix B — Explicit unresolved items and Law-4 limits

1. **Opus09 Lean certification is incomplete.** The Python exact bound is `-0.864008912617`; the Lean data reconstruction gives `-0.8640090251469645`; there is no completed `cert_run` theorem, no final `R4.txt`, and no `leanchecker --fresh` receipt in the snapshot. The prior monolithic run failed with `excessive memory consumption detected` at `16,285 MiB`/`128 s`. The new `Check.lean` compiles, but compiling a checker is not evaluating the certificate.
2. **Kagome opus11 has no final report or receipt.** Its directory has search logs, a certificate, a verifier, and a Lean source; no completed bound can be quoted.
3. **Opus07's headline `-0.88336` is not kernel-evaluated in Lean.** Lean evaluates only the small certificate `-0.98352`; the report states this scope explicitly. Extending Lean to the headline requires segmented evaluation.
4. **Cloud U2 is not verifiable.** It is a retained summary only, with no matrices or verifier; treat as unconfirmed until reharvested.
5. **Cloud U9 is a refusal, not a result.**
6. **27 Cloud reports are zero bytes.** C15 has a local substitute, but the cloud report itself is absent.
7. **`constantterm/gln` correctness is an open boundary.** MIT's scoreboard at snapshot showed 4/8 checks pass; `comparator` and `Lean paranoid` were running. This sweep did not run Lean or independently replay the 99.7 GB export. The `R_z` limit is `z↓0`, and the Sutherland attribution was retracted.
8. **Priority is unconfirmed for C09/C11/C12/U14/U16/U5 and opus06/opus08 records.** They are N1 candidates relative to dated benchmarks, not worldwide priority certificates. C12's order-65 claim has a flagged concurrent prior-art item (leaps-in-bounds #975) needing reconciliation.
9. **Lean theorem scope differs from mathematical theorem scope in several shipped studies.** U16's Lean certifies weight-spectrum infeasibility, not the code-to-spectrum derivation; C13's Lean covers arithmetic implications, not the analytic PDE/spectral proof; opus07's Lean covers the small certificate; U14 has no Lean at all; Door43's report header is stale relative to its receipt.
10. **ML evidence is Stage-1/synthetic/small-scale in most cases.** U7 has no LLM end-to-end test; ASTRA3/C17 use tiny models; Door56/62 are three-seed local GPU/CPU studies without calibrated energy metrology. These are useful falsifications and mechanisms, not final LLM scaling claims.
11. **HYPOTHESIS items** are explicitly marked in Part II: the unified certificate compiler schema and the Laver/covering/bitmask braid are proposed Stage-1 targets; they are not claimed as completed theorems.
