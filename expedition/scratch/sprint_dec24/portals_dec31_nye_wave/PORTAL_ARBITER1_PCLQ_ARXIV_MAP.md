# Portal map: Arbiter1 (LLMGK03) × PCLQ / Kumiko × arXiv 2612.45457v1

Phase-1 only. Oracle `oracle_arbiter_pclq_arxiv.py`, seed `261245457`, `elapsed_s = 0.10214954003458843`, no weights. JSON: `arbiter_pclq_oracle_out.txt`. Silicon figures were not re-run.

## 1. T0 own-terms inventory

### Arbiter1 (LLMGK03)

Three organs, `10.45M` W8A8, claimed `14.63 MiB < 24 MiB` RTX 4060 L2. Claims: `11,542.1 tok/s` B=1 Adaptive K; `1,613–1,886.7 tok/s` with a 262,144-entry `.pbkc v2`. Stated `0%` attention, `0%` buried MLPs.

- L2 core. `S^2` states, BAOAB, glial homeostasis. Halt `||s_{k+1}-s_k||^2 + μ^{-1}||v_{k+1}||^2 < fp_tol`. Tension: radial coherence + transverse frustration. Author AUROC `0.95–1.00` OOD/contra; Mini-Go board-mean `0.408`; spatial-peak / 25-param router `0.7857`.
- Memory `.pbkc v2`. `H^2` Poincaré disk plus `4π × T^3` Bohr spirals. Claimed `0 B` core bloat, unmount parity `0.00e+00`. `Weyl-SMEM E8` at `2.250 bpw` only for cores above 24 MiB.
- Router. `3.12 KiB` `S^7/G_2`. Author 1-bit hybrid `100%` / `95.15%` on 6,048 unseen 4-LLM routes vs `50.00%` associative `S^3`. Haar `SO(4)` / `Spin(6)` heads.
- Author caveats. `INFOP01-I4a`: extra ticks cut `L_eq` `23.5×` (`0.01126 → 0.00048`) and raised bpb `0.6395 → 0.9115` (`p < 1e-17`). `@AUser0P`: gain is mostly compact `SU(2)/S^2`, contraction, unburied linear readout; LLG precession `+0.75 pp`; no matched 10.45M GRU/Mamba/Transformer on the same 131M tokens. Blend fired on `72.8%` of tokens: BoolQ `55.7% → 57.3%`, HellaSwag `30.0% → 28.7%`. `h_ext` Zeeman pin untested as `.pbkc` injection. Multi-hop `100% / 95.31% / 90.63%` was harness-supplied.

### Altena-Works PCLQ / Kumiko / Muse

`research` (`t0/research_INDEX.md`) is a preprint shelf. Siblings: `negative-space`, `rper`, `hierarchical-session-memory`, `closed-loop-rsi`, `phase-cp-ecpbc` (Lean `quat_mul_assoc`), `prompt0-reversible-control`, `fourd`, `local-intervention-4d`, `bijective-patch-transformer`, `erlang-multilayer-excision`, `krylov-multilayer-adapter`, `tbcr`, `pclq`. Only `pclq` is a weight lattice.

PCLQ v1.0: *Polar-Coded Lattice Quantization: Sub-0.15 dB Shannon-Limit Weight Compression Without Entropy State Machines in Under One GPU-Hour* (EN/JA, 2026-12-31). Point `y_t = (4 q_t + p_t + 1/2) Δ_y`, `p_t = b_0 + 2 b_1`. Kernel `G_N = [[1,0],[1,1]]^{⊗ log2 N}`, `N = 16384 = G_4 ⊗ G_4096`. Proposition 1: `q_sym`, `p_s = b_0 ⊕ b_1`, `y = (−1)^{b_1} (4 q_sym + p_s + 1/2) Δ_y`. Dual-ended packet, 0 header, 0-ANS, 0-Mul. Lean 4.36.0, 0 `sorry`: `polar_g2_involution`, `dual_ended_zero_header_fit`, `fast10_lut_entry_sound`, `fast10_lut_disjoint_prefix`, `rle_zero_progress`, `msb_bitbuf64_refill_safe`, `dualps_int8_vnni_exact`. Preprint scope: those certify structure; gaps and GPU times are experimental.

Author table (3-seed, `786,432` w/rate, `24/24`, `ovf=0`): `N=16384`, `L=64` gaps `0.1607 / 0.1189 / 0.1315 / 0.1392 / 0.1652 dB` at `1.50 / 2.00 / 3.00 / 4.00 / 8.00 bpw`. They assign ~`1.53 dB` granular gain to the two polar bit-planes, and cite QuIP# `E_8` as the lattice they are not using. Quoted EXL3 v1.7.6: `0.5963 dB` at 4 bpw, `1.5591 dB` at 8 bpw.

Kumiko `krt` v4, `MODE_D_NP4P1`: `w = (4 c_4 + 2 ps − 31) + 4 dk_esc`. 18 Lean theorems claimed, not recompiled. Reported `sm_120`: `0.000000 dB`; `M=1` `16.11` / `15.17 tok/s` (ctx 128 / 12288); speculative `61.40 tok/s`.

HF card only, weights not pulled. `main`: `4.00514 bpw`, `L=16`, `N=16384`, `25,163,726,848` params, 52 layers, `11.733 GB`, `max_bit_diff = 0`. Other bitrates Planned or In progress. `eval_96`: BF16 KLD `0.017491` `[0.011573, 0.023408]`, dNLL `+0.005273`, top-1 `96.01%`. Overlay 18.47 MB: dNLL `+0.002181`, KLD `0.017603`.

### arXiv 2612.45457v1

Jana Rodriguez Hertz (SUSTech, `rhertz@sustech.edu.cn`). *A C^1-generic dichotomy: zero Lyapunov exponents or stable ergodicity.*

Theorem 1.1. A `C^1`-generic volume-preserving diffeomorphism of a closed connected manifold has every Lyapunov exponent zero a.e., or it is stably nonuniformly Anosov and stably Bernoulli. All-dimension stable form of Mañé–Bochi. Stably ergodic maps are `C^1`-dense in the volume-preserving maps that admit a dominated splitting. Hyperbolic alternative: the sign splitting extends continuously and the exponents stay uniformly off zero. Hypothesis: exponent sum is 0. No lattices, octonions, or language models.

## 2. Adversarial oracle scoreboard

Steelman that holds: Prop. 1 is an identity, `G_2` is an involution, a `p_s` partition does not move symbols, `e8_nearest` beats `Z^8`, `2 I` commutes with a plane rotation, `qmul` is associative, the Langevin generator is Hurwitz, one bias can flip one task and unflip another, and a concatenated label is readable.

| claim | verdict | function | executed number |
| --- | --- | --- | --- |
| Prop. 1 fold equals the odd-half grid | `[SURVIVED]` `prop1_identity` | `probe_pclq` | `prop1_max_abs = 0.0` (`n=4000`, `Δ=0.125`) |
| `p_s` split is distortion-neutral | `[SURVIVED]` `ps_split_distortion_neutral` | same | `split_symbol_max_abs = 0.0` |
| A global parity bit moves the point | `[SURVIVED]` `code_constraint_moves_point` | same | `parity_constraint_mse_lift = 3.90625e-06` |
| `G_2` butterfly is an involution | boolean, no verdict key | same | `g2_involution = true` |
| `E_8` granular gain is the polar/sphere Shannon machine | `[FALSIFIED]` `E8_equals_polar_shannon_machine` | `e8_nearest`, `shannon_gap_db` | `G_E8 = 0.07163240497912551`, `G_Z = 0.08337326583981078`, `E8_granular_gain_db = 0.6591728135036754`. Ceiling `10 log10(2πe/12) = sphere_granular_ceiling_db = 1.53293104213742`. Deficit `0.8737582286337446`. Scalar nearest 2.25 bpw: rate `2.321235095262768`, mse `0.060475223302234364`, `gap_db = 1.7910026197516409`, `delta = 0.85`. Falsifier: scalar gap > E8 gain and deficit > 0.5 dB |
| Sandwich exact; elementwise `rint` is not | measured | `probe_pclq` | `orthogonal_sandwich_max_abs = 8.881784197001252e-16`; `quantize_after_rotate_l2 = 0.7011214687088808` |
| Hadamard `Q_L` is the RoPE commutant | `[FALSIFIED]` `QL_is_rope_commutant` | `R(θ=0.7)` | `rope_commutant_scale = 0.0` on `diag(2,2)`. `rope_axis_commutator = 1.3665920856182572` on `diag(2, 0.5)`. `rope_score = 0.28`; Hadamard on `q` only `= -0.4879036790187178` |
| `MODE_D` fast alphabet collides (`dk_esc=0`) | not on this domain | `probe_pclq` | `mode_d_affine_injective_on_toy_alphabet = true` (`w = 4 c_4 + 2 ps − 31`, 32 symbols) |
| 4-way gap is non-associativity, not dimension | `[FALSIFIED]` `gap_is_nonassociativity_not_dimension` | `probe_router` | `dim_gap = 0.7190000000000001`. `n=6000`, chance `0.25`: `dim_linear_R3 = 0.2625`, `dim_linear_R4_S3_ambient = 0.2648333333333333`, `dim_linear_R8 = 0.9838333333333333` |
| Quaternion associator vanishes | `[SURVIVED]` `associator_vanishes_on_quaternions` | `associator(qmul)` | `quat_associator_max_abs = 2.220446049250313e-16` |
| Octonion product is non-associative | measured | `associator(omul)` | `oct_associator_rms = 0.4071728998069329` |
| Non-associativity still required after degree-3 features | `[FALSIFIED]` `nonassociativity_necessary_beyond_degree3_polynomials` | `centroid_acc` | `assoc_octonion_feature = 0.9185`, `assoc_quaternion_feature = 0.25133333333333335`, `assoc_linear_concat_24 = 0.2771666666666667`, `assoc_gap = 0.6671666666666667`. Decision reads multilinear coordinates |
| Commutator visible on `S^3` and on the quaternion subalgebra of `S^7` | `[SURVIVED]` `commutator_visible_to_both_S3_and_S7` | `commutator` | both `0.9181666666666667`. `complex_commutator_max_abs = 0.0`, `comm_complex_feature = 0.12366666666666666` |
| Tighter `L_eq` can raise bpb at frozen gain | `[SURVIVED]` `tighter_Leq_can_raise_bpb` | `probe_baoab` | IC short `L_eq = 0.5265765461192596`, radius `0.9244344752442746`, bpb `-0.0`, `beta_frozen = 53.47307513793393`. IC long `L_eq = 9.429354166833514e-05`, radius `0.009048236997361528`, bpb `2.552589020635161`. Ratio `5584.439154607448`. `spectral_abscissa = -0.75`, `trace = -1.5` |
| Refit of β undoes the sink | measured | `fit_beta` | `beta_refit = 5718.739529414256`, `bpb_refit_on_long_ic = -0.0` |
| Zeeman `h` inside the drift keeps the label | `[SURVIVED]` `zeeman_inside_drift_reverses_sign` | `baoab` | long `L_eq = 1.0477060185371718e-05`, radius `0.33634941233245386`, `bpb_zeeman_long = -0.0`. Frozen β on Zeeman means: `6.687021352452855e-08` |
| Shallow blend has opposite task signs | `[SURVIVED]` `shallow_blend_opposite_signs` | `blend_acc` | `α=0`: aligned `0.5`, opposed `1.0`. `α=0.73`: aligned `1.0`, opposed `0.0` |
| Plan accuracy is harness information | `[SURVIVED]` `plan_accuracy_is_harness_information` | `centroid_acc` | `plan_blind_acc = 0.27875`, `plan_given_acc = 1.0` |
| BAOAB lies in `Diff^1_vol` | `[FALSIFIED]` `baoab_inside_diff_vol` | generator trace | `volume_sum_of_exponents_would_be = 0.0`, `baoab_trace_one_coord = -1.5` |

No Golay code ran. The mse lift is one global flip of `b_0` plus the even-sum repair in `e8_nearest`.

`omul` is the Cayley–Dickson product (associator RMS `0.4071728998069329`). The BAOAB test against the paper is the trace, not a Cayley retraction. A skew generator has trace 0. Friction `γ=1.5` does not. No Cayley-map residual was emitted.

`[PARTIAL/FRAGILE]` is not an oracle enum. Use it for unreproduced author figures: PCLQ `0.1189–0.1652 dB`, Muse KLD `0.017491`, Kumiko `16.11 tok/s`, Arbiter1 `11,542.1 tok/s`, router `100%/95.15%`, glial AUROC, real-core `23.5×`. The toy matches I4a’s sign at another ratio (`5584×`, bpb `0 → 2.553`), not `0.01126 → 0.00048` or `0.6395 → 0.9115`.

## 3. Why-peel (T1–T4)

T1, headlines that fail. “`E_8` at 2.250 bpw is PCLQ’s Shannon machine”: granular `0.659 dB` vs sphere ceiling `1.533 dB`, deficit `0.874 dB`, and a 1-D entropy-coded scalar near 2.25 bpw is still `1.791 dB` off `D = σ^2 2^{-2R}`. The preprint already gives the `1.53 dB` granular piece to polar bit-planes and shaping to `q`. “`S^7` beats `S^3` because the associator is nonzero”: `dim_gap = 0.719` > `assoc_gap = 0.667`; ambient `R^4` scores `0.265`. “Equilibrium is the fluent state”: frozen β, bpb `0 → 2.553`. “BAOAB is the cocycle of 2612.45457”: `trace = -1.5`.

T2, structure. Hurwitz sink (radius `0.924 → 0.009`, `L_eq` ratio `5584`) when the label is only an initial condition. Commutator scores `0.918` on `qmul` and on the same pairs in `omul`; the complex commutator is `0`. Parity lifts mse by `3.9e-6`; a `p_s` partition lifts it by `0`. RoPE: scale commutator `0`, axis `1.367`, one-sided Hadamard `0.28 → -0.488`. Sandwich `8.9e-16` before `rint`, `0.701` after. Zeeman keeps radius `0.336` and bpb `0`. Blend has two signs. Plan is `0.279` blind and `1.0` given.

T3, friction. `@AUser0P`: no matched 10.45M GRU/Mamba/Transformer on 131M tokens; LLG precession `+0.75 pp`. The `72.8%` fire rate is the author’s; the oracle only shows `α=0.73` can help one bank and hurt the other. Zeeman `h` is not a `.pbkc` injection. `H^2`, `4π×T^3`, glial AUROC, Muse KLD, Kumiko tok/s, and Theorem 1.1 were not re-executed. `mode_d` injectivity excludes `dk_esc`.

T4, sieve. Keep the twelve `[SURVIVED]` / `[FALSIFIED]` rows in §2. Hold tok/s, silicon dB, AUROC, the 6,048-route percent, the real-core `23.5×`, and the `72.8%` fire rate as author reports. Drop three identifications: non-associativity as the 100%-vs-50% cause, E8 granular gain as PCLQ, BAOAB as a volume-preserving cocycle.

## 4. Exact-operator cross-pollination (Law 5)

Equalities of operators only.

1. `kernels#125` RoPE commutant is `R_{>0} × SO(2)` on one plane. `diag(2,2)` gives `rope_commutant_scale = 0`; `diag(2, 0.5)` gives `1.3665920856182572`. PCLQ `Q_L` (Hadamard blocks here) may hit `W` before rounding and is not in that commutant. One-sided use on `q` moves `q·k` from `0.28` to `-0.4879036790187178`. The same factor on both sides leaves the pre-quant score fixed (sandwich `8.88e-16`); `rint` moves it (`0.701`).

2. `siliquant` SphereMap v4 codes a radius and keeps a direction. `e8_nearest` is a Voronoi map. Second moments: `0.659 dB` (`Z^8 → E_8`) vs `1.533 dB` (sphere ceiling over `Z^8`). PCLQ’s granular piece is two polar bit-planes on a 1-D odd-half grid (`prop1_max_abs = 0`). SphereMap has no `p_s`-split. PCLQ has no shell. This oracle names no product order.

3. `continuum#116`. Abscissa `-0.75`, `trace = -1.5`: strict contraction, not a unitary cocycle. ULP-scale identities: Prop. 1 `0`, split `0`, quaternion associator `2.22e-16`, sandwich `8.88e-16`. Refitting β from `53.47` to `5718.74` returns bpb to `0`, so the label is the transient radius. A halt on `L_eq` alone drops it.

4. `spinorflow`. Commutators in `Im H` score `0.918` for `qmul` and for those pairs inside `omul`. The octonion associator (RMS `0.407`) is invisible to `qmul` (`2.22e-16`, accuracy `0.251`). `Spin(3)` can carry the commutator, not `[a,b,c]`. A degree-3 readout can, so that verdict is `[FALSIFIED]`. PCLQ `G_2` is the polar kernel over `F_2`. Router `G_2` is `Aut(O)`. `phase-cp-ecpbc` `quat_mul_assoc` matches the quaternion associator and says nothing about `omul`.

5. `PORTAL_LCM_SPECTRAL_WRITES_MAP.md`. Blend `α=0.73` flips aligned `0.5→1.0` and opposed `1.0→0.0` with the state untouched (readout channel; BoolQ-up / HellaSwag-down shape, not those sets). Zeeman `h` leaves radius `0.336`, bpb `0`, where IC-only memory falls to radius `0.009`, bpb `2.553`. `.pbkc` with `0` core bloat stays the readout channel until something writes `(s, v)`. Theorem 1.1 needs `trace Df = 0`; this generator has trace `-1.5`.

## 5. Dispositions

`ESCALATE_TO_PROVER`. One-plane RoPE commutant equals `R_{>0}·SO(2)`, witnesses `0` and `1.3665920856182572`. Sum of exponents on `Diff^1_vol` is 0, against `tr = -1.5`. Associator of `H` is zero and of `O` is not, with the negative corollary that a linear centroid on those coordinates already scores `0.9185` vs `0.277`.

`RE_ENTER_PORTAL_BAOAB_READOUT`. Matched 10.45M GRU/Mamba/Transformer on the same 131M tokens. Halt on label margin (`β` stuck at `53.47`, bpb `2.553`). Define `.pbkc` as a logit mix or as a force `h`; the two move fluency with opposite sign.

`RE_ENTER_PORTAL_PCLQ_COMMUTANT`. Only if `Q_L` hits one of `q` or `k` (`0.28 → -0.488`). The same factor on both sides leaves rounding as the only score change (`0.701`).

`HOLD_NO_PR`. No Lean, kernel, or SphereMap edit. E8 gain `0.659 dB` and deficit `0.874 dB` do not collect PCLQ’s author `0.12 dB`. `dim_linear_R8 = 0.984` already reads a label in the last four coordinates. `baoab_inside_diff_vol` is `[FALSIFIED]`, so Theorem 1.1 does not apply inside the friction step.

## 6. Close

File: `PORTAL_ARBITER1_PCLQ_ARXIV_MAP.md`. Oracle: `arbiter_pclq_oracle_out.txt`, `0.102 s`, seed `261245457`.

1. Prop. 1 and the `p_s` split survive (`0`, `0`). `E_8` is not that machine (`0.659 dB` granular vs `1.533 dB` sphere ceiling; scalar-near-2.25 gap `1.791 dB`).
2. Octonion non-associativity is real (`rms 0.407` vs quaternion `2.22e-16`) and is not the router gap (`dim_gap 0.719` > `assoc_gap 0.667`).
3. BAOAB tightens `L_eq` and can wipe a frozen-gain label (`ratio 5584`, bpb `0 → 2.553`) while sitting outside volume-preserving dynamics (`trace -1.5` vs exponent sum `0`), so arXiv 2612.45457v1 does not govern the core.
