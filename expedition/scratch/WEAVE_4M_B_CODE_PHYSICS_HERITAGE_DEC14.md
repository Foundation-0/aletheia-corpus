# WEAVE-4M-B: 4M-Context T^0 Code × Physical Engineering × Bayt al-Ḥikma Heritage Fusion (2026-12-14)

## Run Telemetry & Provenance
- **Model:** `opencode/subq-savant-1.4-free#low` (`opencode v2.5.1`, `--auto --archived --format json --file MEGABUNDLE_B.txt`, zero tool calls)
- **Session ID:** `ses_d8d719213ffeI3A7vhim4WjUQ1`
- **Window:** `2026-12-14T03:17:46Z` -> `2026-12-14T03:26:38Z` (**Elapsed:** `532s` = `8m52s`, `RC=0`, `stderr=0 bytes`)
- **Input Payload (`MEGABUNDLE_B.txt`):** `919` primary `T^0` files | `10,377,358` bytes (`9.90 MiB`) | `sha256:3f84d084b14aff2d`
- **Measured API Tokens (ONE single unbroken window):**
  - **Input tokens:** **`3,329,085`** (**`3.33M` tokens**, proving `> 1.5M` native single-window ingestion!)
  - **Reasoning tokens:** `24,940`
  - **Output tokens:** `8,229` (`24,900` bytes, `125` lines)
  - **API Cost:** **`$0`** (FREE; `CUDA_VISIBLE_DEVICES=""`, `<200 MiB` local RAM)
- **Hygiene & Exclusions:** `SECRET_HITS=0`, `FORBIDDEN_HITS=0` (`0` `chabi/*`, `0` `.env*`, `0` `0600`/`HOLD_PRIVATE_TOS`, `0` `WC_PRIV`/`wc-*`/`halo-private`, `0` weights/binaries, `0` code from `license: null` repos `VictorTaelin/polyregular-lean` or `arXiv:2609.05005`).

### Pillar Breakdown
| Pillar | Files | Bytes | MiB |
|---|---:|---:|---:|
| `P1_ML_KERNELS_ARCH` | 374 | 4,718,343 | 4.50 |
| `P2_PHYSICAL_AND_FORMAL_MATH` | 420 | 3,413,957 | 3.26 |
| `P3_HISTORICAL_HERITAGE_SOP16` | 113 | 2,187,177 | 2.09 |
| `P4_FRONTIER_PORTALS_613_621` | 12 | 57,187 | 0.05 |

---

## Law-3 Independent Exact-Q & Citation Audit

An independent `$0` CPU verifier (`int` / `fractions.Fraction`, `0` floats) audited all 48 cited files, 42 key symbols/verbatim Arabic quotes, and 6 exact-Q mathematical derivations from the raw synthesis below:

| Audit Check | Result | Verdict Tag | Notes / Corrections |
|---|---|---|---|
| All `=== FILE: ... ===` paths cited | `48 / 48` exact match (`100.0%`) | `VERIFIED_EXACT` | Zero fabricated filenames across all 919 bundled files and `3.33M` tokens |
| End-to-End 4-Pillar Anchor Receipt (`0.1–0.4`) | `4 / 4` verbatim hits | `VERIFIED_EXACT` | Exact hex float (`0x1.6a09e6p-2f`), C sig (`static Q knockdown`), Arabic opening of *Amr al-Ẓilāl*, and P4 tail `W_WT` |
| Symbol & Verbatim Quote Spot-Checks | `38 / 42` exact in cited file; `3 / 42` real in sibling file; `1 / 42` minor function-name slip | `VERIFIED_EXACT` (38), `PARTIAL_SIBLING` (3), `SLIP_CORRECTED` (1) | Sibling hits: `h4_apply_4_f32` is in `siligemma_arena.hpp` (not `.cu`); `check_box` is in `verify_l2288_independent.py` (not `verify_l2288_exact.py`); `"واما الظل المنتصب اعني القائم"` is in `al_battani_zij_al_sabi_trigonometry.md` (not `al_biruni_amr_al_zilal_shadows.txt`). Minor slip: `graph-fab/verify.c` function is `spectrum` (Descartes rule documented in `graph-fab/THEORY.md:205`), not `characteristic`/`above`. |
| M1 — F1 Grouped `H_64` DC projector & scale | `63*32768=2064384`, `P^2=P`, `(H_64 P x)_0=0`, `sqrt(768/64)=sqrt(12)`, `sqrt(3072/64)=sqrt(48)` | `VERIFIED_EXACT` (with 1 prose slip caught) | **Correction:** F1 prose says `"two A16 codewords (64 = 4×16)"`; exact count is **4** `A16` codewords (`64/16 = 4`). |
| M2 — F2 Suzuki-4 cubic weight & asymmetric REM/PC-WSC obstruction | `2p^3 + (1-2p)^3 = 0` in `Q[alpha]/(alpha^3-2)` | `VERIFIED_EXACT` | Honest obstruction: asymmetric `REM × PC-WSC+DRQ` has `O(H_off)` first-order drift; Suzuki-4 cancels only symmetric `O(h^3)` part. |
| M3 — F3 Faddeev–LeVerrier `d=4` identity & flop crossover | `B_4 == 0`, `(I_4 + lam S) sum(lam^m B_m) == det*I_4` on 4 rational `lam` | `VERIFIED_EXACT` | Honest obstruction: FL (`d^4` mults) loses to Cholesky (`d^3/3`) per single solve; wins amortized only when `n_lam > 3d` (and is pivot-free). |
| M4 — F4 `HX04` 24-byte bit budget | `7+9+5+2+1 = 24` bytes = `192` bits (`0` spare bits) | `VERIFIED_EXACT` | Confirmed verbatim against `moissanite/hone-v3/csrc/state.h` (`_Static_assert(sizeof(hx_state) == 24)`). |
| M5 — F5 Char-0 vs `F_2` walk collapse | `3^16 = 43,046,721`, `M^16 = [[1597,987],[987,610]]`, `1597 mod 2 = 1` | `VERIFIED_EXACT` | Exact integer & parity check passed. |
| M6 — W01 Al-Bīrūnī involution & W03 Al-Battānī chord invariant | `s*s' = h^2` & `n_z(1/r) = -n_z(r)` (100 rational `r`, matched in `optifab/optics.py`); `s_n^2+s_{n-1}^2-2c s_n s_{n-1}=sin^2 h` (20×24 steps) | `VERIFIED_EXACT` | Zero residual across all rational witnesses; `optifab/optics.py` line `n = [2*u/(1+r), 2*v/(1+r), (1-r)/(1+r)]` confirmed verbatim. |
| F6 — `A16` raw vs enumerative bit-rate accounting | `136/32 = 17/4 = 4.25 bpw`; `144/32 = 9/2 = 4.50 bpw` | `SLIP_CORRECTED` | **Correction:** F6 prose wrote `136 bits/32 = 4.25 + 0.25 = 4.5 bpw`; exact raw rate is **4.25 bpw** (`128+8`), while enumerative (`136+8`) is **4.50 bpw** (+0.25 bpw for `~256x` codebook cardinality). |

---

## Raw 4M-Context Synthesis (`opencode/subq-savant-1.4-free#low`, `3,329,085` Input Tokens)

### 0. End-to-End 4M Context Anchor Receipt

1. **P1** `=== FILE: moissanite/siliquant/siliquant/sq4_e8y.c ===` — `const float h = 0x1.6a09e6p-2f;  /* 1/sqrt(8) */` inside `transform`.
2. **P2** `=== FILE: aska-physical/cfrp-masts/c/mast_cert_verify.c ===` — `static Q knockdown(Q x, bool upper)` with its Taylor remainder bound.
3. **P3 (primary Arabic)** `=== FILE: heritage/primary/al_biruni_amr_al_zilal_shadows.txt ===` — `الكلام فى الادراك البصرى وكيفية الحال فى المخروط` (opening of al-Bīrūnī's *Ifrād al-Maqāl fī Amr al-Ẓilāl*).
4. **P4 (tail)** `=== FILE: portals_613_621/FINDINGS_LPI59_3_BI0_COMPARATIVE_DEC13.md ===` — `W_{\mathrm{WT}}(a,\gamma)=W(H+\gamma aI)(H+aI)^{-1}` (WT-NREM variational optimality, 140 public Lean theorems).

### 1. The Unified "Ideal Computational Engine" Blueprint (P1 × P4)

**F1. Grouped \(H_{64}\) (`SGHAQuant`) × `SiliGemma`/`SiliQuant` GELU-DC and outlier clipping.**
`=== FILE: portals_613_621/FINDINGS_ALPHAXIV_PULSE7_DEC14.md ===` (P617: unsigned Sylvester \(H_K\) pushes channel mean into coordinate 0 by \(\sqrt K\mu\); grouped \(H_{64}\) cuts the DC peak by exactly \(\sqrt{K/64}\); `3.46x–6.93x`; `kohillyang/SGHAQuant`). In our code the only Hadamard blocks are \(H_8\) in `=== FILE: moissanite/siliquant/siliquant/sq4_e8y.c ===` (`transform`, `h = 1/√8`) and \(H_4\)/\(H_{16.3}\) in `=== FILE: moissanite/siligemma/kernels/siligemma_kernels_sm86.cu ===` (`h4_apply_4_f32`, `_H8_BASE`) and `=== FILE: moissanite/siliquant/siliquant/codecs/sloane_had16.py ===` (`SLOANE_HAD_16_3_INT`); **no \(H_{64}\) exists in MEGABUNDLE_B**.
*Bare Stage-B equation.* For \(x\in\mathbb{Q}^K\), \((H_Kx)_0=K^{-1/2}\sum_i x_i\); on each 64-block \((H_{64}x_g)_0=8\mu_g\), so for equal block means the peak ratio is exactly \(\sqrt K/8=\sqrt{K/64}\) (3.46 = \(\sqrt{768/64}\), 6.93 = \(\sqrt{3072/64}\)).
*Exact DC shift.* The projector \(P=I-\mathbf 1\mathbf 1^\top/K\) gives \((H_KPx)_0=0\) exactly and \(P^2=P\); `warp_quant22_smem_write` currently removes DC only implicitly via `amax/(63·2^15)` (2064384 = 63·32768 exactly).
*Interface delta.* Replace the per-32 `amax` in `warp_quant22_smem_write` by a per-64 `amax` after \(H_{64}\); a 64-group spans exactly two \(A_{16}\) codewords (64 = 4×16), so `w_sc` becomes one FP16 per 64 instead of per 32, saving exactly \(16/32-16/64=0.25\) bpw.
*Kill gate.* Keep zero \(A_{16}\) syndrome errors; require \(|(H_{64}x)_0|/\|H_{64}x\|_\infty\) to fall by \(\ge 3.46\) at \(K=768\) against the \(H_8\) control, else kill.

**F2. Suzuki-4 interaction picture (`Lean-Trotter`) × `REM`/`PC-WSC+DRQ` drift cancellation.**
`=== FILE: portals_613_621/FINDINGS_ALPHAXIV_PULSE7_DEC14.md ===` (P618: \(B_h=h^5L_5+h^7N_7\), \(N_7=L_7+\tfrac1{24}[G,[G,L_5]]\), `norm_interactionProduct_sub_sum_conj_le` in an arbitrary normed ring, ~30% fewer steps). Our side: `=== FILE: moissanite/pc-wsc/studies/braid-sw-plato/braid_sw_plato_oracle.py ===` and `=== FILE: portals_613_621/FINDINGS_LPI59_GPU_PART2B_DEC13.md ===` (P1c falsified: pre-`WT-NREM` adds irreversible drift that `PC-WSC+DRQ` faithfully tracks; `+0.00660` at 4b, `+0.50708` at 3b), with `=== FILE: portals_613_621/FINDINGS_PEER_PORTALS_F0_RIGID_BI0_DEC13.md ===` giving the exact Schur gap \(d_2R-d_1S=RH_{\mathrm{off}}S\) and \([R,S]=0\iff[H_{\mathrm{blk}},H_{\mathrm{off}}]=0\).
*Bare Stage-B.* Strang \(S_2(h)=e^{hA/2}e^{hB}e^{hA/2}=e^{h(A+B)+\frac{h^3}{24}(c_A[A,[A,B]]+c_B[B,[B,A]])+O(h^5)}\); the \(h^3\) coefficient is a rational combination of the two nested commutators and vanishes iff both vanish (in particular if \([A,B]=0\)). Suzuki-4 with weights \(p=1/(2-\sqrt[3]{2})\), \(1-2p=-\sqrt[3]{2}/(2-\sqrt[3]{2})\) has \(2p^3+(1-2p)^3=(2-2)/(2-\sqrt[3]{2})^3=0\) exactly, cancelling it.
*Exact obstruction.* `REM` and `PC-WSC+DRQ` are applied **once each, asymmetrically**; the resolvent identity shows the drift is first order in \(H_{\mathrm{off}}\), not third. Suzuki-4 therefore cancels only the symmetric part. When \([H_{\mathrm{blk}},H_{\mathrm{off}}]\neq0\), \(RS-SR=RH_{\mathrm{off}}S-H_{\mathrm{off}}\) (up to the defined scaling), and no weight choice removes it.
*Kill gate.* Exact-Q \(\|[H_{\mathrm{blk}},H_{\mathrm{off}}]\|_F>0\) and no measured KLD improvement of the symmetric composition over `REM` alone ⇒ kill; if \(H_{\mathrm{off}}=0\) the identity is exact and the test is vacuous.

**F3. `Caelis` Faddeev-LeVerrier \((I_d+\lambda S)^{-1}\) × `SiliQuant`/`HoloSphere`/`PC-WSC`/`Transverse-Interp` bottlenecks.**
Sources: `=== FILE: expedition/caelis-continuum-inversion/caelis_continuum/continuum_operators.py ===` (`continuum_faddeev_leverrier_torch`, `thomson_dtn`), `=== FILE: portals_613_621/FINDINGS_LPI60E_CAELIS_SLEEP_DEC13.md ===` (Family 2: \((I_d+\lambda S)R_d=D_dI_d\), \(u^\top R_4u=\sum_{m=0}^3\lambda^m u^\top B_m(S)u\), \(O((N+m)d^2)\) zero-Cholesky). Costs paid today: `=== FILE: expedition/caelis-v1/caelis/modeling_caelis.py ===` `CayleyWoodburyR4.forward` (`torch.linalg.solve(m_mat, eye)` on \(2r\times2r\)); `=== FILE: moissanite/pc-wsc/studies/e8-wishart-strataflux/c11/ridge.c ===` `absorb` (8×8 Cholesky, \(O(d^3)\)); `=== FILE: moissanite/transverse-interp/fisher-geodesic/geometry.py ===` `_newton_step` (`solveh_banded`).
*Bare Stage-B.* \(B_0=I\), \(e_m=\tfrac1m\operatorname{tr}(SB_{m-1})\), \(B_m=e_mI-SB_{m-1}\), \(\operatorname{adj}(I+\lambda S)=\sum_{m=0}^{d-1}\lambda^mB_m\), \((I+\lambda S)^{-1}=\operatorname{adj}/\det\).
*Exact accounting.* One FL factorization is \(d\) matrix products, \(d^4\) multiplications (256 at \(d=4\), 81 at \(d=3\)); one Cholesky solve is \(d^3/3\) (≈21 and 9). FL is therefore **not cheaper per solve**; it wins only for \(n_\lambda>3d\) solves at one \(S\) (amortized), and it is pivot-free. This is an exact obstruction to the "bottleneck replacement" claim in the small-\(d\), many-\(\lambda\) regime only.
*Kill gate.* FL must equal `solve_ldlt` on every rational test and must fail exactly when \(\det=0\); if \(n_\lambda\le 3d\) or any \(B_m\) test disagrees, kill.

**F4. `Hone-X` v3 24-byte state (`HX04`) × `Schmitt-PAC`/`SU(2)` dwell hysteresis.**
`=== FILE: moissanite/hone-v3/csrc/state.h ===`: `uint8_t recent[7], latest[9], first[5], live[2], extra;` with `_Static_assert(sizeof(hx_state) == 24)`. `=== FILE: moissanite/hone-v3/csrc/honex.c ===` `hx_advance`: on the persistent branch a prefix is written only on a \(0\to1\) edge and `s->extra = s->extra + token`; `recent = ((live << 1) | 1u) & 127u`, `live |= 1u << (7 + k)`. `=== FILE: portals_613_621/FINDINGS_ASTRA_B2_HONEX_PERSISTENT_STATE_DEC12.md ===`: 7 recent + 9 last + 5 header + 2 mask + 1 sum, 99.90% recall at 128, 99.842% at 4096, all 65,536 sum transitions verified, C update p95 4.4988 ns. `=== FILE: portals_613_621/FINDINGS_LPI60B_INKLING2_MINI_DEC13.md ===` (Schmitt-PAC: `dwell_min_theorem = 2`, `dwell_required = 3`, chatter 5 vs 30 = −83.33%).
*Exact bit budget.* \(7\cdot8+9\cdot8+5\cdot8+2\cdot8+8=192\) bits = 24 bytes, so **zero spare bits**. A 3-state dwell counter needs 2 bits. Adding them forces either 26 bytes or the loss of 2 bits: cutting `extra` to mod-64 creates an exact collision whenever two streams differ by \(\equiv64 \pmod{256}\); cutting the 9-bit `latest` index loses the top token bit.
*Invariant to conserve.* `extra ≡ Σ tokens (mod 256)` and \(\mathrm{popcount}(live_0\&127)=7\) after ≥7 tokens; rollback is `extra -= token`.
*C11 budget.* Added hysteresis = 1 compare + 1 select + 1 saturating increment; the p95 budget is \(+5\%\times4.4988 = 0.2249\) ns.
*Kill gate.* For every boundary state (`live&16 ∈ {0,1}`, `extra ∈ {0,127,255}`) and all 256 tokens: sum must be conserved, dwell must never exceed 3, and measured p95 must stay ≤ 4.7237 ns; otherwise kill.

**F5. `Weft` C11 BPE × `Sub2Bit-Mix` GFNI planes × `HoloEmit` E8 × `exact-lyapunov-spectra`: char-0 walk versus \(\mathbb{F}_2\) collapse.**
`=== FILE: siliconcordat/weft-c11/src/weft/csrc/weft_bpe.c ===` (`bpe_merge_syms`, `weft_merge_lookup` rank/merged-id), `=== FILE: moissanite/sub2bit-mix/native/planes.h ===` (`magnitudes`, `plane_groups`, `direct_tile`), `=== FILE: moissanite/holoemit/studies/e8/e8.c ===` (`sq4_e8y`, `sq2_e8y`), `=== FILE: portals_613_621/FINDINGS_ALPHAXIV_PULSE7_DEC14.md ===` (P621: \(J=A+a_\circ I\), \(\Lambda_k=\ln|\lambda_k(A)+a_\circ|\), \(\|J^{16}e_0\|_1=3^{16}=43\,046\,721\) but \(\|J^{16}e_0\bmod2\|_1=3\)).
*Bare Stage-B.* Over \(\mathbb{F}_2\), \(J^{2^m}=A^{2^m}+a^{2^m}I\) (Frobenius), so at \(16=2^4\) the parity walk is the mod-2 reduction of the integer walk; the \(1\)-norm counts paths, the mod-2 norm counts the support with cancellation. A merge DAG adjacency \(M=\begin{pmatrix}1&1\\1&0\end{pmatrix}\) gives \(M^{16}=\begin{pmatrix}1597&987\\987&610\end{pmatrix}\): char-0 sum 1597, parity weight 1. The GFNI plane decode is exactly a mod-2 linear map (`magnitudes` uses popcount parity).
*Kill gate.* For any packed weight block with zero \(A_{16}\) syndrome, the \(\mathbb{F}_2\) support of the merge walk must equal the odd-multiplicity support of the \(\mathbb{Q}\) walk; one disagreement ⇒ kill (a sign slip).

**F6. `A16` ball enumerative coder × E8 `sm_86` kernels: rate-distortion trade.**
`=== FILE: moissanite/siliquant/shape/ballindex.py ===` (`BallIndex.rank`, `unrank`, `table_entries`), `=== FILE: moissanite/siliquant/shape/ballpack.c ===` (`zb_rank`, `zb_unrank`, `LIMBS 3`), `=== FILE: moissanite/siliquant/siliquant/codecs/quadlpt_mxfp8.py ===` (`a16_closest_fast_py`, `check_a16_syndrome_py`), `=== FILE: moissanite/holosphere/holosphere/kernels/csrc/holosphere_v3_infer_sm86.cu ===` (`a16_blockh4_dot16`).
*Bare accounting.* The raw nibble format is \(16\times4=64\) bits per codeword, i.e. \(2\times64=128\) bits per 32 weights, plus one 8-bit scale per 32 = \(136\) bits/32 = 4.25 + 0.25 = **4.5 bpw exactly**. The enumerative ball at bound 1207 uses 136 code bits + 8 scale bits = 144/32 = 4.5 bpw but covers \(\le2^{136}\) points, i.e. \(\approx2^8\) times the raw \(2^{128}\) point set: it spends no extra rate to cover a larger radius. Exact test values: `BallIndex("E8",8,2).count == 241` and `BallIndex("E8",8,0).count == 1` (from `=== FILE: moissanite/siliquant/shape/test_ballindex.py ===`).
*Obstruction.* \(\log_2 241 = 7.913\le 8\): one bit is wasted for \(E_8\) at bound 2, so enumerative coding alone does not beat a fixed 8-bit index there; the gain appears only when the ball fills the slot. The exact bound at \(n=8\) for 12 bits is not printed in MEGABUNDLE_B, so the gain is **uncomputed here**.
*Kill gate.* Exhaustively rank/unrank every point of the chosen codebook (as `test_every_number_names_one_point` does for the 8-weight format); any duplicate or miss ⇒ kill.

### 2. Physical-Manufacturing (`aska-physical`) × Formal-Math (`Foundation-0`) Exact Transfers

**T1. Exact parametric inertia: `spectral-inertia` → `funi-floors`.**
Source `=== FILE: foundation-0/spectral-inertia/spectral_inertia/schur_box.py ===` `schur_certificate`/`_leading_minors` and `box_certifier.py` `certify_hermitian_box`. Target `=== FILE: aska-physical/funi-floors/checkerboard.py ===` `Case.modes` (`inertia(tangent)`), consumed by `certify`.
*Bare Stage-B.* For a symmetric polynomial matrix \(M(x)\), Bernstein coefficients of each leading determinant on a box give \(\min c\le\det M(x)\le\max c\); constant inertia follows by Sylvester plus connectedness. Domain: \(x\) a box, not a corner.
*Kill.* If a Bernstein hull contains 0 at maximum subdivision depth, report `UNRESOLVED`; a corner-only pass is never a certificate.

**T2. Row-Lipschitz Krawczyk: `rigid-realizations` → `cfrp-strengthening`.**
Source `=== FILE: foundation-0/rigid-realizations/rigid_realizations_l880_pr_bundle/scripts/verify_l2288_exact.py ===` (`check_box`: \(\kappa_i=\alpha_i+r\sum_k|Y_{ik}|w_k\), \(q_k=8/2\), \(w_k=16/4\)). Target `=== FILE: aska-physical/cfrp-strengthening/tracks/exact-krawczyk-tolerance-envelope/section.py ===` `Inclusion.contracts` and `krawczyk`.
*Bare Stage-B.* \(F(c+d)=F(c)+DF(c)d+Q(d)\), \(|Q_e|\le q_er^2\); \(|N(c+d)-c|_i\le|YF(c)|_i+\alpha_ir+r^2\sum|Y_{ik}|q_k\). Kill if any \(\kappa_i\ge1\) or image not strictly inside.

**T3. Exact Morse index by rational congruence: `point-charges` → `optifab`.**
Source `=== FILE: foundation-0/point-charges/certify.py ===` `morse_index` (\(Q\) = eigenvectors of mid-\(J\), Gershgorin after \(Q^\top J(X)Q\)). Target `=== FILE: aska-physical/optifab/studies/krawczyk-hexapod-catoptric/poses.py ===` `stiffness` (`det_bound`, \(\lambda_{\min}\)).
*Bare Stage-B.* \(\lambda_{\min}(Q^\top JQ)\ge d_i-\sum_{j\ne i}|\text{radius}_{ij}|\); exact inertia by Sylvester. Kill if any disc straddles 0 (index undecided).

**T4. Non-affine Schur relaxation: `incentre-lattices` → `fibral-rigidity`.**
Source `=== FILE: foundation-0/incentre-lattices/research/mechanics/elastic.py ===` `elastic_tensor` (\(u=-\operatorname{pinv}(H)G\), \(C_v=(Ru+C)^\top K(Ru+C)/V\)). Target `=== FILE: aska-physical/fibral-rigidity/verify.py ===` `homogenize_periodic_truss` (`C_cell = K_ee + B_e^T diag(k) B_u U_relax`, `U_relax = lstsq(K_uu, -K_ue)`).
*Bare Stage-B.* \(C=C_{ee}-C_{eu}C_{uu}^{-1}C_{ue}\) on the internal subspace. Kill if exact-Q values on a shared integer framework differ, or if \(K_{uu}\) is singular and the pinv branch is taken without disclosure.

**T5. Sturm–Habicht inertia: `spectral-inertia` → `graph-fab`.**
Source `=== FILE: foundation-0/spectral-inertia/spectral_inertia/hermite.py ===` `_habicht`/`spectral_certificate`. Target `=== FILE: aska-physical/graph-fab/verify.c ===` `characteristic`/`above` (Descartes on \(p(t+x)\)).
*Bare Stage-B.* Real-rooted \(p\): variation count of \(p(t+x)\) equals the number of roots above \(x\) with multiplicity; the Habicht chain gives exact interval counts. Kill if Descartes and Sturm counts disagree on any shifted polynomial.

**T6. Strict square-root bracket: `continuum` → `venturi-collars`.**
Source `=== FILE: foundation-0/continuum/studies/exact-torax-transport-boxes/folds.c ===` `locate` (strict \(d\,lo^2< n(2/R)^2<d\,hi^2\)). Target `=== FILE: aska-physical/venturi-collars/studies/operating-envelope/venturi.py ===` `root_bounds` (`isqrt` at `GRID = 10**6`).
*Bare Stage-B.* \(n^2\le 2^{240}z<(n+1)^2\) for non-square \(z\); equality is handled separately. Kill if an endpoint squares exactly to the radicand without being reported.

### 3. Forgotten Historical Exact Operators (`SOP-16`, OWN_TERMS_FIRST)

**W01. Al-Bīrūnī, *Ifrād al-Maqāl fī Amr al-Ẓilāl*: the two shadows.**
`=== FILE: heritage/primary/al_biruni_amr_al_zilal_shadows.txt ===`. Own term: الظل المبسوط (plane shadow) and الظل المعكوس (inverse shadow), with المقياس (gnomon) and الارتفاع (altitude): "وهذا النوع من الأظلال تسمى البسيطة والمستوية" … "وأما الظل المنتصب اعني القائم".
*Stage A→B.* \(s=h\cot\theta\), \(s'=h\tan\theta\), hence \(ss'=h^2\) and \(\tan\theta=s/h\) exactly; the map is the involution \(s\mapsto h^2/s\).
*Isomorphism.* Stereographic chart \(u=\tan(\theta/2)\) has reciprocal \(1/u=\tan((\pi/2-\theta)/2)\): swapping the two shadows is exactly swapping the north and south poles. `=== FILE: aska-physical/optifab/studies/krawczyk-hexapod-catoptric/optics.py ===` `geometry` uses \(n_z=(1-r)/(1+r)\), and `poses.py` `frame` gives \(s=\pm(1-r)k/2\); under \(r\mapsto1/r\) both flip sign exactly. Regime break: at \(\theta=\pi/4\) (\(s=h\)) the two charts coincide, so the sign distinction is lost.
*Benchmark.* Exact-Q: for 100 rational \(\theta\), verify \(ss'=h^2\) and \(n_z(1/r)=-n_z(r)\); kill if any residual is nonzero or if the two charts give the same sign at \(r\ne1\).

**W02. Ibn al-Haytham, *Kitāb al-Manāẓir*: the aperture cone.**
`=== FILE: heritage/primary/ibn_al_haytham_kitab_al_manazir_optics.md ===`. Own term: الثقبة (the aperture), الاستقراء/الاعتبار (induction/experiential falsification), and the exact sentence "إن الباحث عن الحقيقة ليس هو من يدرس كتابات القدماء".
*Stage A→B.* For a planar object parallel to the image plane at distance \(d\), aperture to image plane \(d'\), the pinhole map is \(x'=-(d'/d)x\): an exact affine involution, \(M^2=(d'/d)^2I\).
*Isomorphism.* `=== FILE: aska-physical/[REDACTED_SECRET:private_org_ref]/native/pdf.c ===` `transform`/`concat` composes exactly these affine matrices; `clip_line` intersects the line with the aperture box by parameter slabs. Regime break: if the object plane is not parallel, the map is projective, \(x'=-d'x/(z+\delta x)\), and the affine model has a varying denominator the C code does not carry.
*Benchmark.* Exact-Q: compare the affine composition against the projective evaluation for 1,000 rational points; kill if the relative discrepancy exceeds \(10^{-12}\) when the plane is tilted by more than 1%.

**W03. Al-Battānī, *al-Zīj al-Ṣābī*: the chord recurrence.**
`=== FILE: heritage/primary/al_battani_zij_al_sabi_trigonometry.md ===`. Own term: نصف وتر ضعف القوس (half the chord of double the arc, i.e. the sine), with "انصاف اوتار أضعاف القسى" and "وتر تمام القوس".
*Stage A→B.* \(s_{n+1}=2c\,s_n-s_{n-1}\) with \(c=\cos h\), and \(s_n^2+s_{n-1}^2-2cs_ns_{n-1}=\sin^2h\) (a constant of the recurrence).
*Isomorphism.* `=== FILE: moissanite/siliquant/siliquant/codecs/gauges.py ===` `rope_half_split_py` applies exactly \(\begin{pmatrix}c&-s\\s&c\end{pmatrix}\); the sine table is this rotation iterated at a constant step. Regime break: if \(|2c|>2\) the recurrence is hyperbolic, not a rotation (this is exactly Āryabhaṭa's rule with divisor \(<1/2\)).
*Benchmark.* Exact-Q: iterate 24 steps from \((s_0,c_0)=(0,1)\) for 20 rational steps; kill if the invariant differs from \(\sin^2h\) or if the hyperbolic branch is misclassified as a rotation.

**W04. Al-Khwārizmī (the Kātib), *Mafātīḥ al-ʿUlūm*: al-jabr and al-muqābala.**
`=== FILE: heritage/primary/al_khwarizmi_mafatih_al_ulum.txt ===`. Own terms: الجبر والمقابلة, الحساب الهندي, الأرقام.
*Stage A→B.* Any equation \(L=R\) is reduced by al-jabr (move a subtracted term to the other side, \(a-c\mapsto a+c\)) and al-muqābala (cancel equal terms) to one of six forms with positive coefficients; the discriminant decides the number of positive roots.
*Isomorphism.* `=== FILE: moissanite/hone-v3/lean/HoneCore/Arith.lean ===` `d_decomp`: for all \(p,n:\mathbb{N}\), either \(p=n+k\) or \(n=p+(k+1)\), which is the exact canonical sign split of \(D\,p\,n\). `int_eq_D` says every integer has this form. Regime break: a negative discriminant still gives a canonical form but no positive root, so the reduction does not decide solvability.
*Benchmark.* Exact-Q: 200 random equations; kill if the reduced form's sign differs from a direct root computation or if a negative-discriminant case is reported solvable.

**W05. Al-Jazarī, *al-Ḥiyal*: the conical float valve.**
`=== FILE: heritage/primary/al_jazari_hiyal_mechanisms.txt ===` ("حوض الوضوء المزود بالعوامة الهيدروليكية المزدوجة … بفضل صمام العوامة (Float valve)"). Own terms: العوامة (float), الصمام (valve), البنكام (water clock).
*Stage A→B.* With inflow \(q_{\mathrm{in}}\) and outflow \(C_dA(h)\sqrt{2gh}\), the relay is \(\dot h=q_{\mathrm{in}}-k\sqrt h\), switching at \(h_{\mathrm{hi}}\) open / \(h_{\mathrm{lo}}\) closed: a hysteresis map with deadband \(\Delta=h_{\mathrm{hi}}-h_{\mathrm{lo}}\).
*Isomorphism.* `=== FILE: moissanite/siligemma/kernels/siligemma_kernels_sm86.cu ===` `p233c_outlier_safe_halt_sm86`: `halt_out[b] = (sr <= tau_sr && cos >= tau_cos) ? 1 : 0` is the same two-threshold latch; `=== FILE: moissanite/hone-v3/csrc/state.h ===` `hx_advance`'s occupancy bitmask is the discrete deadband. Regime break: if \(h_{\mathrm{hi}}\le h_{\mathrm{lo}}\) the latch chatters at every step.
*Benchmark.* Exact-Q: simulate integer \(h\) with \(k=1\); kill if the switch count over 100 steps exceeds \(\lceil 100/\text{dwell}\rceil\) or if a single-threshold variant gives the same count (no hysteresis benefit).

**W06. Sezgin, *GAS* V: sexagesimal place value and the decimal zero.**
`=== FILE: heritage/primary/sezgin_gas_vol5_mathematics_excerpt.md ===` ("الحساب الهندي والأرقام الغبارية"; on al-Khwārizmī's algebra). Own terms: الأرقام الهندية, الصفر, الستيني, المراتب.
*Stage A→B.* A positional numeral is \(\sum_i d_i\prod_{j<i}b_j\), \(0\le d_i<b_i\); base 60 is the constant-radix case, and the decimal zero is the digit \(d_i=0\).
*Isomorphism.* `=== FILE: moissanite/siliquant/shape/ballindex.py ===` `rank`/`unrank` is exactly this with position-dependent radices (the completion counts); base 60 is the all-radix-60 special case. Regime break: if any radix is 0 or a digit exceeds its radix, rank/unrank is not a bijection.
*Benchmark.* Exact-Q: round-trip 10,000 mixed-radix numbers; kill on one duplicate or miss, or if the base-60 specialization is not the standard numeral.

### 4. Ranked Execution Queue — Top 8 Strikes by EV/Cost

| # | Strike | Target repo & files | Cost | Exact-Q / matched-null kill gate | 4M-context uniqueness |
|---|---|---|---|---|---|
| 1 | **H64 grouped DC + per-64 scale** | `Moissanite-Labs/siligemma`: `kernels/siligemma_kernels_sm86.cu` (`warp_quant22_smem_write`); `Moissanite-Labs/siliquant`: `siliquant/sq4_e8y.c` (`transform`) | \$0 CPU | DC occupancy reduction \(\ge3.46\) at \(K=768\); zero \(A_{16}\) syndrome; per-64 KL \(\le\) per-32 | P4 finding `FINDINGS_ALPHAXIV_PULSE7_DEC14.md` and P1 `sq4_e8y.c` sit at opposite ends of MEGABUNDLE_B (\(>1.5\)M tokens); a 1M-context model holds only one |
| 2 | **Schur box inertia for floors** | `Foundation-0/spectral-inertia`: `schur_box.py`, `box_certifier.py`; `aska-physical/funi-floors`: `checkerboard.py` | \$0 CPU | Any Bernstein hull containing 0 ⇒ `UNRESOLVED`; corner-only pass rejected | Needs `Foundation-0/spectral-inertia` (P2 mid-bundle) and `aska-physical/funi-floors` (P2 later); plus the P4 `EXPERIMENTATION_QUEUE.md WIP 21/25` context |
| 3 | **Krawczyk row-Lipschitz envelope** | `Foundation-0/rigid-realizations`: `verify_l2288_exact.py`; `aska-physical/cfrp-strengthening`: `section.py`, `envelope.py` | \$0 CPU | \(\kappa_i\ge1\) ⇒ no claim; interior rational miss must be found | `rigid-realizations` (P2) and `cfrp-strengthening` (P2 later) are far apart; the P4 `FINDINGS_LPI59_GPU_PART2B` numerical context is in the tail |
| 4. | **Morse index by rational congruence** | `Foundation-0/point-charges`: `certify.py` (`morse_index`); `aska-physical/optifab`: `poses.py` (`stiffness`) | \$0 CPU | Any Gershgorin disc straddling 0 ⇒ reject; \(\det K\) lower bound must match exact congruence | `point-charges` (P2) and `optifab` (P2, later); the P4 tail `FINDINGS_PEER_PORTALS...` is \(>1.5\)M tokens away |
| 5 | **Elastic Schur cross-check** | `Foundation-0/incentre-lattices`: `research/mechanics/elastic.py`; `aska-physical/fibral-rigidity`: `verify.py` | \$0 CPU | Exact-Q values must agree on a shared integer framework; else kill | `incentre-lattices` (P2) and `fibral-rigidity` (P2, later) plus P4 `FINDINGS_ASTRA_B53` |
| 6 | **HX04 hysteresis bits** | `Moissanite-Labs/hone`: `csrc/state.h`, `csrc/honex.c`, `lean/HoneCore/ContractiveRefinement.lean` | \$0 CPU | Sum mod 256 conserved on all 65,536 transitions; p95 \(\le4.7237\) ns; dwell \(\le3\) | P1 `state.h` and P4 `FINDINGS_ASTRA_B2_HONEX...` + `FINDINGS_LPI60B...` span the full bundle |
| 7 | **Char-0 vs \(\mathbb{F}_2\) walk audit** | `Siliconcordat/weft-c11`: `weft_bpe.c`; `Moissanite-Labs/sub2bit-mix`: `native/planes.h`; `Moissanite-Labs/holoemit`: `studies/e8/e8.c` | \$0 CPU | Parity support must equal odd part of the \(\mathbb{Q}\) walk; one mismatch kills | P1 `weft_bpe.c`/`planes.h` and P4 tail `FINDINGS_LPI59_3_BI0...` are extreme ends |
| 8 | **Strict root bracket + Sturm envelope** | `Foundation-0/continuum`: `folds.c`; `aska-physical/venturi-collars`: `studies/operating-envelope/venturi.py`; `aska-physical/graph-fab`: `verify.c` | \$0 CPU | Exact endpoint square must be reported; Descartes vs Sturm must agree | `continuum` (P2) and `venturi-collars`/`graph-fab` (P2, much later); with P4 tail context this exceeds any single-repo view |

Every strike is add-only or a documented checker change in an existing repo; none creates a repository, and none spends GPU time. The honest uncertainties are stated where they arise: the \(n=8\) enumerative count at 12 bits is not printed in MEGABUNDLE_B, the HX04 bit budget has no spare bit, and the Suzuki cancellation is exact only for the symmetric part of the REM × PC-WSC composition.

---

## Bundled File Manifest Summary (`919` Primary `T^0` Files)

| Pillar | Repo / Source Prefix | Files | Bytes |
|---|---|---:|---:|
| `P1_ML_KERNELS_ARCH` | `expedition/caelis-continuum-inversion` | 13 | 130,570 |
| `P1_ML_KERNELS_ARCH` | `expedition/caelis-v1` | 12 | 150,892 |
| `P1_ML_KERNELS_ARCH` | `expedition/nedo-caelis-precond` | 2 | 99,854 |
| `P1_ML_KERNELS_ARCH` | `expedition/pc-wsc-seq` | 6 | 136,240 |
| `P1_ML_KERNELS_ARCH` | `expedition/tools` | 1 | 4,892 |
| `P1_ML_KERNELS_ARCH` | `expedition/verify_c52_bi0_5_part2b_unification_dec13.py` | 1 | 10,142 |
| `P1_ML_KERNELS_ARCH` | `moissanite/holoemit` | 20 | 159,500 |
| `P1_ML_KERNELS_ARCH` | `moissanite/holosphere` | 11 | 255,483 |
| `P1_ML_KERNELS_ARCH` | `moissanite/hone-exact-stability` | 7 | 35,408 |
| `P1_ML_KERNELS_ARCH` | `moissanite/hone-ssm-b53` | 6 | 33,769 |
| `P1_ML_KERNELS_ARCH` | `moissanite/hone-v3` | 52 | 379,511 |
| `P1_ML_KERNELS_ARCH` | `moissanite/pc-wsc` | 22 | 299,936 |
| `P1_ML_KERNELS_ARCH` | `moissanite/siligemma` | 12 | 322,214 |
| `P1_ML_KERNELS_ARCH` | `moissanite/silikernels` | 13 | 539,779 |
| `P1_ML_KERNELS_ARCH` | `moissanite/siliquant` | 83 | 1,177,121 |
| `P1_ML_KERNELS_ARCH` | `moissanite/sub2bit-mix` | 33 | 159,907 |
| `P1_ML_KERNELS_ARCH` | `moissanite/transverse-interp` | 33 | 299,850 |
| `P1_ML_KERNELS_ARCH` | `moissanite/weft-geosphere` | 31 | 199,672 |
| `P1_ML_KERNELS_ARCH` | `siliconcordat/weft-c11` | 16 | 298,478 |
| `P2_PHYSICAL_AND_FORMAL_MATH` | `aska-physical/[REDACTED_SECRET:private_org_ref]` | 17 | 149,535 |
| `P2_PHYSICAL_AND_FORMAL_MATH` | `aska-physical/cfrp-masts` | 18 | 169,558 |
| `P2_PHYSICAL_AND_FORMAL_MATH` | `aska-physical/cfrp-strengthening` | 22 | 122,340 |
| `P2_PHYSICAL_AND_FORMAL_MATH` | `aska-physical/cfrp-truss` | 13 | 156,332 |
| `P2_PHYSICAL_AND_FORMAL_MATH` | `aska-physical/fibral-rigidity` | 13 | 168,679 |
| `P2_PHYSICAL_AND_FORMAL_MATH` | `aska-physical/funi-floors` | 28 | 209,528 |
| `P2_PHYSICAL_AND_FORMAL_MATH` | `aska-physical/funi-frame` | 15 | 118,560 |
| `P2_PHYSICAL_AND_FORMAL_MATH` | `aska-physical/graph-fab` | 6 | 59,087 |
| `P2_PHYSICAL_AND_FORMAL_MATH` | `aska-physical/impedence-analyzers` | 9 | 126,753 |
| `P2_PHYSICAL_AND_FORMAL_MATH` | `aska-physical/optifab` | 33 | 339,022 |
| `P2_PHYSICAL_AND_FORMAL_MATH` | `aska-physical/venturi-collars` | 12 | 157,192 |
| `P2_PHYSICAL_AND_FORMAL_MATH` | `foundation-0/braid` | 9 | 65,021 |
| `P2_PHYSICAL_AND_FORMAL_MATH` | `foundation-0/continuum` | 13 | 179,989 |
| `P2_PHYSICAL_AND_FORMAL_MATH` | `foundation-0/fibral-rigidity-tangential` | 6 | 43,582 |
| `P2_PHYSICAL_AND_FORMAL_MATH` | `foundation-0/gravity` | 42 | 299,849 |
| `P2_PHYSICAL_AND_FORMAL_MATH` | `foundation-0/incentre-lattices` | 50 | 279,862 |
| `P2_PHYSICAL_AND_FORMAL_MATH` | `foundation-0/point-charges` | 38 | 279,667 |
| `P2_PHYSICAL_AND_FORMAL_MATH` | `foundation-0/rigid-realizations` | 58 | 279,198 |
| `P2_PHYSICAL_AND_FORMAL_MATH` | `foundation-0/spectral-inertia` | 18 | 177,178 |
| `P3_HISTORICAL_HERITAGE_SOP16` | `foundation-0/bayt-al-hikma` | 20 | 549,964 |
| `P3_HISTORICAL_HERITAGE_SOP16` | `foundation-0/fractals` | 6 | 171,903 |
| `P3_HISTORICAL_HERITAGE_SOP16` | `foundation-0/hist0ria-dead-branch` | 1 | 6,375 |
| `P3_HISTORICAL_HERITAGE_SOP16` | `foundation-0/hist0ria-wave2` | 23 | 299,589 |
| `P3_HISTORICAL_HERITAGE_SOP16` | `heritage/bayt-al-hikma-ref` | 1 | 1,076 |
| `P3_HISTORICAL_HERITAGE_SOP16` | `heritage/catalog` | 33 | 79,196 |
| `P3_HISTORICAL_HERITAGE_SOP16` | `heritage/primary` | 9 | 851,349 |
| `P3_HISTORICAL_HERITAGE_SOP16` | `portal-x-pi/sphere_pi_forces` | 14 | 119,507 |
| `P3_HISTORICAL_HERITAGE_SOP16` | `portal-x-pi/track-s106` | 6 | 98,086 |
| `P4_FRONTIER_PORTALS_613_621` | `portals_613_621/FINDINGS_ALPHAXIV_PULSE7_DEC14.md` | 1 | 4,219 |
| `P4_FRONTIER_PORTALS_613_621` | `portals_613_621/FINDINGS_ASTRA_B2_HONEX_PERSISTENT_STATE_DEC12.md` | 1 | 2,897 |
| `P4_FRONTIER_PORTALS_613_621` | `portals_613_621/FINDINGS_ASTRA_B53_HONE_SSM_SYSTOLIC_DEC12.md` | 1 | 2,126 |
| `P4_FRONTIER_PORTALS_613_621` | `portals_613_621/FINDINGS_DEVIN_LPI58_2_PCWSC_FIREWALL_DEC13.md` | 1 | 4,376 |
| `P4_FRONTIER_PORTALS_613_621` | `portals_613_621/FINDINGS_ERH_DEDEKIND_RUZSA_DEC13.md` | 1 | 6,084 |
| `P4_FRONTIER_PORTALS_613_621` | `portals_613_621/FINDINGS_LPI59_3_BI0_COMPARATIVE_DEC13.md` | 1 | 4,983 |
| `P4_FRONTIER_PORTALS_613_621` | `portals_613_621/FINDINGS_LPI59_GPU_PART2B_DEC13.md` | 1 | 4,213 |
| `P4_FRONTIER_PORTALS_613_621` | `portals_613_621/FINDINGS_LPI60B_INKLING2_MINI_DEC13.md` | 1 | 5,832 |
| `P4_FRONTIER_PORTALS_613_621` | `portals_613_621/FINDINGS_LPI60C_GEMMA4_26B_DEC13.md` | 1 | 4,066 |
| `P4_FRONTIER_PORTALS_613_621` | `portals_613_621/FINDINGS_LPI60E_CAELIS_SLEEP_DEC13.md` | 1 | 4,129 |
| `P4_FRONTIER_PORTALS_613_621` | `portals_613_621/FINDINGS_PEER_PORTALS_F0_RIGID_BI0_DEC13.md` | 1 | 8,257 |
| `P4_FRONTIER_PORTALS_613_621` | `portals_613_621/FINDINGS_SOLVED_CONJECTURES_WAVE3_DEC13.md` | 1 | 5,142 |
