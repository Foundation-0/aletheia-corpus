# Immutable Preregistration: `EXP-F1-HYPERCAR-OPERATORS-V1`

**Timestamp (UTC):** `2026-12-06T11:36:00Z`  
**Owner:** `f1-hypercar-scout` (Assignment `#7124`)  
**Policy Compliance:** Aletheia Law 5 (`Stage A -> Stage B`, ZERO metaphor / ZERO vocabulary smuggling / ZERO numerology), `SOP-12`, `SOP-19`, `SOP-22b`, `profiles/engineer.md`, `R4_AST_LEAN_HYGIENE.md`.  
**Compute & Budget:** `$0.00` cloud spend, `CPU_ONLY` (`<60s`, `<500 MiB` RAM), `0` legacy `Qwen2.5`/`SmolLM2`, `0` large model downloads/loads, `Law-4: N0` (exact formal/synthetic proofs & CPU verification — no GPU energy or hardware throughput claims).

---

## 1. Stage A: Domain-Stripped Mathematical Operators (`F1`–`F6`) & Honest Obstructions

All motorsport and automotive labels are stripped to exact mathematical/control operators before any cross-pillar transfer (`Stage B`):

1. **`F1` — Multi-Point Distributed Covering & Deadline Survival (TJI Multi-Jet Ignition):**
   - *Operator:* On a discrete domain/graph of diameter $R$ with unit propagation speed and hard failure deadline $\tau_{\text{knock}}$, placing $M$ equi-spaced orthogonal ignition seeds shrinks the worst-case covering radius by exact factor $M$ ($\lceil R/M \rceil$ / sector half-width $\lfloor \lceil N/M \rceil / 2 \rfloor$), turning deadline-violating serial propagation ($r_1 > \tau_{\text{knock}}$) into guaranteed completion ($r_M \le \tau_{\text{knock}}$).
   - *Obstructions:* (a) Clustered / non-orthogonal seeds collapse covering radius back to the serial regime ($O(R)$); (b) saturation floor once $M \ge N$.
   - *Stage B Transfer:* Multi-jet orthogonal tactic/proof seeding & `2B` MTP speculative parallel lookahead in `SiliGoedel-Qwen4` (`EXP-SGQ4-V1`); parallel carry/error propagation in low-bit `SiliQuant`.

2. **`F2` — Pontryagin Bang-Bang Piecewise-Constant Actuation & Stiffness/Mass Resonance Monotonicity (Camless Freevalve & Pneumatic Valve Springs):**
   - *Operator:* Under identical maximum amplitude $H$ and support duration $T$, unconstrained rectangular bang-bang actuation $u_t = H$ strictly dominates symmetric triangular ($2\times$ exact time-area) and half-sine ($\approx 1.57\times$) fixed-1-DOF profiles. Reducing oscillating mass ($m_2 < m_1$) at fixed stiffness $k$ strictly increases natural frequency squared ($k/m_2 > k/m_1$), raising the surge/float ceiling.
   - *Obstructions:* Finite slew-rate bound $|u_{t+1} - u_t| \le S$ forces an irreducible trapezoidal area loss $\ge r H > 0$; 1-DOF fixed-phase coupling forces a tradeoff across operating regimes.
   - *Stage B Transfer:* Dynamic per-token depth/routing in `Continuum-SiliSphere` (`EXP-CONTSPH-V1`) and `Qwen4-35B-A3B` MoE (`EXP-SGQ4-V1`); high-bandwidth actuator pulse shaping in `OptiFab`.

3. **`F3` — Dual-Reservoir Pontryagin / KKT Co-State $\lambda^*$ Water-Filling Optimal Control (F1 MGU-K/H Hybrid Energy Management):**
   - *Operator:* Maximize $\sum_{i=1}^n g_i(u_i)$ for concave marginal-gain profiles subject to total budget $\sum u_i \le B$ and box caps $0 \le u_i \le C_i$ (plus bidirectional harvest/deploy with round-trip efficiency $\eta < 1$). By the exact finite-segment exchange argument, an allocation is globally optimal iff a shadow price $\lambda^*$ separates saturated/taken quanta ($m \ge \lambda^*$) from untaken quanta ($m \le \lambda^*$), with zero improving pairwise swaps.
   - *Obstructions:* (a) Homogeneous sensitivities ($w_i \equiv w$) yield exact `0/1` reallocation gain over uniform allocation; (b) sub-unit round-trip efficiency $\eta < 1$ creates a strict no-arbitrage deadband $[\eta \lambda^*, \lambda^*]$ where harvest-to-deploy transfer is identically `0/1`.
   - *Stage B Transfer:* Exact dyadic-rational mixed-precision bit allocation across heterogeneous layers in `SiliQuant`; adaptive Lean repair-turn & GRPO rollout budgeting in `SiliGoedel-Qwen4` (`EXP-SGQ4-V1`); compute spend scheduling.

4. **`F4` — Two-Terminal Floating Relative-Acceleration Coupler (Malcolm Smith's Inerter / `J-Damper`):**
   - *Operator:* Force $F = b(\ddot{x}_1 - \ddot{x}_2)$ between two floating terminals obeys exact action-reaction conservation ($F_1 + F_2 = 0$) and **exact common-mode / rigid-body translation invariance** ($\ddot{x}_1 = \ddot{x}_2 \implies F = 0$, impossible for any nonzero grounded mass!). Coupled with a damper (Tuned Inerter-Damper, TID), it suppresses the relative anti-phase resonant mode without perturbing the common mode.
   - *Obstructions:* (a) Pure undamped inerter ($c_t = 0$) shifts relative resonant frequency downward ($\omega'_r = \omega_r / \sqrt{1+2b}$) without reducing resonant peak (in fact increasing peak $|H(\omega'_r)|$ under fixed structural damping $c_0$); (b) common-mode excitation lies strictly in the inerter nullspace.
   - *Stage B Transfer:* Relative-acceleration inter-layer residual damping & gauge/translation-invariant momentum coupling in `Continuum-SiliSphere` (`EXP-CONTSPH-V1`) and oscillatory optimization (`PC-WSC`, `EXP-HOROLOGY-OPERATORS-V1`).

5. **`F5` — Quadratic $\ell_2$-Ball Capacity Coupling & Asymmetric Active Allocation (Kamm's Friction Circle & 4-Motor Active Torque Vectoring):**
   - *Operator:* Independent channels obeying $x_i^2 + y_i^2 \le c_i^2$ have remaining longitudinal capacity $r_i = \sqrt{c_i^2 - y_i^2}$. Under asymmetric capacity $r_L > r_R \ge 0$, active allocation achieves $r_L + r_R$, strictly dominating an equality-coupled open differential ($2 \min(r_L, r_R) = 2 r_R$) by $\Delta = r_L - r_R > 0$.
   - *Obstructions:* (a) Symmetric load ($r_L = r_R$) collapses vectoring advantage to exact `0/1`; (b) lateral saturation ($|y_R| = c_R$) drives $r_R = 0$, choking open-diff completely to `0/1` while active vectoring retains $r_L$.
   - *Stage B Transfer:* Exact geometric twin of `SiliSphere` $\mathbb{S}^{d-1}$ norm conservation (`EXP-CONTSPH-V1`), `PC-WSC` per-channel $\ell_2$-ball budgets, and `Qwen4` MoE per-expert capacity allocation under skewed routing (`EXP-SGQ4-V1`).

6. **`F6` — Non-Monotone Stall-Reattach Bifurcation + Coherent Wave Phase-Matching + Cubic-vs-Quadratic Geometric Leverage (Venturi Porpoising, Helmholtz Scavenging, Axial-Flux $R^3$):**
   - *Operators:* (F6a) Superlinear attractive gain with a hard stall-drop cutoff destroys monotonicity and creates a provable non-convergent 2-cycle / limit cycle, cured by floor clamping above $h_{\text{stall}}$ or sufficient velocity damping; (F6b) $N$ equal-amplitude waves achieve maximal amplitude $N A$ and energy $N^2 A^2$ (`N`x incoherent) iff phases align modulo $2\pi$, while alternating anti-phase cancels identically to `0`; (F6c) Axial-flux $R^3$ vs radial-flux $R^2 L$ leverage satisfies $R^3 > R^2 L \iff R > L$.
   - *Obstructions:* (a) Unclamped underdamped stall cliff sustains limit cycles forever; (b) alternating phase misalignment yields exact zero net output; (c) slender-drum aspect ratio ($L > R$) flips leverage strictly in favor of radial flux ($R^2 L > R^3$).
   - *Stage B Transfer:* Quantization/MoE loss-spike cliff oscillation & bump-stop stabilization (`SiliQuant`, `EXP-VEHICLE-OPERATORS-V1`); phase-coherent multi-head superposition (`PC-WSC`, `OptiFab`); width-vs-depth capacity scaling (`EXP-CONTSPH-V1`).

---

## 2. Turn-0 `SOP-19` Interposition & 7-Pillar Audit

Executed `portal_ingest_interpose.py` (`interposition_turn0.json`, `sha256:66c823cc365ed3a3628d1fb4e16987499c054939b06a4da7090b9667d6c46876`, `5/7` automated hits):

| Pillar | Auto Hit | Stage B Verdict | Exact Operator / Obstruction Basis |
|---|---|---|---|
| `architecture_silicon` | `True` (score 2) | **EXACT_TRANSFER** | `F1` (`SiliGoedel-Qwen4` multi-jet + `2B` MTP), `F2`/`F4`/`F5` (`Continuum-SiliSphere` $\mathbb{S}^{d-1}$ & relative-accel residual damping, `Qwen4` MoE capacity). |
| `physical_engineering` | `True` (score 2) | **EXACT_TRANSFER** | `F2`/`F4`/`F6` (`OptiFab` pulse shaping & phase matching; braids with `EXP-VEHICLE-OPERATORS-V1` Watt-Maxwell/cavitation & `EXP-HOROLOGY-OPERATORS-V1` Airy cancellation). |
| `optimization_quantization` | `True` (score 1) | **EXACT_TRANSFER** | `F3` (`SiliQuant` exact dyadic-$\mathbb{Q}$ KKT $\lambda^*$ mixed-precision bits), `F5` (`PC-WSC` $\ell_2$-ball channel budgets). |
| `verification_swarm` | `True` (score 1) | **EXACT_TRANSFER** | `F3` (`EXP-SGQ4-V1` adaptive Lean repair-turn / GRPO rollout budgeting), `F6a` (stall-cliff oscillation diagnostics). |
| `pure_math_formal` | `False` (score 0) | **EXACT_TRANSFER** | `Foundation-0/ground0` Pure-`Init` Lean `4.36.0` formalization of all 6 exact operator families (`>=120` literal `[]` theorems). |
| `bio_connectome` | `True` (score 1) | **`NO_FORCED_BRIDGE`** | Automated keyword hit (`neural_belief_message_passing`) rejected under Law 5: no exact mechanistic isomorphism claimed to Track S102 biological connectomes. |
| `historical_heritage` | `False` (score 0) | **`NO_FORCED_BRIDGE`** | Modern 20th/21st-century motorsport & control operators (`Smith 2002`, `Kamm 1936`, F1 hybrid era); no forced historical manuscript link. |

---

## 3. Immutable Kill Gates (`KG-F1-1` .. `KG-F1-6`)

All thresholds below are bound verbatim in `prereg_f1_hypercar_operators_v1.json` and audited fail-closed by `f1_hypercar_verify.py`:

- **`KG-F1-1` (Pure-`Init` Lean `4.36.0` Library):** `lean/F1HypercarOperators.lean` contains `>= 120` public domain theorems across Sections 1–6 (and `>= 120` total literal `[]` theorems), `0` external packages (`lake-manifest.json`), whitelisted `lakefile.toml`, `0` banned directives, `lake build` `0` warnings, `leanchecker --fresh RC=0`, and `100%` literal `[]` axioms verified live via `VerifyAxioms.lean`.
- **`KG-F1-2` (Bench M1 — TJI Covering, Proof-DAG & Freevalve):** Exact-$\mathbb{Q}$ 1D covering ratio `r(96, 1_center) / r(96, 8) == 8/1` (`48 -> 6`), $M \in \{1, 2\}$ fail $\tau_{\text{knock}} = 12$ while $M \in \{4, 8\}$ survive (`100%`), $M=8$ clustered null fails (`>= 80 > 12`); Proof-DAG reachability under $T_{\max} = 10$ achieves `>= 0.90` for $M=8$ orthogonal (`>= 3.0x` vs $M=1$, `>= 2.5x` vs $M=8$ clustered null); Freevalve exact-$\mathbb{Q}$ area ratio `2/1` vs triangle, `>= 1.50x` vs half-sine, positive slew obstruction (`24 > 0`), and pneumatic $k/m$ ratio `4/1`.
- **`KG-F1-3` (Bench M2 — F1 Co-State $\lambda^*$ Water-Filling):** Exact-$\mathbb{Q}$ KKT optimality (`0` improving swaps across all pairs, exact shadow price $\lambda^*$) on both 16-segment lap/repair and 32-layer `SiliQuant` dyadic-rational distortion; `SiliQuant` distortion reduction `>= 3.0x` vs uniform 4-bit at `128` total bits; `SiliGoedel-Qwen4` repair utility gain `>= 1.50x` vs uniform; bidirectional harvest+deploy ($\eta = 4/5$) yields positive gain when spread $> 5/4$ and exact `0/1` deadband obstruction when spread $\le 5/4$; R5 homogeneous null exact ratio `1/1` (`0/1` gain); R5 inverted-sensitivity penalty `>= 2.0x` uniform distortion.
- **`KG-F1-4` (Bench M3 — Smith Inerter `J-Damper` vs Grounded Mass):** Exact-$\mathbb{Q}$ $F_1 + F_2 == 0/1$ and $F_{\text{inerter}}(a,a) == 0/1$ vs nonzero grounded mass; floating Tuned Inerter-Damper (TID) reduces relative-mode $H_\infty$ resonant peak `>= 4.0x` and 5% settling time `>= 3.0x` vs baseline while keeping common-mode drift `<= 1e-12`; grounded-mass coupler breaks common-mode invariance (`>= 0.10`); R5 undamped pure inerter strictly lowers resonant frequency while failing to reduce resonant peak (`peak_undamped >= peak_base`).
- **`KG-F1-5` (Bench M4 — Kamm Friction Circle + Venturi Porpoising + Helmholtz + Axial-Flux):** Exact-$\mathbb{Q}$ Pythagorean Kamm TV gain `5/2` and pure-longitudinal $\alpha = 3/4$ gain `4/1`, R5 symmetric null `0/1` gain, R5 inner lateral saturation chokes open-diff to `0/1` while TV preserves $r_L > 0$; exact-$\mathbb{Q}$ discrete porpoising 2-cycle persistent amplitude `> 0` across 100 steps vs floor-clamped convergence `<= 1e-6`; continuous Venturi ODE low-$G$ stable `<= 1e-4`, high-$G$ porpoising limit cycle `>= 0.15`, cured `<= 1e-4`; Helmholtz exact-$\mathbb{Q}$ coherent energy ratio `8/1` vs incoherent and `0/1` alternating cancellation; Axial-flux exact-$\mathbb{Q}$ ratio $R/L$ (`>1` for $R>L$, `1/1` for $R=L$, `<1` obstruction for $R<L$).
- **`KG-F1-6` (Hardened Verification):** Pure-$\mathbb{Q}$ AST `oracle_audited == True` (`0` floats/aliases), root `.py` allowlist & `(st_dev, st_ino)` lock, `>= 12` (`16` implemented) R5 adversarial controls passing `3x` (`-I -B`, `-I -O -B`, `-I -B -W error`), `3x -I` bit-exact `payload_sha256` & mode-conditional `STAGE1_REPORT.md` parity, `--static-lean` fail-closed `RC=1`, `SHA256SUMS` 100%, `0` host leaks/`.lake`/`.pyc`/binaries/symlinks, `aletheia audit-check PASS`.

---

## 4. Required `R5` Negative & Adversarial Controls (`16` Controls)

1. `R5-01_m1_clustered_multijet_null_knocks_above_cutoff`
2. `R5-02_m1_freevalve_finite_slew_obstruction_positive_loss`
3. `R5-03_m2_homogeneous_sensitivity_zero_costate_gain`
4. `R5-04_m2_inverted_sensitivity_allocation_strictly_worse`
5. `R5-05_m2_harvest_efficiency_deadband_blocks_arbitrage`
6. `R5-06_m3_undamped_inerter_shifts_freq_without_peak_drop`
7. `R5-07_m3_grounded_mass_breaks_common_mode_invariance`
8. `R5-08_m4_kamm_symmetric_load_zero_vectoring_advantage`
9. `R5-09_m4_kamm_lateral_saturation_chokes_open_diff_to_zero`
10. `R5-10_m4_venturi_unclamped_stall_cliff_porpoises_forever`
11. `R5-11_m4_helmholtz_alternating_phase_cancels_to_zero`
12. `R5-12_m4_axial_flux_slender_drum_loses_leverage`
13. `R5-13_oracle_float_and_alias_ast_injection_rejected`
14. `R5-14_oracle_duplicate_json_key_nan_and_symlink_rejected`
15. `R5-15_lean_sorry_axiom_propext_and_rogue_py_rejected`
16. `R5-16_prereg_gate_tamper_and_static_lean_fail_closed`
