# Stage 1 Verification Report: `EXP-F1-HYPERCAR-OPERATORS-V1`

- **Scientific Verdict:** `CONFIRMED`
- **Overall Pass (`all_kill_gates_pass`):** `True`
- **Axiom Verification Mode:** `LIVE_LEAN_LITERAL_EMPTY`
- **Compute & Spend:** `CPU_ONLY`, `$0.00` cloud spend, `0` legacy `Qwen2.5`/`SmolLM2` (`Law-4: N0`)
- **Preregistration SHA-256 (`PREREGISTRATION.md` / JSON):** `73c0d6db0c3f878f...` / `a42c67f6a1b5d72a...`
- **Metrics Payload SHA-256:** `5bf2213d3282f59aa4e6cbbd673e699a4b1b41fbd4717e4e15d5de5417ef7e88`

## 1. Kill-Gate Summary (`KG-F1-1` .. `KG-F1-6`)

| Gate | Scope | Result | Key Quantitative Evidence |
|---|---|---|---|
| `KG-F1-1` | Pure-`Init` Lean `4.36.0` | `PASS` | `146` domain + `97` core = `243` theorems; LIVE VERIFIED (`lake build` `RC=0` / `0` warnings, `VerifyAxioms.lean` `243/243` literal `[]`, `leanchecker --fresh` `RC=0`) |
| `KG-F1-2` | Bench M1 (TJI + DAG + Freevalve) | `PASS` | Exact-Q covering `8/1` (`48->6`), `M=8` DAG `0.93` (`5.8125x` vs `M=1`, `5.8125x` vs clustered `R5`); Freevalve `2/1` vs triangle, `1.5697x` vs half-sine, pneumatic `4/1` |
| `KG-F1-3` | Bench M2 (F1 Co-State `lambda*`) | `PASS` | `0` improving swaps; `SiliQuant` 32-layer distortion drop `3.1724x` (`92/29`) at `128` bits; `SiliGoedel-Qwen4` repair gain `2.1786x`; `R5` homogeneous `1/1`, inverted `14.0109x`, harvest deadband `0/1` |
| `KG-F1-4` | Bench M3 (Smith Inerter `J-Damper`) | `PASS` | Exact-Q `F1+F2==0/1` & translation invariance `0/1`; TID peak drop `8.7904x`, 5% settling drop `7.6034x`, common-mode drift `0.00e+00` vs grounded `2.6277`; `R5` undamped peak `3.9270 >= 2.7778` |
| `KG-F1-5` | Bench M4 (Kamm + Venturi + Helmholtz + Axial) | `PASS` | Kamm TV exact `5/2` & `4/1` (sym `0/1`, sat open-diff `0/1`); discrete porpoising `15/1` vs clamp `0/1`; ODE low-G `0.000001`, porpoising `0.891813`, damped `0.000000`, clamp `0.000000`; Helmholtz `8/1` & `0/1`; Axial `3/1`, `1/1`, slender `1/3` |
| `KG-F1-6` | Hardened AST, Hygiene & `R5` | `PASS` | `oracle_audited=True`, `zero_floats_ast_ok=True`, `R5` controls `16/16`, `hygiene_pass=True` |

## 2. Honest Obstructions & `R5` Negative Controls Verified

- **`F1` Clustered-Jet Collapse (`R5-01`):** Packing all 8 jets at `[0..7]` yields exact covering radius `88 > 12` (knock failure) and drops Proof-DAG reachability from `0.93` back to `0.16`.
- **`F2` Finite Slew-Rate Loss (`R5-02`):** Ramp width `r=2` incurs exact irreducible area loss `24` (`264 < 288`), preventing ideal zero-ramp bang-bang at finite actuator bandwidth.
- **`F3` Homogeneous Null, Inverted Allocation & Harvest Deadband (`R5-03..05`):** Equal sensitivities yield exact `0/1` KKT gain (`1/1`); inverted bit assignment inflates distortion `14.01x`; `eta=4/5` blocks harvest-to-deploy transfer identically (`0/1`) whenever spread `<= 5/4`.
- **`F4` Undamped Inerter & Grounded Mass (`R5-06..07`):** Pure undamped inerter lowers resonant frequency (`3.00 -> 2.12`) without reducing peak (`3.927 >= 2.778`), proving damping coupling is mandatory; grounded mass breaks common-mode invariance (`drift=2.6277`).
- **`F5` Symmetric Null & Lateral Saturation (`R5-08..09`):** Symmetric load gives exact `0/1` vectoring gain; inner-wheel lateral saturation (`y_R=c_R`) chokes an open differential completely to `0/1` while active torque vectoring retains `12/1`.
- **`F6` Stall-Reattach Porpoising, Supercritical Damping Limit, Phase Cancellation & Slender Drum (`R5-10..12`):** Unclamped stall-reattach sustains a `0.8918` limit cycle (`28` stalls); above the saddle-node gain `G=3.50`, active damping alone still stalls (`amp=0.3740`) and only a physical floor clamp (`amp=0.0000`) stabilizes it; alternating Helmholtz phases cancel to `0/1`; slender aspect ratio `R/L=1/3` reverses axial leverage strictly in favor of radial flux.

## 3. Cross-Pillar Transfers (`Stage B` — Law 5 Compliant)

- **`EXP-SGQ4-V1` (`SiliGoedel-Qwen4`):** `F1` multi-jet orthogonal proof seeding + `2B` MTP speculative parallel lookahead (`5.81x` reachability under strict step cutoffs); `F3` KKT co-state `lambda*` adaptive repair-turn & GRPO rollout budgeting (`2.18x` utility gain).
- **`SiliQuant`:** `F3` exact dyadic-rational KKT co-state mixed-precision bit allocation (`3.17x` distortion reduction at identical `4.0` avg bit budget, zero floats).
- **`EXP-CONTSPH-V1` (`Continuum-SiliSphere`) & `PC-WSC`:** `F4` Malcolm Smith two-terminal relative-acceleration TID damping (`8.79x` peak drop, `0.0` common-mode drift); `F5` exact $\ell_2$-ball capacity coupling (geometric twin of $\mathbb{S}^{d-1}$ & `PC-WSC` channel budgets).
- **`Foundation-0/ground0`:** Drop-in Pure-`Init` Lean `4.36.0` package (`F1HypercarOperators.lean`, `243` theorems = `146` domain + `97` core, `100%` literal `[]` axioms, `0` external packages).
- **`NO_FORCED_BRIDGE`:** Explicitly no forced bridge claimed to `Track S102` (`bio_connectome`) or `historical_heritage`.
