# Receipt: `EXP-VEHICLE-OPERATORS-V1` — Exact Vehicle & Propulsion Mathematical Operators (`V1`–`V6`)

- **Experiment ID:** `EXP-VEHICLE-OPERATORS-V1` (Portal `529`, `#7123` `vehicle-operators-scout`)
- **Timestamp (UTC):** `2026-12-06T12:12:00Z`
- **Verdict:** **`CONFIRMED`** (`6/6` preregistered kill gates `KG-VO-1..6 = true`, `Law-4: N0`)
- **Spend & Compute Scope:** **`$0.00` cloud spend**, `CPU_ONLY_NO_ENERGY_OR_GPU_CLAIMS`, `0` legacy `Qwen2.5`/`SmolLM2`, `0` GPU re-check needed.
- **Workspace:** `$HOME/Projects/expedition/studies/vehicle-operators-v1/` (`SHA256SUMS` `13/13 OK`, `sha256:685eb137a25661b16de987e808aecb8343184f1c40045d40a5a229337981f7a2`)

---

## 1. Preregistration, Pre-Execution Algebraic Correction & `SOP-19` Interposition

- **Turn-0 `SOP-19` Interposition:** `interposition_turn0.json` (`sha256:526fb0d964ac31505b367d6207c39699a6e1cbc5c8a279912547193bfa255f0d`), **`5/7` automated hits** (`pure_math_formal` `3`, `optimization_quantization` `2`, `architecture_silicon` `1`, `bio_connectome` `1` [lexical `"damping"` -> strict **`NO_FORCED_BRIDGE` to `Track S102`**], `verification_swarm` `1`; `8` RAG hits incl. `Track S186b`, `Track S90`, `Track S143`, `T3/T4/T5`, `AUDIT-117`) + explicit `OptiFab` & `Bayt al-Ḥikma` (`N0`) audits.
- **Pre-Execution Algebraic Correction (`PREREG-AMEND-VEHICLE-OPERATORS-V1`):** Caught sign typo in brief's Betz polynomial factor `(3a+4)` before writing any Lean or benchmark code; exact polynomial expansion is **`16 - 108*a*(1-a)^2 = 4*(3a-1)^2*(4-3a) >= 0`** on physical induction domain `0 <= a <= 1` (more generally `3a <= 4`), with explicit unphysical witness `C_p(2) = 8 > 16/27`.
- **Immutable Anchors:** `PREREGISTRATION.md` (`sha256:e7d4cbaf179d09a05e8cb4b3ddd9a1d71aed308b0df735ad6d5b5de9abb274ce`), `prereg_vehicle_operators_v1.json` (`sha256:2e8448c13246868acea890cc0b700853c6b6ec4fa192877dec527b4c25d8d614`), `STAGE1_VERDICT.json` (`sha256:245829de20522d2fdb35013122782b81de44aca37343604177581b0c0bcc4edd`, canonical `payload_sha256:90c3665c4a7aa8db1b05a8832c8108c67183cef7eb43575e585a079cec7e6048`, `15,174` B), `STAGE1_REPORT.md` (`sha256:d7712a901ccdc04d34268cbb245907094f38b3228706ed4c8b9731a11450102a`).

---

## 2. Pure-`Init` Lean `4.36.0` Kernel Certification (`KG-VO-1: PASS`)

- **Package:** `$HOME/Projects/expedition/studies/vehicle-operators-v1/lean/` (`lean-toolchain`: `leanprover/lean4:v4.36.0`, `lake-manifest.json` `packages = []`, whitelisted `lakefile.toml`, `0` Mathlib, `0` `sorry`, `0` `axiom`, `0` `simp`/`omega`/`grind`/metaprogramming, `0 .lake/` left in repo).
- **Files:** `VehicleOperators.lean` (`sha256:a3bf7a08b732a6507400baa9674a7ae4bc80fce202ee0e1d110cc2b6ea429f7d`) & `VerifyAxioms.lean` (`sha256:461218ee7639ed928c7f90d3af463da522d09a7750b17f85b1aa3f30c721502b`).
- **Theorems:** **`223 / 223` literal `[]` (`does not depend on any axioms`)** — **`130` domain theorems** (`26` × 5 sections covering `V1`–`V6` + grand synthesis) + **`93` Section-0 axiom-free `Nat`/`Int`/order/reflective-`ZExpr` core theorems**.
- **Live Kernel Checks:** `lake build` `RC=0` (`0` warnings), `leanchecker --fresh VehicleOperators` `RC=0`, `leanchecker --fresh VerifyAxioms` `RC=0`.

---

## 3. Quantitative Benchmark Results (`P1`–`P4`) & Constructive Obstructions

| Bench / Gate | Result | Verified Quantitative Outcome | Constructive Obstruction Verified |
|---|---|---|---|
| **P1 (`KG-VO-2`, `V1`)** | **PASS** | Exact Routh–Hurwitz `K_crit = 10` (`a1*a2 = a0*a3 = 66`); damped `K <= 8` tail `<= 0.007427`, droop abs err `<= 1e-3`; critical `K = 10` `|Re(eig)| = 5e-15`, hunting freq err vs `sqrt(11)` = `4e-10`; supercritical `K >= 12` blow-up `>= 95.94x`. | Finite proportional gain leaves strict droop `e_ss = 1/(1+K) > 0`; `K > 10` diverges exponentially; zero damping (`a1 = 0`) destabilizes ALL `K > 0` (`min Re(eig) = +0.5`). |
| **P2 (`KG-VO-3`, `V2`)** | **PASS** | Inline-6 mirror cancels `k=1,2` forces & `k=1,2` axial rocking moments to `<= 8e-16`; Lanchester `2x` cancels Inline-4 `k=2` vertical + lateral to `<= 4e-15`; ES MSE gain = **`4,402.22x` vs N=6 IID MC** and **`7,045.68x` vs Inline-4**. | Inline-4 retains `100%` (`1.0`) `k=2` force; non-mirror cyclic 6-phase breaks axial moments (`norm = 1.1547`); mirror Inline-6 retains `100%` (`1.0`) `k=3` tertiary resonance (twin of Tourbillon `k=mN`). |
| **P3 (`KG-VO-4`, `V3`)** | **PASS** | Exact-$\mathbb{Q}$ Froude `E(1)/E(128) = 128/1` & strict monotone `eta_p(B)`; empirical softmax KL drops **`115.02x`** (`B=1 -> 128`); exact Betz identity `0/1` on `97` grid pts, unique peak **`16/27`** at **`a = 1/3`**. | Skewed updates (`80%` on 1 ch) strictly raise exact-$\mathbb{Q}$ energy & empirical KL for all `B >= 2`; over-extraction `a = 2/3` chokes power to `8/27` (`50%`); unphysical `a = 2` gives `C_p = 8 > 16/27`. |
| **P4 (`KG-VO-5`, `V4`–`V6`)** | **PASS** | Park `SO(2)` `dq` cross-axis leakage = **`0.0`** (`0.0` Parseval/zero-seq drift) vs `0.50` static; Hadamard-64 shroud lifts cavitation margin **`29.25x`** strictly above `sigma_c = 1.0` & cuts 4-bit MSE **`7.75x`**; `GM = +2 > 0` bounded roll `1.000x`. | Desynchronized Park null restores `0.5369` leakage; regen `eta1*eta2 < min(eta1,eta2) < 1`; raw outlier stream cavitates (`mean_sigma = 0.2788 < 1.0`) & permutation null gives `1.000x` (`0%` lift); top-heavy `GM = -2 < 0` capsizes (`57.80x`). |

---

## 4. Verification, Parity & Audit Hygiene (`KG-VO-6: PASS`)

- **Closed-World Pure-$\mathbb{Q}$ Oracle (`vehicle_oracle.py`, `sha256:44d850fa...`):** `oracle_audited = True`, `0` AST findings (`fractions.Fraction` + `math.gcd` only, `0` floats, `0` `/`, `0` f-strings, `0` bare `assert`s), root `.py` allowlist & `(st_dev, st_ino)` lock verified.
- **R5 Adversarial Test Suite (`test_vehicle_operators.py`, `sha256:a05c3650...`):** `16/16` controls (`R5-01..R5-16`) PASS `3x` (`-I -B`, `-I -O -B`, `-I -B -W error`, `48/48` OK), including `--static-lean` fail-closed `RC=1`.
- **`3x -I` Live Bit-Exact Parity (`run_vehicle_operators_v1.py --check`, `sha256:e4828756...`):** All 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) exited `RC=0`, `stderr_bytes = 0`, identical `stdout_sha256:6f50493e792adc3206ccd1c9b32d06ad1fe8b8ffc53e0e51a361aec3567a8c77`, identical `payload_sha256:90c3665c4a7aa8db1b05a8832c8108c67183cef7eb43575e585a079cec7e6048`, and byte-exact `STAGE1_REPORT.md` parity.
- **`aletheia audit-check`:** `PASS` on `studies/vehicle-operators-v1` (`14` files, `3` py, `4` json, `2` Lean, `1` R4 script `16/16x3`, `0` leaks, `0` CRLF, `0` pycache, `0` `.lake/`, `0` safety findings, `7/7` strict ancestors), receipt, and `AUDIT_LOG.md`.

---

## 5. `ORG_EXPORT_SPEC` (Drop-In Multi-Org Ingestion — `#7127` / `#7129`)

| Target Repo (`isPrivate`) | Default Branch / Tracker | Drop-In Source -> Target Path | Operator Transfer & Gate |
|---|---|---|---|
| **`Foundation-0/ground0`** (`false`, public PR-first) | `main` / `#13` | `studies/vehicle-operators-v1/lean/{VehicleOperators.lean,VerifyAxioms.lean,lakefile.toml,lake-manifest.json,lean-toolchain}` -> Batch-5 `vehicle-operators-v1/` | `223/223 []` Pure-`Init` Lean `4.36.0` (`130` domain + `93` core), `lake build 0w`, `leanchecker --fresh RC=0`; drop-in PR ready. |
| **`siliconcordat/warp`** (`false`, public PR-first) | `main` / `#15`, `#16` | `V1` Routh–Hurwitz margin `a1*a2 - a0*a3 > 0` (`vehicle_oracle.py`) -> `src/warp_modeld/{verifier.py,certificate.py}` | Closed-loop stack composition damping certificate preventing hunting divergence (`K < K_crit`). |
| **`Moissanite-Labs/sili-vertical` & `siliqwen`** (`false`, public PR-first) | `main` (`EXP-SGQ4-V1`) | `V1` KL/difficulty governor stability + `V3` Froude `1/B` sparse MoE update energy + `V5` Hadamard cavitation shroud | Delayed GRPO KL governor boundary + sparse `Qwen4-35B-A3B` gentle-edit scaling + `Had163` outlier clipping suppression. |
| **`Moissanite-Labs/pc-wsc`** (`true`, private `[PRE-AUDIT / TEAM-OPEN]`) | `main` / `#1` | `V3` Cauchy–Schwarz wide gentle edit bound + `V4` Clarke–Park orthogonal `dq` decoupling | Direct algebraic twin of wide benign-nullspace edits (`P_null`) & Dual-Gram `G_dual` orthogonal separation. |
| **`Moissanite-Labs/siliquant` & `weft`** (`false`, public PR-first) | `main` | `V2` Inline-6 mirror-symmetric 6-phase scheduling + `V5` Hadamard-64 cavitation shroud | Antithetic multi-harmonic `LoRA-ES` variance cancellation (`4,402x` vs IID, braids with Horology `O1`) + 4-bit clipping MSE drop (`7.75x`). |
| **`Foundation-0/continuum` & `Moissanite-Labs/holosphere`** (`false`, public PR-first) | `main` / `#21` (`EXP-CONTSPH-V1`) | `V4` Clarke `3->2` nullspace + Park `SO(2)` `dq` frame + `V1` damping + `V6` metacentric `GM > 0` | Co-moving orthogonal gauge frames (`0.0` leakage vs `0.50` static) + Lyapunov manifold stability certificates. |
| **`aska-physical/optifab`** (`false`, public PR-first) | `main` | `V1` Routh–Hurwitz + `V5` coaxial torque & cavitation floor + `V6` neutral buoyancy & `GM = BM - BG > 0` | Exact rational tolerance bounds for fluid-structure control, pressure floors, and hydrostatic restoring stiffness. |
