# Receipt: `EXP-F1-HYPERCAR-OPERATORS-V1` (F1 & Hypercar Frontier Engine/Chassis Operators `F1`–`F6`)

- **Date (UTC):** `2026-12-06`
- **Owner:** `f1-hypercar-scout` (`#7124`)
- **Workspace:** `$HOME/Projects/expedition/studies/f1-hypercar-operators-v1/`
- **Compute & Spend:** `CPU_ONLY`, `$0.00` cloud spend, `0` legacy `Qwen2.5`/`SmolLM2`, `0` GPU re-check needed (`Law-4: N0`)
- **Scientific Verdict:** **`CONFIRMED`** (`6/6` preregistered kill gates `KG-F1-1..6` PASS; `all_kill_gates_pass=True`)

---

## 1. Immutable Preregistration, Portal & Audit Anchors (`SOP-12`, `SOP-19`)

- **Turn-0 `SOP-19` Interposition:** `interposition_turn0.json` (`sha256:66c823cc365ed3a3628d1fb4e16987499c054939b06a4da7090b9667d6c46876`, `5/7` automated hits + full `7/7` operator/obstruction audit; explicit `NO_FORCED_BRIDGE` to `Track S102` and `historical_heritage`).
- **Portal Registered:** `Portal 530` in `$HOME/Projects/expedition/cartography/frontier_portals.md`.
- **Immutable Preregistration:**
  - `PREREGISTRATION.md`: `sha256:73c0d6db0c3f878fabf0ac81a8aa059ee0b7ab533128e5f5bec1b0254c22c5e6`
  - `prereg_f1_hypercar_operators_v1.json`: `sha256:a42c67f6a1b5d72ab70a7c34909564711441d251a3e8b7f63df399635dc31096`
- **Sealed Artifacts & Digests:**
  - `STAGE1_VERDICT.json`: `sha256:33efa32fe50ff46d09f461512a736612b3d16adf957087e8bea25c7484e79bd9` (`payload_sha256:8f220989b208cfa8ed534a75a67bc593524e22020e43d8f856d55bae09cacffc`)
  - `STAGE1_REPORT.md`: `sha256:f9c255d0e63cbdf90fed10ebf3de38febf19ab55fb11dd9d9556c8aea3d5f9f8`
  - `metrics_m1_m4.json`: `sha256:1239c638af0c9b5c4bdad72f29e2b662e1bfdc821159c047b4cf6c95ab40267d` (`metrics_payload_sha256:5bf2213d3282f59aa4e6cbbd673e699a4b1b41fbd4717e4e15d5de5417ef7e88`)
  - `SHA256SUMS` (`15/15 OK`): `sha256:16c8b23bc8bd7c532367c69cfa35d8d4e051efe5e8a4b543db086f242e8c427a`

---

## 2. Pure-`Init` Lean `4.36.0` Library (`Foundation-0/ground0` Ready)

- **Files:** `lean/F1HypercarOperators.lean` (`sha256:dfdd32fe8b04a678ab61f7d040e09e7a75b6191fea04b7b1d00e74da7a8d1fca`), `lean/VerifyAxioms.lean` (`sha256:7939047679857d4ca39de593802db32a44eb2971f080ceb9958835febc770cd9`), whitelisted `lean/lakefile.toml`, `lean/lake-manifest.json` (`packages: []`), `lean/lean-toolchain` (`leanprover/lean4:v4.36.0`).
- **Theorem Count & Axioms:** **`243/243` theorems (`146` domain theorems across Sections 1–6 `F1`–`F6` + `97` Pure-`Init` arithmetic core theorems)** — **100% literal `[]` axioms** (`0` Mathlib, `0` `propext`, `0` `Quot.sound`, `0` `Classical.choice`, `0` `sorry`, `0` `axiom`, `0` banned directives).
- **Live Kernel Verification:** Temp-isolated `lake build` `RC=0` (`0` warnings), live `VerifyAxioms.lean` `243/243` literal `[]`, live `leanchecker --fresh F1HypercarOperators` `RC=0` (`0 B` stderr), `0` `.lake/` residue left in workspace.

---

## 3. Benchmarks `M1`–`M4` Quantitative Results & Constructive Obstructions

| Bench | Operators | Key Quantitative Results | Honest Obstructions / `R5` Controls |
|---|---|---|---|
| **M1** | `F1` TJI + `F2` Freevalve/Pneumatic | Exact-Q covering ratio `8/1` (`48 -> 6`, `M=4,8` survive $\tau=12$, `M=1,2` fail); Proof-DAG reachability ($T_{\max}=10$, 100 inst): `M=8` `0.93` (`5.8125x` vs `M=1` `0.16`, `5.8125x` vs clustered `R5` `0.16`); Freevalve `2/1` vs triangle (`288/144`), `1.5697x` vs half-sine, pneumatic $k/m$ `4/1`. | `R5-01`: Clustered `M=8` (`[0..7]`) collapses covering radius to `88 > 12` (knock fail) & DAG rate `0.16`. `R5-02`: Slew ramp `r=2` imposes irreducible area loss `24` (`264 < 288`). |
| **M2** | `F3` F1 Co-State $\lambda^*$ KKT Water-Filling | Exact-Q KKT optimality (`0` improving swaps across all pairs); `SiliQuant` 32-layer dyadic-$\mathbb{Q}$ bit allocation cuts distortion **`3.1724x` (`92/29`)** at identical `128` bits (`4.0` avg); `SiliGoedel-Qwen4` 16-segment repair budget lift **`2.1786x`**. | `R5-03`: Homogeneous weights yield exact `0/1` gain (`1/1`). `R5-04`: Inverted sensitivity inflates distortion `14.01x`. `R5-05`: Round-trip efficiency `eta=4/5` creates strict no-arbitrage deadband (`0/1` transfer when spread `<= 5/4`). |
| **M3** | `F4` Malcolm Smith Inerter (`J-Damper`) | Exact-Q `F1+F2 == 0/1` & translation shift residual `0/1`; Floating Tuned Inerter-Damper (TID) cuts anti-phase $H_\infty$ peak **`8.7904x`** (`2.7778 -> 0.3160`) and 5% settling time **`7.6034x`** (`49.84s -> 6.555s`) with **`0.0` (`<= 1e-12`) common-mode drift**. | `R5-06`: Undamped pure inerter lowers resonant frequency (`3.00 -> 2.12`) while INCREASING peak (`3.9270 >= 2.7778`), proving damping coupling is mandatory. `R5-07`: Grounded mass breaks common-mode invariance (`drift=2.6277`). |
| **M4** | `F5` Kamm TV + `F6` Venturi/Helmholtz/Axial | Exact-Q Kamm TV gain **`5/2` (`2.5x`)** on Pythagorean cornering & **`4/1`** at $\alpha=3/4$; discrete Venturi floor-clamp `0/1` residual & damped `3/536870912 < 1e-6`; continuous ODE low-G `0.000001`, porpoising **`0.891813` (`28` stalls)**, active-damping cure `0.000000`, floor-clamp cure `0.000000`; Helmholtz `8/1` coherent energy; Axial-flux `3/1` pancake & `1/1` square. | `R5-08/09`: Symmetric load gives `0/1` TV gain; inner-wheel lateral saturation chokes open-diff to `0/1` while TV keeps `12/1`. `R5-10`: Above saddle-node $G=3.50$, active damping alone still stalls (`amp=0.3740`) — only floor clamping stabilizes (`0.0000`). `R5-11/12`: Alternating Helmholtz cancels `0/1`; slender drum `R/L=1/3` reverses axial leverage. |

---

## 4. Verification Gates & Hygiene Summary (`KG-F1-6`)

- **Exact-$\mathbb{Q}$ Oracle AST:** `oracle_audited=True`, `zero_floats_ast_ok=True`, `root_py_allowlist_ok=True`, inode-locked (`f1_hypercar_oracle.py`, `sha256:5b08164c...`).
- **`3x -I` Isolated Parity:** `f1_hypercar_runner.py` bit-exact across `-I -B`, `-I -O -B`, `-I -B -W error` (`sha256:1239c638...`, `0 B` stderr); `test_f1_hypercar_operators.py` **`16/16` R5 controls PASS `3x`** (`-I -B`, `-I -O -B`, `-I -B -W error`); live `f1_hypercar_verify.py --check` (`-I -B -W error`) **`CHECK PASS`** (`payload_sha256:8f220989...`); `--static-lean` fails closed (`RC=1`).
- **Audit & Hygiene:** `aletheia audit-check studies/f1-hypercar-operators-v1 --safety-scan --include-host-hygiene` **`PASS`** (`16` files, `0` leaks, `0` pycache, `0` bare_assert, `0` CRLF, `0` symlinks); `aletheia audit-check studies/f1-hypercar-operators-v1/lean --lean-audit --allow-project-import F1HypercarOperators` **`PASS`** (`2` Lean files, `0` findings/notices); `0` `.lake/`, `0` weights/binaries.

---

## 5. `ORG_EXPORT_SPEC` (Continuous Org-Capture Ready — `#7127` / `#7129`)

1. **`Foundation-0/ground0` (public, PR-first):** Drop-in Pure-`Init` Lean `4.36.0` module `Ground0/F1HypercarOperators.lean` + `VerifyAxioms.lean` (`243/243` literal `[]` axioms, `146` domain + `97` core, `packages: []`, `lake build 0w`, `leanchecker --fresh RC=0`).
2. **`Moissanite-Labs/sili-vertical` & `Moissanite-Labs/siliqwen` (public, PR-first):**
   - `F1` multi-jet orthogonal proof seeding & `2B` MTP speculative parallel lookahead (`EXP-SGQ4-V1` `SiliGoedel-Qwen4`, `5.81x` reachability under strict step deadline).
   - `F3` exact dyadic-rational KKT co-state $\lambda^*$ mixed-precision bit allocator (`SiliQuant`, `3.17x` distortion reduction at `4.0` avg bits, zero floats) & adaptive repair-turn budgeter (`2.18x` utility gain).
3. **`Moissanite-Labs/pc-wsc` (private, `[PRE-AUDIT / TEAM-OPEN]`):** `F5` Kamm $\ell_2$-ball per-channel capacity coupling & active allocation law (`r_L + r_R > 2 r_R`) + `F3` KKT shadow-price budget allocator across calibration-rank tiers.
4. **`Moissanite-Labs/holosphere` & `Foundation-0/continuum` (public, PR-first):** `F4` Malcolm Smith two-terminal relative-acceleration TID inter-layer residual damping (`8.79x` peak suppression, `0.0` common-mode translation drift) + `F2` bang-bang adaptive depth/routing envelope + `F5` $\mathbb{S}^{d-1}$ norm-ball coupling.
5. **`aska-physical` (`OptiFab`, public, PR-first):** `F2` finite-slew actuator pulse-shaping bounds, `F4` floating inerter vibration isolation, and `F6` Venturi stall-reattach floor-clamp / Helmholtz constructive phase-matching modules.
6. **`Proven-Commons/mcproof` (public, PR-first):** `F1` multi-jet orthogonal proof seeding & `F3` KKT co-state repair-turn budget allocation across formal proof DAGs.
