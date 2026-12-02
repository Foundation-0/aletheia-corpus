# Pioneer Brief — `@neon-wall-c` (`Track S259` / `EXP-Q127` Arm C: Pisot Contracting Window vs. Period Ring & Pure-`Init` `TrigCReal`)

## 1. Mandatory Startup & Scope
- **First Action (Mandatory):** Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (NEVER read profiles from `publish/aletheia-corpus/`).
- **Locked Preregistration:** `$HOME/Projects/expedition/track-s259-wall-breaker-continuum/PREREG_Q127.md` (`sha256:0af035b6082dbaf85346bf4115c123ebd2ee50a746371e5259cfd4d08b6372f6`). Prior sanity anchor: `$HOME/Projects/expedition/scratch/WALL_BREAKER_SYNTHESIS_Q127.md` (`sha256:8b9b76fc38ee9947fe1d64897461219004509dc1f06e37bd086eb48e23472607`).
- **Owned Directory (Write Exclusively Here):** `$HOME/Projects/expedition/track-s259-wall-breaker-continuum/arm_c_pisot_period/`
- **Read-Only `S250` Reference Anchor (DO NOT MUTATE `S250`!):**
  - Directory: `$HOME/Projects/expedition/track-s250-continuum-core-option2/core/` (`leanprover/lean4:v4.36.0`)
  - `ContinuumCore/RatQ.lean` (`sha256:3f7b726235a34085acf7916bb00b2715b8a331c918228500d9eee1a4238b2143`)
  - `ContinuumCore/ConstructiveReal.lean` (`sha256:5ed4f097230370a342fd4b3f5e6176bc692176436af7e556849e5c9729a8fce0` — defines `RatInterval`, `RegReal`, `CReal`, `piMachinInterval`, `piMachinTower`)
  - `ContinuumCore/SinEnclosure.lean` (`sha256:a7b939b460aae9b0e70f2da211857143a2411c4caa3dea3c94258053648a078e` — defines `sinTerm`, `sinPartial`, `sinReg`)
  - `VerifyAxioms.lean` (`sha256:2c647b35894df3292b5a2532742fc0f409a96e17bb3a1ef6d2f6ca11c2998195`)
- **Execution Guardrails:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, `<1 GiB` RAM), `Law 4: N0` default, `WEIGHTS=0 / ELF=0 / .pyc=0 / .npy=0 / .npz=0 / .pkl=0 / CRLF=0`, zero `/home/` path literals anywhere, zero LLM vendor/model/CLI names anywhere. Keep context `<350K` (`rg -n`, `<=120L` slices, no giant inline dumps).

---

## 2. Scientific & Formal Mission (`KG_C1..KG_C6`)

### Part C1 — Pure-`Init` Lean 4.36.0 Analytic Bridge (`arm_c_pisot_period/Lean/TrigCReal.lean`)
Build a clean, self-contained pure-`Init` Lean 4.36.0 library inside `arm_c_pisot_period/Lean/` (`[[lean_lib]]` only — **NO `[[lean_exe]]`** so `ELF=0`, `0` Mathlib, `lake-manifest.json` `packages: []`, NEVER mutating `track-s250-continuum-core-option2/`! Record the verified `S250` SHA-256 hashes in your module header & verdict):
1. Define constructive pure-`Init` `cosCReal` and `sinCReal` over exact rational intervals / Bishop regular Cauchy reals (`RatQ` / `RegReal`, compatible with `S250`'s `RatInterval`/`RegReal`/`piMachinInterval` architecture — you may reuse minimal clean primitives inside your own `TrigCReal` library).
2. Prove the exact **Chebyshev recurrence / identity** `2 cos(n θ) = T_n(2 cos θ)` (formalized cleanly via exact Chebyshev polynomials `T_n : RatQ -> RatQ` and exact trig recurrence / cos-addition witness).
3. Prove at least ONE complete **end-to-end unconditional $\theta / \pi \notin \mathbb{Q}$ irrationality theorem** in pure-`Init` Lean 4 (e.g., Niven's rational-cosine theorem / Chebyshev denominator growth proving if $2\cos\theta \in \mathbb{Q} \setminus \{0, \pm 1, \pm 2\}$ — such as $\cos\theta = 1/3$ or $3/5$, where $2\cos\theta = 2/3$ or $6/5$ — then $\theta/\pi \notin \mathbb{Q}$ unconditionally, because $T_n(2\cos\theta)$ can never equal $2$ for any $n \ge 1$ by exact $p$-adic / denominator-valuation induction!).
4. Run live `lake build && lake env lean VerifyAxioms.lean` covering EVERY public theorem, `def`, and `abbrev`: verify `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`/`Lean.trustCompiler`, `0` Mathlib!

### Part C2 — Pisot vs. Non-Pisot/$\pi$ Discreteness & Quasicrystal Wall-Breaker Tomography
Using exact algebraic arithmetic (`Fraction`, algebraic-integer ring arithmetic over $\mathbb{Z}[\theta]$) and `Decimal(prec=80)`:
1. **Contracting-Window Separation Radius $h(\Lambda_N)$:**
   - Construct explicit cut-and-project / $\beta$-expansion discrete sets $\Lambda_N$ for:
     - Quadratic Pisot: golden ratio $\phi = (1+\sqrt{5})/2$ ($x^2 - x - 1 = 0$)
     - Cubic Pisot 1: Tribonacci $\tau_3$ ($x^3 - x^2 - x - 1 = 0$)
     - Cubic Pisot 2: plastic constant $\rho$ ($x^3 - x - 1 = 0$)
     - Non-Pisot algebraic controls: Salem / Perron numbers (e.g., Lehmer/Salem degree-4 or Perron root with conjugate $|\theta_i| > 1$)
     - Transcendental control: $\beta = \pi$
   - Measure the minimum nonzero pairwise separation $h(\Lambda_N) = \min_{x \neq y \in \Lambda_N} |x - y|$ across growing $N$: confirm uniform strictly positive separation bound $h(\Lambda_N) \ge c(\theta) > 0$ for all three Pisot numbers vs. collapse $h(\Lambda_N) \to 0$ for $\beta = \pi$ and non-Pisot Perron control!
2. **Fricke–Vogt Rational Trace Map & Quasicrystal $W^{1,r}$ Wall-Breaker Probe:**
   - Compute exact-`Fraction` Fricke–Vogt trace map iterations $(x_{n+1}, y_{n+1}, z_{n+1}) = (y_n, z_n, y_n z_n - x_n)$ and verify exact conservation of $I = x_n^2 + y_n^2 + z_n^2 - x_n y_n z_n - 4$ across $n = 0..20$ on Fibonacci/Sturmian phason chains.
   - Hit **Fibonacci / Pisot quasicrystal resistor networks** (with internal phason shift parameter $c_\perp \in E_\perp$) with our nonlinear $W^{1,r}$ Kirchhoff probe $\left.\partial_r \Lambda_r\right|_{r=2}$ (solved from scratch, matching $r=2$ effective resistance across shifted phason configurations!):
     - Test explicitly: *Does $\left.\partial_r \Lambda_r\right|_{r=2}$ detect hidden phason flips $c_\perp \in E_\perp$ that preserve linear $r=2$ total conductance?*
     - Compare the $\partial_r \Lambda_r|_{r=2}$ spectral fingerprint of Pisot quasicrystal chains vs. periodic crystals (R5 control) AND vs. $p$-adic Bruhat–Tits trees (`W2`)!

### Part C3 — Nonlinear Borel–Écalle Resurgence × Period Ring (`Painlevé I`)
- Compute exact rational perturbative coefficients $u_n \in \mathbb{Q}$ of **Painlevé I** ($u^2 - \frac{1}{6}u'' = z$, asymptotic expansion $u(z) \sim \sqrt{z}\sum_{n=0}^{\infty} u_n z^{-5n/2}$ with exact recursion) to order **$N \ge 40$** using exact `Fraction` arithmetic (zero float drift in coefficients!).
- Extract the leading & subleading Stokes constant via high-order Richardson acceleration on the factorial growth ratio, verifying the exact period lock:
  $$S_1 = -i\sqrt{\frac{3}{5\pi}} \quad\Longleftrightarrow\quad S_1^2 \cdot \pi = -\frac{3}{5} \in \mathbb{Q}$$
  to tight verified precision, AND verify the **non-Abelian multi-instanton transseries signature** (nonlinear quadratic coupling $u^2$ generating all $k$-instanton sectors $e^{-k A z^{5/4}}$ with nontrivial Stokes automorphism) against an explicit **linearizable Riccati R5 control** (where the transseries truncates / linearizes!).
- Log an explicit Law-5 anti-smuggling boundary separating Type P (algebraic contracting window) from Type $\Pi$ (period/Stokes ring).

---

## 3. Deliverables, R4/R5 Verification & Audit Commands
Produce under `arm_c_pisot_period/`:
- `Lean/` (`lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `TrigCReal.lean`, `TrigCReal/*.lean`, `VerifyAxioms.lean`)
- `arm_c_verify.py` (pure stdlib `Fraction`/`Decimal`/`math`, supporting `--run` and `--check` exact-rederivation verification, `0` bare `assert`s, strict JSON checking, live Lean `#print axioms` runner)
- `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` (100% programmatically derived from `arm_c_verify.py`, verified identical under `--check`)

Mandatory verification checks before closeout:
1. **R4 Parity:** Run `arm_c_verify.py` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (`rc=0`, identical verdicts).
2. **Domain-Valid R5 Negative Controls (hitting REAL verifiers — ZERO self-throws, ZERO early range masks):**
   - `R5_periodic_crystal_phason_null`: periodic resistor chain under index shift produces `0` $\partial_r\Lambda_r|_{r=2}$ change on the real Kirchhoff solver.
   - `R5_non_pisot_collapse`: non-Pisot Perron/transcendental $\pi$ evaluated by the real separation-radius verifier collapses ($h(\Lambda_N) \to 0$).
   - `R5_riccati_linearizable`: linearizable Riccati / Euler-series ODE evaluated by the real resurgence verifier shows trivial Abelian/single-sector Stokes behavior vs Painlevé I.
   - `R5_rational_angle_control`: rational angle $\cos\theta = 1/2$ ($2\cos\theta = 1 \in \mathbb{Z}$) reaches $T_3(1) = -2, T_6(1) = 2$ (finite order, NOT irrational), contrasting cleanly with $\cos\theta = 1/3$.
3. **Hygiene & Audit:** Verify `0` ELF / `0` `.pyc` / `0` `/home/` leaks; run `audit-check` individually on `arm_c_verify.py`, `STAGE1_REPORT.md`, `STAGE1_VERDICT.json`, and `Lean` (`--lean-audit --allow-project-import TrigCReal --safety-scan --include-host-hygiene`).

---

## 4. Cross-Arm Board Handoffs & Closeout Protocol
- **Mid-Run Handoff (Mandatory):** Once `TrigCReal.lean` passes live `#print axioms` and Pisot-vs-Period spectral diagnostics are verified, `post_message` (`<=8L / <=1,500 B`) tagging `@neon-wall-a` and `@neon-wall-d` with the `TrigCReal` bridge API + Pisot-vs-Period spectral test criteria (so Arm D can check neural weight singular-value / eigenvalue spectra against Type P vs Type $\Pi$!).
- **Final Closeout (Mandatory):** After `update_steps` marks all steps done, call `post_message` (`<=8L / <=1,500 B`, prefix `[done]`, paths + SHA-256s + `KG_C1..C6` verdicts + live Lean axiom summary + Painlevé I $S_1^2 \pi$ accuracy) **AND** `swarm_wait` in the **same final turn**. Never end with `tool_calls=[]`.
