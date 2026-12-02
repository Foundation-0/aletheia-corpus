# Pioneer Brief — `@neon-wall-a` (`Track S259` / `EXP-Q127` Arm A: Pure-`Init` Lean 4, Adelic `W2` & Multi-Layer Hidden Topology)

## 1. Mandatory Startup & Scope
- **First Action (Mandatory):** Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (NEVER read profiles from `publish/aletheia-corpus/`).
- **Locked Preregistration:** `$HOME/Projects/expedition/track-s259-wall-breaker-continuum/PREREG_Q127.md` (`sha256:0af035b6082dbaf85346bf4115c123ebd2ee50a746371e5259cfd4d08b6372f6`). Prior sanity anchor: `$HOME/Projects/expedition/scratch/WALL_BREAKER_SYNTHESIS_Q127.md` (`sha256:8b9b76fc38ee9947fe1d64897461219004509dc1f06e37bd086eb48e23472607`).
- **Owned Directory (Write Exclusively Here):** `$HOME/Projects/expedition/track-s259-wall-breaker-continuum/arm_a_lean_adelic/`
- **Execution Guardrails:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, `<1 GiB` RAM), `Law 4: N0` default, `WEIGHTS=0 / ELF=0 / .pyc=0 / .npy=0 / .npz=0 / .pkl=0 / CRLF=0`, zero `/home/` path literals anywhere, zero LLM vendor/model/CLI names anywhere. Keep context `<350K` (`rg -n`, `<=120L` slices, no giant inline dumps).

---

## 2. Scientific & Formal Mission (`KG_A1..KG_A6`)

### Part A1 — Pure-`Init` Lean 4.36.0 Formalization (`arm_a_lean_adelic/Lean/`)
Build a clean, self-contained pure-`Init` Lean 4 library (`leanprover/lean4:v4.36.0`, `[[lean_lib]]` only — **NO `[[lean_exe]]`** so `ELF=0`, `0` Mathlib, `lake-manifest.json` `packages: []`, `0` `sorry`/`admit`/`native_decide`/`unsafe`/`run_cmd`/`set_option` bypasses):
1. **`W1a` ($Y$–$\Delta$ Equivalence, $r=3$ Separation & Farkas Non-Cloaking Certificate):**
   - Exact rational/integer algebraic proof of $r=2$ $Y$–$\Delta$ boundary equivalence ($R_Y(2) = R_\Delta(2) = 3/2$ and full boundary current match with $g=(1/3,1/3,1/3)$).
   - Strict algebraic separation at $r=3$: prove `(3 + 2√2)/2 != 5/2` cleanly over exact integers (`8 != 4`, i.e., if $a^2 = 2$ then $(3+2a)/2 \neq 5/2$).
   - Exact rational **Farkas certificate** proving NO positive asymmetric $\Delta$ conductances $(g_{12}, g_{23}, g_{31}) > 0$ (in fact, no real triple) match symmetric $Y$ across the full 3-probe boundary DtN at $r=3$ (`y^T A = 0` identically while `y^T b = 10√2 - 14 != 0`, encoded cleanly via exact quadratic-field `a + b√2` arithmetic with zero floating point!).
2. **`W1b` (Bruhat–Tits $W^{1,r}$ Tree Capacity & $p$-Adic Critical Wall):**
   - Exact rational/integer proof of finite-depth $L$-level $p$-ary Bruhat–Tits equilibrium $R_{p,r}^{(L)} = (1 - p^{-L r^*})/(1 - p^{-r^*})$ for exact integer Hölder conjugates $r^* \in \{2, 3, 4\}$ (matching $r \in \{2, 3/2, 4/3\}$).
   - Exact $p$-adic critical wall theorem: $\lambda_c(p, r) = p^{1/(r-1)} \iff \lambda^a < p^b$ (for rational $r - 1 = a/b > 0$), plus exact-`Fraction` rescue witnesses in `arm_a_verify.py`.
3. **Live Axiom Verification (`VerifyAxioms.lean`):**
   - List `#print axioms` for EVERY public theorem, `def`, and `abbrev` in your Lean library.
   - Verify live via `lake build && lake env lean VerifyAxioms.lean` (never static-only!): confirm `0` `sorryAx`, `0` `Lean.ofReduceBool`/`Lean.trustCompiler`, and `0` `Classical.choice` (constructive / at most `propext`, `Quot.sound`, explicitly enumerated in `STAGE1_VERDICT.json`).

### Part A2 — Global Injectivity of Transverse Slope $S_d$ (`d >= 2`)
- Prove rigorously (exact finite verification $d \in \{2..7\}$ + exact analytic strict-decrease proof for all $d \ge 4$) that $S_d = \frac{1}{d-1}\ln\!\left(\frac{d^d}{4(d-1)^{d-1}}\right)$ is **strictly injective over ALL integers $d \ge 2$** ($S_2 = 0 < \dots < S_7 < S_3 < S_6 < S_5 < S_4 = \ln(4/3)$).
- Cross-verify against an independent from-scratch bisection Kirchhoff solver (`Decimal(prec=80)`, zero closed-form shortcutting) to `< 1e-40` for $d \in \{2..10\}$.

### Part A3 — `W1c` Frontier: Multi-Layer Hidden-Topology Classification & Next Sharpness Wall
Push **beyond** single-star $K_{1,d}$ using an independent from-scratch coupled nonlinear Kirchhoff solver (`Decimal(prec=80)` / exact `Fraction` where linear):
- Construct a rich suite of multi-interior-node topologies that are **100% SHADOW-EQUIVALENT at $r=2$** (identical linear DtN $\Lambda_2$!):
  1. 2 hidden vertices in series vs. 2 hidden vertices in parallel (matched $\Lambda_2$).
  2. Depth-$L$ symmetric trees ($L=1, 2, 3$) vs. interior-free complete boundary mesh $K_d$.
  3. 2-level binary star-tree vs. single star $K_{1,d}$ vs. $Y$–$Y$ bridge (4-terminal matched $\Lambda_2$).
- Compute BOTH the **first infinitesimal transverse derivative $\left.\partial_r \Lambda_r\right|_{r=2}$** AND the **second transverse derivative $\left.\partial_r^2 \Lambda_r\right|_{r=2}$** (with exact variational sensitivity / Richardson-verified central finite differences + Kirchhoff conservation residual `< 1e-45`).
- Map the **exact minimal hidden-topology equivalence classes**:
  - Derive clean closed-form / asymptotic formulas for depth-vs-width separation in series–parallel & star-chain networks.
  - Explicitly hunt for the **next sharpness wall**: do any two non-isomorphic graphs share BOTH $\Lambda_2$ AND $\left.\partial_r \Lambda_r\right|_{r=2}$ (requiring $\left.\partial_r^2 \Lambda_r\right|_{r=2}$ or remaining genuinely cloaked)? Report honestly (`Law 2`).

---

## 3. Deliverables, R4/R5 Verification & Audit Commands
Produce under `arm_a_lean_adelic/`:
- `Lean/` (`lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `WallBreakerA.lean`, `WallBreakerA/*.lean`, `VerifyAxioms.lean`)
- `arm_a_verify.py` (pure stdlib `Fraction`/`Decimal`/`math`, supporting `--run` and `--check` exact-rederivation verification, `0` bare `assert`s, strict JSON checking, live Lean `#print axioms` runner)
- `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` (100% programmatically derived from `arm_a_verify.py`, verified identical under `--check`)

Mandatory verification checks before closeout:
1. **R4 Parity:** Run `arm_a_verify.py` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (`rc=0`, identical verdicts).
2. **Domain-Valid R5 Negative Controls (hitting REAL verifiers — ZERO self-throws, ZERO early range masks):**
   - `R5_series_d2_cloaked`: $d=2$ series resistor passes through the real nonlinear solver and yields $S_2 = 0$ (cloaked at all $r>1$).
   - `R5_linear_r2_blind`: symmetric $Y$ vs $\Delta$ at $r=2$ passes through the real Farkas/DtN verifier and yields `0` residual (`< 1e-60`).
   - `R5_unweighted_tree`: unweighted tree ($\ell_k = 1$) fails the Bruhat–Tits Euler-product identity on the real tridiagonal solver.
   - `R5_bad_farkas_cert`: perturbed/invalid dual vector $y'$ submitted to the real Farkas verifier is rejected (`y'^T A != 0`).
3. **Hygiene & Audit:** Verify `0` ELF binaries / `0` `.pyc` / `0` `/home/` leaks; run:
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s259-wall-breaker-continuum/arm_a_lean_adelic/arm_a_verify.py --safety-scan --include-host-hygiene`
   - `... audit-check .../STAGE1_REPORT.md --safety-scan --include-host-hygiene`
   - `... audit-check .../STAGE1_VERDICT.json --safety-scan --include-host-hygiene`
   - `... audit-check .../Lean --lean-audit --allow-project-import WallBreakerA --safety-scan --include-host-hygiene`

---

## 4. Cross-Arm Board Handoffs & Closeout Protocol
- **Mid-Run Handoff (Mandatory):** As soon as `W1c` multi-layer series–parallel / star-chain formulas and $S_d$ bounds are verified, `post_message` (`<=8L / <=1,500 B`) tagging `@neon-wall-d` with the exact formulas and any sharpness-wall shadow twins! Watch for incoming handoffs from `@neon-wall-c` (`TrigCReal` API) and `@neon-wall-d` (neural sharpness walls).
- **Final Closeout (Mandatory):** After `update_steps` marks all steps done, call `post_message` (`<=8L / <=1,500 B`, prefix `[done]`, paths + SHA-256s + `KG_A1..A6` verdicts + live Lean axiom summary) **AND** `swarm_wait` in the **same final turn**. Never end with `tool_calls=[]`.
