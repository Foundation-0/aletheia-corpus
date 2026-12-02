# Pioneer Brief — `@neon-wall-b` (`Track S259` / `EXP-Q127` Arm B: Full Kernel Closure & 6-Pair Linear-Blind Adversarial Zoo)

## 1. Mandatory Startup & Scope
- **First Action (Mandatory):** Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (NEVER read profiles from `publish/aletheia-corpus/`).
- **Locked Preregistration:** `$HOME/Projects/expedition/track-s259-wall-breaker-continuum/PREREG_Q127.md` (`sha256:0af035b6082dbaf85346bf4115c123ebd2ee50a746371e5259cfd4d08b6372f6`). Prior sanity anchor: `$HOME/Projects/expedition/scratch/WALL_BREAKER_SYNTHESIS_Q127.md` (`sha256:8b9b76fc38ee9947fe1d64897461219004509dc1f06e37bd086eb48e23472607`).
- **Owned Directory (Write Exclusively Here):** `$HOME/Projects/expedition/track-s259-wall-breaker-continuum/arm_b_kernel_closure/`
- **Execution Guardrails:** CPU-only (`CUDA_VISIBLE_DEVICES=""`, `<1 GiB` RAM), `Law 4: N0` default, `WEIGHTS=0 / ELF=0 / .pyc=0 / .npy=0 / .npz=0 / .pkl=0 / CRLF=0`, zero `/home/` path literals anywhere, zero LLM vendor/model/CLI names anywhere. Keep context `<350K` (`rg -n`, `<=120L` slices, no giant inline dumps).

---

## 2. Scientific Mission (`KG_B1..KG_B6`)

Build ONE unified **Transverse Defect Tomograph**:
$$\mathcal{T} := \left(\left.\partial_r \Lambda_r\right|_{r=2},\; D_{\mathrm{skew}},\; \Omega_{\mathrm{loop}},\; \bar{\mu}_n\right)$$
and prove/verify **exact complementary kernel exhaustion** (plus honest residual blind-spot hunting!) across an **exact adversarial zoo of 6 linear-blind shadow pairs**, where EVERY pair is 100% indistinguishable to classical $r=2$ symmetric boundary / metric observers:

1. **Pair 1 — Symmetric Interior Cloaking ($Y$ vs. $\Delta$):**
   - Exact match under $\Lambda_2$ and $D_{\mathrm{skew}} \equiv 0$.
   - Cleanly separated by $\left.\partial_r \Lambda_r\right|_{r=2}$ (`S_3 = (1/2) ln(27/16)`), verified from scratch via nonlinear Kirchhoff equilibrium (`Decimal(prec=80)`).
2. **Pair 2 — Hall / Magnetic Skew-Coupled Network ($G_{\mathrm{sym}} + \beta J$ vs. $G_{\mathrm{sym}}$):**
   - Exact `Fraction` proof that symmetric quadratic power $P(V; \beta) = V^T I(V) \equiv V^T G_{\mathrm{sym}} V$ and radial symmetric power $\Phi(V; \beta)$ on symmetric probes are **identically blind** to $\beta$, for both symmetric and asymmetric positive $G_{\mathrm{sym}}$.
   - Cleanly separated with `0` rational error by two-probe antisymmetric reciprocity defect $D_{\mathrm{skew}}(V_1, V_2) = V_1^T I(V_2) - V_2^T I(V_1) = 2\beta\, V_1^T J V_2$.
3. **Pair 3 — Joint Adversarial Cloak (Hidden $Y$/$\Delta$ Interior + Skew Hall Coupling $\beta J$):**
   - Construct a nonlinear 3-terminal Hall–Kirchhoff network combining a hidden interior star $Y$ (vs. cloaked $\Delta$) WITH simultaneous skew-symmetric coupling $\beta J$!
   - Prove & verify via direct coupled nonlinear solver:
     - $r=2$ symmetric power sees **neither** interior topology nor $\beta$.
     - $\partial_r\Lambda_r|_{r=2}$ alone detects interior topology but misses the sign/magnitude of $\beta$ on symmetric probes.
     - $D_{\mathrm{skew}}$ at $r=2$ recovers $\beta$ exactly but cannot distinguish $Y$ from $\Delta$ (exact Schur match of $G_{\mathrm{sym}}$).
     - The joint pair $(\partial_r\Lambda_r|_{r=2}, D_{\mathrm{skew}})$ **simultaneously recovers BOTH** interior topology and $\beta$ cleanly!
4. **Pair 4 — Pure-Berry Shadow-Blindness Family ($\Delta g = 0, \Delta\Omega \neq 0$), 4-Block Cocycle & $EP_3$:**
   - Generalize pure-Berry metric blindness from a single witness to an explicit **parameterized exact-`Fraction` family** of state/bundle deformations sharing identical quantum metric / Fubini–Study tensor $g_{\mu\nu}$ ($\Delta g = 0$ identically) while producing nonzero loop holonomy / Berry curvature $\Omega_{\mathrm{loop}} \neq 0$.
   - Include an exact-$\mathbb{Q}$ 4-block non-associative / Mac Lane pentagon cocycle check AND an exact $3 \times 3$ non-normal $EP_3$ (third-order exceptional point) perturbation diagnostic tracking Krein / Petermann-factor sign structure.
5. **Pair 5 — Oblique Biorthogonal Mori–Zwanzig / Non-Normal Operator Split (`AUDIT-085R` Exactness):**
   - Construct two exact-`Fraction` non-normal operators $A_1, A_2$ having **identical eigenvalues AND identical Hermitian Schur-complement shadow** on the resolved subspace, cleanly separated by the **oblique biorthogonal projector** $P_{\mathrm{obl}} = R L^T$ ($L^T R = I$) and its exact Mori–Zwanzig memory kernel $K_m = P_{\mathrm{obl}} A Q_{\mathrm{obl}} (Q_{\mathrm{obl}} A Q_{\mathrm{obl}})^{m-1} Q_{\mathrm{obl}} A P_{\mathrm{obl}}$ (`0` Hermitian-projector conflation!).
6. **Pair 6 — Brunnian $n$-Observer Blindness Ladder ($n = 3, 4, 5$):**
   - Exact-$\mathbb{Z}$ Fox free-calculus / Magnus expansion computation of Milnor invariants $\bar{\mu}(1\dots n) = \pm 1$ on explicit Brunnian $n$-component link words ($n=3$ Borromean rings, $n=4$ 4-component Brunnian link, $n=5$ 5-component Brunnian link) proving every proper $(n-1)$-sublink has trivial linking invariants!
   - Pair with an exact-`Fraction` $n$-party XOR `RatPolymatroid` ($n=3,4,5$) proving every $(n-1)$-coalition has **identically `0`** marginal/mutual information while the $n$-ary interaction defect equals $\pm 1$.
7. **Honest Residual Blind-Spot Hunt (`KG_B5`, `Law 2`):**
   - Construct an explicit residual blind spot that STILL survives $(\partial_r\Lambda_r|_{r=2}, D_{\mathrm{skew}}, \Omega_{\mathrm{loop}})$ (e.g., an $n$-party Brunnian linkage invisible to pairwise/loop probes, or an exact discrete/gauge symmetry preserving all three components), proving why the $n$-body Massey ladder $\bar{\mu}_n$ or higher-order probes are structurally necessary!

---

## 3. Deliverables, R4/R5 Verification & Audit Commands
Produce under `arm_b_kernel_closure/`:
- `arm_b_verify.py` (pure stdlib `Fraction`/`Decimal`/`math`, supporting `--run` and `--check` exact-rederivation verification, `0` bare `assert`s, strict JSON checking)
- `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` (100% programmatically derived from `arm_b_verify.py`, verified identical under `--check`)

Mandatory verification checks before closeout:
1. **R4 Parity:** Run `arm_b_verify.py` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (`rc=0`, identical verdicts).
2. **Domain-Valid R5 Negative Controls (hitting REAL verifiers — ZERO self-throws, ZERO early range masks):**
   - `R5_reciprocal_beta_zero`: reciprocal network ($\beta = 0$) evaluated by real $D_{\mathrm{skew}}$ returns exact `0`.
   - `R5_flat_berry_bundle`: flat connection ($\Delta\Omega = 0$) evaluated by real loop holonomy returns exact `0`.
   - `R5_normal_hermitian_mz`: normal symmetric operator evaluated by real oblique vs Hermitian Mori–Zwanzig verifier shows `0` oblique-vs-Hermitian discrepancy.
   - `R5_split_link_non_brunnian`: split / unlinked $n$-component word ($n=3,4,5$) evaluated by real Fox/Magnus Milnor verifier returns $\bar{\mu}(1\dots n) = 0$ and trivial independent `RatPolymatroid` returns `0` $n$-ary interaction.
3. **Hygiene & Audit:** Verify `0` ELF / `0` `.pyc` / `0` `/home/` leaks; run `audit-check` on each deliverable individually:
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s259-wall-breaker-continuum/arm_b_kernel_closure/arm_b_verify.py --safety-scan --include-host-hygiene`
   - `... audit-check .../STAGE1_REPORT.md --safety-scan --include-host-hygiene`
   - `... audit-check .../STAGE1_VERDICT.json --safety-scan --include-host-hygiene`

---

## 4. Cross-Arm Board Handoffs & Closeout Protocol
- **Mid-Run Handoff (Mandatory):** As soon as the $D_{\mathrm{skew}}(V_1, V_2)$ linear + nonlinear $r=2+\varepsilon$ reciprocity probe protocol and joint cloak benchmarks are verified, `post_message` (`<=8L / <=1,500 B`) tagging `@neon-wall-d` with the exact probe equations and null calibration threshold for black-box neural asymmetry testing! Watch for empirical asymmetry/non-normal anomalies posted back by `@neon-wall-d`.
- **Final Closeout (Mandatory):** After `update_steps` marks all steps done, call `post_message` (`<=8L / <=1,500 B`, prefix `[done]`, paths + SHA-256s + `KG_B1..B6` verdicts + full 6-pair separation table summary) **AND** `swarm_wait` in the **same final turn**. Never end with `tool_calls=[]`.
