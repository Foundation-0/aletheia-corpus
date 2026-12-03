# Worker Brief: `neon-interp-1` — `Track S261 / EXP-Q129` Arm 1 (Smooth & Gated Theory + Pure-`Init` Lean 4.36 Neural DAG Core)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and follow Aletheia Method Laws 1–5 + SOP-11/17/20.
Keep total context `<300K` (`rg -n` and `<=120L` slices; zero GPU / zero HF weight loading; CPU-only!).

## Grounding Anchors (Read First in Bounded Slices)
1. `$HOME/Projects/expedition/track-s261-transverse-interpretability/PREREG_Q129.md` (locked preregistration, exact `KG_1` Kill Gates & definitions — lock its SHA-256 on disk in your verifier!).
2. `$HOME/Projects/expedition/track-s261-transverse-interpretability/PRIOR_ART_AND_GAP_AUDIT_Q129.md` (exact `N0` prior-art boundaries — e.g. `2608.06631` SwiGLU, `2606.09899` HVP-AtP, `2605.14258` non-normal $J$, `2610.16349` RIFT — ensure every claim is sharply differentiated and honest `N0/N1/N2`).
3. `$HOME/Projects/expedition/track-s259-wall-breaker-continuum/arm_a_lean_adelic/` & `arm_d_neural_tomography/` (read-only! ZERO edits to `track-s259-*`!).

## Deliverable Directory
`$HOME/Projects/expedition/track-s261-transverse-interpretability/arm1_smooth_dag_theory/`

## Scientific Scope (Exact `PREREG_Q129.md` Arm 1 + `KG_1`)
1. **Smooth & Gated Depth–Width Separation Beyond ReLU (`Softplus_beta`, `GELU`, `SiLU`, `SwiGLU`):**
   - Extend `S259` Arm D's exact 8/8 identical-hyperplane `L2_w8` vs. `L3_4_4` twin (`0` 1st-order $\Delta W_{\mathrm{eff}}$) to **smooth** (`Softplus_beta`, `GELU`, `SiLU`) and **multiplicatively gated** (`SwiGLU`: $\mathrm{SiLU}(W_g x) \odot (W_u x)$) blocks!
   - Derive and verify exact analytic $\beta$-scaling laws for the **2nd-order transverse curvature / ridge-intersection bending** and **3rd-order / Lie-bracket commutator** $[J_{\mathrm{up}}, J_{\mathrm{gate}}]$ / antisymmetric Jacobian curl $D_{\mathrm{skew}}^{\mathrm{tan}}(x) = \frac{1}{2}(J(x) - J(x)^T)$ at shared ridge intersections $H_a \cap H_b$.
   - Explicitly prove and empirically verify the **honest $\beta \to 0$ smooth-washout boundary** and **RMSNorm / radial gauge invariance** (where transverse signals vanish or collapse cleanly, Law 2!).
2. **Pure-`Init` Lean 4.36 Neural DAG Core (`lean/` — 0 Mathlib, 0 `Classical.choice`, 0 `sorryAx`, `packages=[]`):**
   - Build in `/tmp/s261_arm1_lean_build` (`lake build && lake env lean VerifyAxioms.lean`), copy ONLY `.lean`/`lakefile.toml`/`lean-toolchain` into `arm1_smooth_dag_theory/lean/` (ZERO `.lake` or build artifacts inside `expedition/`!).
   - Before running `lake build`, check `MemAvailable >= 6 GiB` (keep `-j 2` max so we respect sibling Lean builds!).
   - Machine-check in pure `Init` Lean 4.36 (`--live-lean` `#print axioms` clean, `0` `Classical.choice`/`sorryAx`):
     a. **Series-vs-Parallel Directed Neural DAG Cumulant Sign Law ($\kappa_2$):** Lift `S259`'s symmetric circuit $\kappa_2 = \partial_r^2 \ln C|_2$ to directed neural path-aggregation graphs (serial layer composition vs. parallel multi-head/branch superposition with identical $r=2$ effective gain!): prove exact $\kappa_2^{\mathrm{ser}} \le 0$ (`< 0` strictly on non-degenerate split) vs. $\kappa_2^{\mathrm{par}} \ge 0$ (`> 0` strictly on non-degenerate split), plus exact `(-1, 0, +1)` witness triple!
     b. **Gated-Block (SwiGLU / Bilinear Gate) Exact Antisymmetric Curl Identity:** Prove that a symmetric/untied vs. bilinear gated residual map $x \mapsto x + (u \cdot x)(v \cdot x) w$ has exact nonzero antisymmetric Jacobian curl $J - J^T$ whenever routing vectors are non-collinear, whereas any scalar-potential gradient block $\nabla \Phi(x)$ has identically **zero** curl ($J - J^T = 0$, Schwarz/Hessian symmetry) — cleanly separating **conservative/symmetric metric transport** from **non-conservative directional routing**!
     c. **Clone-Splitting & Radial-Gauge Identifiability Obstruction:** Machine-check the exact gauge symmetries that remain blind to 2nd-order black-box derivatives (clone-splitting + positive rescaling in homogeneous/gated blocks) so our paper's theorem statement has **airtight necessity + sufficiency boundaries**!
3. **Self-Contained Verifier (`arm1_verify.py`) + Reports:**
   - Must support `--test` (running domain-valid R5 adversarial tamper controls — zero self-throws `require_ok(False)` or range masks!), `--check` (defaulting to `--live-lean` verification + `3x -I` parity, verifying disk SHA-256 of `PREREG_Q129.md` and all Lean files, strict JSON parsing, zero float-in-exact-Q paths, exact `_strict_json_eq(rederived, verdict)`).
   - Output `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` (with `KG_1` pass/fail truthfully computed from measurements, zero hardcoded `True`).
   - Run `3x` `python3 -I -B arm1_verify.py --check` + `python3 -I -B arm1_verify.py --test`, verify `0` `.lake`/`__pycache__`/ELF/CRLF/symlinks, and run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <file> --safety-scan --include-host-hygiene` (1 path per invocation, plus `--lean-audit` on the Lean project!).

## Closing Protocol (`SOP-17` — MANDATORY)
Post a concise `<=8`-line / `<=1,500 B` `[done]` summary to the swarm board with exact Lean decl count + axiom breakdown, `KG_1` numbers, and file SHAs (`arm1_verify.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`), and call `swarm_wait(since=<last_seq>)` in the **SAME final turn**. Never end with `tool_calls=[]`.
