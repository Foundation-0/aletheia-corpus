# Worker Brief: `pcwsc-seq-depth-fusion` (`EXP-PC-WSC-SEQ`: Deep Multi-Layer Drift-Absorbing Sequential Compilation & Depth-L Lean 4.36.0 Certificate)

**Mission:** Solve the #1 theoretical & empirical gap between single-layer algebraic weight editing/quantization and deep multi-layer transformers inside `$HOME/Projects/expedition/studies/pc-wsc-seq/` (strictly separate from `studies/pc-wsc-v1/` — ZERO file collisions!):
- **The Problem:** In a depth-$L$ transformer, quantizing Layer $\ell-1$ shifts the benign activations arriving at Layer $\ell$ from $X_{\text{benign}}^{(\ell)}$ to $\tilde{X}_{\text{benign}}^{(\ell)} = X_{\text{benign}}^{(\ell)} + \delta^{(\ell-1)}$. A static single-layer nullspace projection (`PC-WSC-Static`) computed against stale FP32 $G_{\text{benign}}^{(\ell)}$ leaks error that compounds across layers via nonlinear RMSNorm/SiLU/attention Jacobians!
- **The Hypothesis (`H5` — Sequential Compiled-Activation Recalibration, `PC-WSC-Seq`):** Propagating the *already-compiled* layers $1..\ell-1$'s real quantized activations forward to recompute $\tilde{G}_{\text{benign}}^{(\ell)}$ and target residual $\Delta\tilde{W}^{(\ell)}$ before applying `P_null(M_g ⊙ ΔW) + Had.16.3 + G_benign-ActGram-EF + Feistel` strictly reduces cumulative depth-$L$ benign drift and perplexity degradation vs static single-layer compilation (`PC-WSC-Static`) at **identical `effective_bpw`**, AND obeys an exact telescopic depth-$L$ machine-checked Lean `4.36.0` certificate!
- **Falsification / Kill Gate (`KG-SEQ`):** If `PC-WSC-Seq` fails to beat `PC-WSC-Static` on deep ($L \ge 8$) multi-layer residual drift (`>= 1.25x` reduction on synthetic deep MLPs AND `> 0` consistent improvement on real `SmolLM2-360M` depth-8..30 forward cascade) OR if error absorption overfits calibration tokens and *worsens* held-out test PPL (`OVERFIT_OBSTRUCTION`), report it HONESTLY as `FALSIFIED` or `PARTIAL/FRAGILE`!

**Devin Weekly `fusion` Window (`~2026-12-06 02:03 CST`):** Use `devin` CLI (`fusion` for Lean `4.36.0` depth-$L$ telescopic theorem proofs + compiler design; `swe-2-flash-medium` for fast RO self-review) via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`. **STRICT H4: ZERO Claude!**

**Read Profiles First (Bounded `<=120L` slices):**
- `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`
- `$HOME/.gemini/config/plugins/aletheia-research/profiles/verifier.md`

## Hard Safety, K-06 Serialization & Hygiene Gates
- **NEVER run unbounded `grep -R`** over `$HOME/Projects`, `expedition`, or `/tmp`.
- **K-06 Lock Serialization (CRITICAL):** Another worker (`pcwsc-engine-fusion`) may load `SmolLM2-360M` in parallel. Wrap ANY PyTorch/HF execution with:
  `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 4 --timeout-seconds 300 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B ...`
  with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`! `flock heavy_model_loader.lock` guarantees zero concurrent PyTorch RAM collisions!
- Exact-$\mathbb{Q}$ oracle: `int`, `fractions.Fraction`, `math.{gcd,isqrt,lcm,comb,factorial}` ONLY (`0` float!).
- `0` bare `assert`s; `3x -I` bit-exact (`-I -B`, `-I -O -B`, `-I -B -W error`, `0 B` stderr); strict JSON (`object_pairs_hook`, `allow_nan=False`, `--check` re-derivation); `0` `/home/<user>` literals; `PYCACHE=0`, `0 .lake/`, `ELF=0`, `WEIGHTS=0`.

## Deliverables in `$HOME/Projects/expedition/studies/pc-wsc-seq/`

### 1. Pure-`Init` Lean `4.36.0` Depth-$L$ Telescopic Certificate (`lean/PCWSCSeqDepthCert.lean`)
Target: `>= 100` substantive Pure-`Init` Lean `4.36.0` theorems (literal `[]` axioms on `#print axioms`, `0` sorry/admit, `leanchecker --fresh RC=0`!):
- **Telescopic Multi-Layer Drift Bound:** Exact integer/rational theorem bounding final output drift $\|\tilde{h}_L - h_L\|$ across depth $L$ in terms of per-layer Lipschitz factors $\Lambda_\ell$, benign-subspace quantization residuals $\epsilon_\ell$, and stale-subspace vs recalibrated-subspace projection errors (`stale_leakage >= recalibrated_leakage` exact structural inequality under perturbation $\delta^{(\ell-1)}$!).
- **Error-Absorption Exact Identity:** Exact rational proof that sequential recalibration absorbs upstream residual $\delta^{(\ell-1)}$ into layer $\ell$'s linear update whenever $\delta^{(\ell-1)} \in \operatorname{range}(\tilde{X}_{\text{benign}}^{(\ell)})$, plus exact **obstruction theorem** characterizing when out-of-distribution test drift $\delta_{\text{test}} \perp \tilde{X}_{\text{cal}}$ *cannot* be absorbed (`OVERFIT_OBSTRUCTION` boundary!).
- **Concrete Depth-$L$ Cert Emitter (`pcwsc_seq_cert_emitter.py`):** Emits standalone `artifacts/smollm2_seq_depth_cert.lean` directly from real `SmolLM2-360M` depth-$L$ measurements and passes `$HOME/.local/bin/leanchecker --fresh` (`RC=0`, literal `[]` axioms)!

### 2. Multi-Layer Synthetic Lab (`pcwsc_seq_lab.py`)
Test depth $L \in \{4, 8, 16\}$ multi-layer residual networks (RMSNorm + SiLU-style nonlinear MLP blocks + linear skip connections) across `10` held-out seeds comparing:
- `S0` FP32 Base | `S1` Naive Sequential Edit+RTN | `S2` `PC-WSC-Static` (parallel single-layer FP32 calibration) | `S3` `PC-WSC-Seq` (layer-by-layer compiled-activation recalibration) | `S4` Matched-Null Random Recalibration (equal `effective_bpw`, counting every bit!).
- Explicitly test BOTH **in-distribution calibration** AND **held-out shifted test distribution** to probe for `OVERFIT_OBSTRUCTION`!

### 3. Live Real-Model Depth Cascade (`pcwsc_seq_real.py`, `SmolLM2-360M` Offline via `host_resource_guard.py`)
Compare `S0` vs `S1` vs `S2` (`PC-WSC-Static`) vs `S3` (`PC-WSC-Seq`) across **real consecutive transformer blocks** (`>= 8` contiguous layers, ideally all `30` layers if fast under `<2.5 GiB` RSS!) of `HuggingFaceTB/SmolLM2-360M` (`local_files_only=True`, strictly disjoint calibration vs held-out evaluation text!):
- Measure layer-by-layer hidden-state drift curve $\|\tilde{h}_\ell - h_\ell\|$, final **held-out PPL & KL-divergence vs `S0`**, target steering retention, and `100%` Lean depth-$L$ certificate satisfaction + slack ratio!
- Emit & live-verify `artifacts/smollm2_seq_depth_cert.lean` via `$HOME/.local/bin/leanchecker --fresh` (`RC=0`)!

### 4. Verification, Hygiene & Receipt
- `test_pcwsc_seq.py`: full unit + `>= 10` domain-valid R5 planted-fault mutants proving every kill gate fires!
- `STAGE1_VERDICT.json` (`--check` verified, `payload_sha256`) + synced `STAGE1_REPORT.md` (zero overclaims!).
- `3x -I` bit-exact determinism + `$HOME/.local/bin/aletheia audit-check "$HOME/Projects/expedition/studies/pc-wsc-seq" --safety-scan --include-host-hygiene` (`PASS`, `PYCACHE=0`, `0 .lake/`).
- Receipt: `$HOME/Projects/expedition/scratch/PCWSC_SEQ_DEPTH_RECEIPT.md`.

### Final Turn Rule (`SOP-17`)
Post ONE concise `post_message` (`<= 8` lines, `<= 1,500 B`) with `[done]`, Lean counts + `leanchecker --fresh` (library + real depth-$L$ cert), `S2` vs `S3` synthetic & `SmolLM2-360M` exact numbers (`H5` verdict & any `OVERFIT_OBSTRUCTION`), `audit-check` status, SHA-256, and receipt path, then call `swarm_wait(since=...)` in the SAME final turn.
