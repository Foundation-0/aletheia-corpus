# Brief: `probe-s230-hinged-anna` — Track S230 Live RTX 3080 GPU (`Law 2 Steelman` of `Track S229`: Hinged Spectral-Floor `ANNA + max(0, H_min - S_epi)^2`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first.
HARD RULE: Strictly non-Claude work. You are the **SOLE** live GPU worker (`K-06` Single-Loader Guard).

## Scientific Motivation (Direct Law-2 Steelman of `Track S229`'s CS-06 Obstruction!)
In `Track S229` (`track-s229-anna-epijepa-gpu/` — inspect `PREREG.json` & `STAGE1_VERDICT.json` in bounded slices to keep the EXACT same tasks, architectures, seeds `101/202/303`, splits, and anchors!), unconstrained isotropic `EpiJEPA` (`-lam * log2 det(I + eta Z^T Z)`) completely cured `ANNA`'s Rank-1 antipodal collapse (`rank 1.000 -> 31.619`, `cf 1.0 -> 0.0`, `KG-1 PASS`), **BUT** over-inflated 2D/3D manifold & Fourier representations all the way to ambient dimension (`31.4/32`), hurting Task 2 reconstruction MSE (`-65%`) and Task 1 seed-303 grokking (`96.26%`).

**Exact Operator Repair (`HINGED_EPI`):**
Replace unconstrained `-lam * S_epi` with the **hinged intrinsic-dimension spectral floor**:
$$L_{\mathrm{hinge}}(Z) = \lambda_{\mathrm{epi}} \cdot \max\bigl(0,\; H_{\min} - S_{\mathrm{epi}}(Z)\bigr)^2, \quad S_{\mathrm{epi}}(Z) = \frac{1}{2}\log_2 \det\!\left(I + \eta\, \tilde{Z}^\top \tilde{Z}\right)$$
where $H_{\min}$ corresponds to a modest intrinsic-rank floor ($r_{\mathrm{eff}} \approx 6..8$ instead of ambient $d = 32$ — **set strictly analytically from intrinsic task geometry BEFORE running live GPU, locked in `PREREG.json`, ZERO test-set tuning!**).
- At Rank-1 collapse ($r = 1$), $S_{\mathrm{epi}} \ll H_{\min}$, so the hinged barrier fires strongly and restores non-collapsed rank!
- Once representations span the genuine low-dimensional torus/sphere/Fourier ring ($S_{\mathrm{epi}} \ge H_{\min}$), $\nabla L_{\mathrm{hinge}} \equiv 0$, preserving `ANNA`'s fast grokking AND Dirichlet smoothness without ambient over-inflation!

## Preregistered Matrix (`Track S230` -> `$HOME/Projects/expedition/track-s230-hinged-anna-gpu/`, 3 Seeds `101, 202, 303`)
Evaluate on the EXACT same Probe 0 (`R5_RANK1`), Task 1 (`(a+b) mod 97`), and Task 2 (Torus/Sphere AE) across **6 Arms + R5 controls**:
1. `BASELINE_STD` (standard MLP / AE)
2. `ANNA_ORIG` (faithful upstream `ANNA`)
3. `ANNA_EPI_UNCONSTRAINED` (`S229` unconstrained isotropic `EpiJEPA` anchor showing ambient over-inflation)
4. **`ANNA_HINGED_FLOOR` (Primary Candidate):** `ANNA` + `lam * max(0, H_min - S_epi)^2` (with $H_{\min}$ set analytically in `PREREG.json` from $r_{\mathrm{floor}} = 6$ isotropic formula, zero tuning on test!)
5. **`ANNA_HINGED_MOD` (Secondary Pre-Registered Spec):** Same hinged floor at $r_{\mathrm{floor}} = 10$ (testing floor-width sensitivity cleanly without peeking!)
6. **R5 Must-Fail Controls:** `R5_RANK1_COLLAPSE_INJECT` (must verify `ANNA_ORIG` collapses `cf=1.0` while `ANNA_HINGED_FLOOR` achieves `cf=0.0` & `r >= r_floor`!), `R5_WRONG_SIGN_HINGE` (`-max(0, H_min - S_epi)^2` pushing *into* collapse — must fail!), `R5_SHUFFLED_LABELS` (Task 1 must stay `< 5%`).

## Preregistered Kill Gates (Lock in `PREREG.json` BEFORE GPU Execution!)
- **`KG-1` (Rank-1 Collapse Immunity Without Ambient Over-Inflation):** On Probe 0 (`R5_RANK1`), `ANNA_HINGED_FLOOR` achieves `collapse_frac == 0.0` and `r_eff >= r_floor * 0.9` (vs `ANNA_ORIG` `r = 1.0`, `cf = 1.0`), AND on Task 2 achieves strictly lower rank inflation than `ANNA_EPI_UNCONSTRAINED` (`r_hinged < 0.6 * r_unconstrained`, `p < 0.01`).
- **`KG-2` (Task 1 Grokking Restored & Beats Baseline):** Across all 3 seeds on `(a+b) mod 97`, `ANNA_HINGED_FLOOR` achieves `3/3` grokking (`>= 99.5%` val accuracy on EVERY seed!) AND strictly faster mean steps-to-grok than `BASELINE_STD` (beating `S229`'s `98.75%` unconstrained arm!).
- **`KG-3` (Task 2 Pareto Win Over BOTH `ANNA_ORIG` AND `ANNA_EPI_UNCONSTRAINED`):** Across all 3 seeds on Torus/Sphere AE, `ANNA_HINGED_FLOOR` strictly beats `ANNA_EPI_UNCONSTRAINED` on BOTH MSE (`>= 25%` lower) AND Dirichlet smoothness (`E_Dir` `>= 30%` lower), AND strictly beats `ANNA_ORIG` on held-out MSE (`>= 15%` lower) while preserving strictly better `E_Dir` than `BASELINE_STD`!
- **`KG-4` (Hardware & Hygiene):** Peak VRAM `<= 2.0 GiB`, teardown `torch.cuda.memory_allocated() == 0`, post-run `nvidia-smi < 50 MiB`, live NVML energy fields (`nvml_avg_power_w`, `energy_j_per_step`, `energy_j_per_sample`, `energy_wh_run` + uncontrollable-variables disclaimer), `>= 28` offline R5/closure probes blocked, strict JSON/AST hardening (no `1e999->inf`, full `ast.walk`, `type(a) is type(b)`), `6x -I` R4 `--check` bit-identical, `audit-check --safety-scan --include-host-hygiene --strict-ancestors PASS`, zero leaks.

## Mandatory Host Resource Guard (`K-06` + `1-Pass GPU`)
1. Run `--cpu-selftest` & `--torch-selftest` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) and lock `PREREG.json` BEFORE touching GPU0.
2. Wrap live GPU execution in `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900` (`NotificationTimeoutSeconds: 300`, flush `STAGE1_VERDICT.json` BEFORE teardown, confirm `memory_allocated() == 0` & `nvidia-smi < 50 MiB`).
3. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with verdict, 3-seed metrics across all arms, VRAM, NVML energy, SHA-256s) + `swarm_wait` in the SAME final turn.
