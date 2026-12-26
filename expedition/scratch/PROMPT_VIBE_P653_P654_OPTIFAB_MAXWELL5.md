Conduct an orthogonal physics & exact-$\mathbb{Z}/\mathbb{Q}$ tomography of **`P653` (`TopoPhotonics`, arXiv:2609.28401 -> `aska-physical/optifab`)** and **`P654` (`[REDACTED_EXCLUDED:recon_ref]-Bench` Maxwell 5-charge `18 > 16` equilibria, arXiv:2612.18501 -> `Foundation-0/point-charges`)** from `$HOME/Projects/expedition/scratch/FINDINGS_ALPHAXIV_PULSE9_DEC15.md` to build an independent zero-float exact-$\mathbb{Z}/\mathbb{Q}$ verifier and stage concrete Pure-`Init` Lean 4 (`v4.36.0`) formalization targets!

Working directory: `$HOME/Projects/expedition/scratch/p653_p654_optifab_maxwell5` (create if missing).
Read FIRST (concise slices, do NOT modify existing files!):
1. `$HOME/Projects/expedition/scratch/FINDINGS_ALPHAXIV_PULSE9_DEC15.md` (specifically the `P653` `TopoPhotonics` and `P654` `[REDACTED_EXCLUDED:recon_ref]-Bench` sections, plus any referenced scratch verifier paths inside those sections!).

Tasks (ZERO floats in mathematical checks — exact `int` / `fractions.Fraction` ONLY!):
1. **`P653` (`TopoPhotonics` -> `aska-physical/optifab` Exact Topological / Transfer-Matrix Core):**
   - Extract the exact topological photonics / SSH / transfer-matrix / Chern-or-winding / Zak-phase / dispersion-band invariant from `P653` in `FINDINGS_ALPHAXIV_PULSE9_DEC15.md` (and any referenced exact algebraic equations).
   - Build a zero-float exact-$\mathbb{Z}/\mathbb{Q}$ verification suite proving:
     - Exact transfer-matrix determinant / unimodularity ($\det M = 1$) & trace-map / band-gap inequality ($|\operatorname{tr} M| > 2$ gap vs $|\operatorname{tr} M| \le 2$ passband),
     - Exact topological phase transition boundary (`t1 = t2` gap closing, exact winding-number sign flip / chiral symmetry $\sigma_z H \sigma_z = -H$, exact zero-mode decay ratio $(-t_1/t_2)^n$ for $t_1 < t_2$ vs obstruction for $t_1 > t_2$!),
     - Exact matched-null & perturbation checks showing stability inside the topological phase and exact gap closure at the transition!
2. **`P654` (`[REDACTED_EXCLUDED:recon_ref]-Bench` Maxwell 5-Charge `18 > 16` Equilibria -> `Foundation-0/point-charges` Exact Algebraic Core):**
   - Extract the exact Maxwell 5-charge `18 > 16` equilibria configuration / polynomial system / Sturm-or-sign-change certificate from `P654` (and any referenced script/data in `FINDINGS_ALPHAXIV_PULSE9_DEC15.md`).
   - Independently verify in exact $\mathbb{Z}/\mathbb{Q}$ arithmetic (zero shared code!):
     - Exact sign-change / Sturm / rational-bracket proof that the 5-charge configuration has strictly `> 16` (specifically `18`!) distinct isolated electrostatic equilibria (breaking the naive $(n-1)^2 = 16$ Maxwell conjecture heuristic!),
     - Exact Earnshaw harmonic-Laplacian / Hessian-trace zero identity ($\Delta \Phi = 0 \implies \operatorname{tr} H(\Phi) = 0$) guaranteeing NO strict local extremum (every equilibrium is an indefinite saddle!),
     - Exact counterexample / matched-null showing a symmetric collinear/planar configuration with $\le 16$ equilibria!
3. **Standalone Certified Verifier & Audit:**
   - Write `$HOME/Projects/expedition/scratch/p653_p654_optifab_maxwell5/verify_p653_p654.py` (ZERO bare `assert`s, ZERO floats, deterministic sorted-key JSON cert `P653_P654_CERT.json` with SHA-256).
   - Verify `3× -I` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) -> byte-identical & `FAILURES=0`.
   - Run `$HOME/.local/bin/aletheia audit-check "$HOME/Projects/expedition/scratch/p653_p654_optifab_maxwell5"` -> MUST `PASS`.
4. **Write Receipt:**
   Write concise `<=15` line receipt to `$HOME/Projects/expedition/scratch/p653_p654_optifab_maxwell5_receipt.txt`:
   - `CHECKS=...`, `FAILURES=0`, `CERT_SHA256=...`, `PY_3X_PARITY=PASS`, `AUDIT_CHECK=PASS`,
   - `P653_OPTIFAB_VERDICT=...`, `P654_MAXWELL5_VERDICT=...`, `LEAN_OPTIFAB_TARGET=...`, `LEAN_POINT_CHARGES_TARGET=...`, `VERDICT=N0|N1|N2_CANDIDATE`.
