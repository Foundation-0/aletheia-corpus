# Receipt: `nedo-caelis-braid-exec` — `EXP-NEDO-CAELIS-SO3-EQ-PRECOND` (`2026-12-06 UTC`)

- **Assignment:** `#7180` (`$HOME/Projects/expedition/scratch/BRIEF_NEDO_CAELIS_BRAID.md`), `$0.00` spend, strictly CPU-only (`K-06` `poolboy` guard `--pool lean` respected, `< 400 MiB` RAM, `0` heavy local GPU loads, strict `H4` `0`-Claude, `WEIGHTS=0`, `PYCACHE=0`, `0 .lake/`, `0` 3rd-party PRs to `zhojyu/nedo`, clean Apache-2.0 attribution with 100% clean-room original code).
- **External Non-Claude Peer Steelman (`SOP-11`):** `qwen/qwen4-max` read-only review (`scratch/qwen_nedo_caelis_steelman.log`, `246.1s`) caught closed-triangle loop coplanarity ($\det G \equiv 0$, solved by gating on 3D non-coplanar star wedges + proving `cayleyGram3_triangle_loop_zero` in Lean), integer mass/stiffness degree mismatch ($s^2$ vs $s^4$, solved via mass-co-scaled homogeneous `graphMassQuad`), strongly asymmetric-$T$ $\omega=1.0$ degradation (`5.21` vs `2.11` Jacobi -> $\omega_0=0.85$ default), and 0-homogeneous curvature guard (`num > 1e-12 * ||s|| ||dg||`).

## Study Artifacts (`$HOME/Projects/expedition/studies/nedo-caelis-precond-v1/`)
- `caelis_nedo_precond.py`: 100% pure Python stdlib `CaelisSO3Preconditioner` + `ElastodynamicSystem` + exact-`Fraction` verifier (`0` bare `assert`s, `17,420` AST nodes).
- `caelis_nedo_precond_certificate.json` (`sha256: b79fbcb8d6c28f120aaaacfff4d7a9b61eda24728a52469ce98d1564717072a6`): cross-glibc bit-exact across `-I -B`, `-I -O -B`, `-I -B -W error` locally AND on GitHub Actions `ubuntu-24.04` Python 3.12.
- `test_caelis_nedo_precond_r5.py`: `10/10` positive + R5 negative mutation tests PASS across all 3 isolated modes (`0` bare `assert`s, `1,402` AST nodes).
- `verify_exact_oracle.py` (`0` shared-code imports, `0` bare `assert`s, `8,349` AST nodes) & `oracle_result.json` (`payload_sha256: 749b2c72864fd89fe3d972b907b5ab737824aece8ec2b3573e08ea0a2d876190`, bit-identical across `-I -B`, `-I -O -B`, `-I -B -W error`).
- `lean/NedoCaelisPrecond.lean`, `lean/VerifyAxioms.lean`, `lean/axioms_manifest.txt` (`sha256: 9b3fec48f3ec85cd7b359df848fec4af3a8bb7fef219b91bbff99dafc5360005`): Pure-`Init` Lean `4.36.0`.

## Kill-Gate Verification Summary (`K1` / `K2` / `K3` ALL PASS)
1. **`K1` (`SO(3)` Equivariance across `120` stdlib / `128` independent Haar rotations):**
   - `Caelis-NeDO` max relative defect: **`4.81e-16`** (stdlib) / **`8.10e-16`** (independent NumPy/SciPy) linear SPD operator; **`3.79e-16`** / **`5.74e-16`** quadratic-form invariance; **`5.58e-16`** / **`4.13e-16`** radial soft-clip (all `<= 1e-12` by 3+ orders of magnitude), rescuing Cartesian NeDO's **`35.49%`–`56.96%`** defect.
   - Zero rotation degradation: constant **`11`** PCG iterations across `10/10` rotated 3D trusses; condition-number drift **`6.15e-14`** and uniform **`1.3783×`** 1-hop soft-mode lift (`7.55e-16` relative drift) across all `128` Haar `SO(3)` rotations.
2. **`K2` (Multi-Seed Rotated Krylov/PCG & 3 Matched Nulls, `12` seeds each, stiff regime $\chi = 25$):**
   - `aniso_1000x`: `Caelis-NeDO` mean $\kappa = 258.73$ (`55.25` iters, **`1.8285×`** soft-mode lift vs Jacobi, **`1.4013×`** pure 1-hop vs 3×3 block Jacobi, **`1.5181×`** vs rotated Cartesian NeDO) vs CG (`2059.78`, `110.50`), Jacobi (`1329.31`, `100.33`), 3×3 block Jacobi (`819.51`, `88.92`), rotated Cartesian NeDO (`663.00`, `85.08`), permuted-gate null (`270.09`, `55.50`), random-frame null (`27,784.44`, `172.00`), and shuffled-topology null (`501,757.20`, `270.58`).
   - `aniso_100x`: $\kappa = 144.78$ (`49.00` iters, **`1.8124×`** vs Jacobi, **`1.3712×`** pure 1-hop vs block Jacobi, **`1.5343×`** vs rotated Cartesian NeDO) vs CG (`1110.14`, `102.50`), Jacobi (`822.73`, `95.08`), rotated Cartesian NeDO (`417.68`, `79.00`).
   - `aniso_10x`: $\kappa = 44.89$ (`30.75` iters, **`1.3211×`** vs Jacobi) vs CG (`254.61`, `62.25`), Jacobi (`201.79`, `57.83`), rotated Cartesian NeDO (`104.01`, `43.58`).
   - Honest Law-4 boundaries disclosed: dominant gain comes from the $SO(3)$ 3×3 spherical frame + 1-hop mesh topology, while 3-body Cayley gate ordering adds `~2%–4%` over permuted gates; strongly asymmetric $T = \{-0.9, +0.1\}$ degrades at $\omega=1.0$ (`5.21` vs `2.11` Jacobi), mitigated by $\omega_0=0.85$ (`2.19`).
3. **`K3` (0-Shared-Code Exact SymPy + Fraction + Catches `C2–C6` + `DetReduce`):**
   - `8/8` SymPy symbolic polynomial identities exact `0` (`R^T R - s^2 I`, `det R - s^3`, `det G - (u·(v×w))^2`, Schur identity, `dot` invariance, `B(Re) - R B(e) R^T`, 1-hop edge SOS, shared-$r_k$ 0-homogeneity).
   - Exact `Fraction`: `6×6` Sylvester leading principal minors all `> 0` (`min_1 = 154/3`, `det = 94057731853637/140625`), `10^{12}\times` shared-$r_k$ invariance exact `0/1` (`2.65e-16` float64) vs split-$r_k$ error `2295085/1647276`, `0.0` cross-component drift (disconnected + through-pin two-wing), `0.0` zero-gradient fixed point, `5.24e-16` co-rotated damped/pinned equivariance, `0`-ULP 52-bit `DetReduce` sums, `6/6` R5 negative controls caught.

## Pure-`Init` Lean `4.36.0` Verification
- **`NedoCaelisPrecond.lean` (`2,019` lines):** **`158/158 []` literal zero-axiom public theorems** (`0` `propext`, `0` `Quot.sound`, `0` `Classical.choice`, `0` `sorry`, `0` warnings; `lake build` PASS; `leanchecker --fresh` `RC=0` on `2/2` modules `NedoCaelisPrecond` & `VerifyAxioms`).
- Covers axiom-free `ZDiff` integer ring + structural reflected multivariate polynomial normalizer, `IsScaledSO3` + parametric Euler–Rodrigues `rotQ a b c d`, `det3_mul`, `cayleyGram3_eq_triple_sq` & `cayleyGram3_triangle_loop_zero`, spherical-frame `edgeBlock` equivariance/PSD, exact 1-hop edge SOS SPD + universal finite-edge mesh graph induction (`graphTotalQuad1Hop_strict_pos`, `graphTotalQuad1Hop_isScaledSO3_invariance`, `congruence_spd_transfer`), shared-$r_k$/Rayleigh secant invariance, cross-component RMS decoupling, and Pythagorean `(3,4,5)` Cartesian break witness.

## Build-in-Public Org PRs (`SOP-11b`/`14`, `apros` Prose) & Ledgers
- **`aska-physical/optifab#30`:** `https://github.com/aska-physical/optifab/pull/30` (`feat/nedo-caelis-so3-precond @ 6192cf7` off `main`, **`14/14` CI checks GREEN**).
- **`Foundation-0/ground0#17`:** `https://github.com/Foundation-0/ground0/pull/17` (`feat/wave5-pure-init-nedo-caelis @ 91fe935` stacked cleanly on PR `#16`, `verify_ground0.py` `9,142` checks `0` findings `PASS`, `verify_lean_packages.py` 3-mode static + `--build` `158/158 []` `2/2` `leanchecker --fresh` `PASS`).
- Updated `cartography/EXPERIMENTATION_QUEUE.md` & `verification/AUDIT_LOG.md`.
