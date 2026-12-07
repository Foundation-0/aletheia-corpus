# Receipt: `EXP-CONTSPH-V1` — Extranumeric `Continuum-SiliSphere` Ground-Up POC & Pure-`Init` Lean `4.36.0` Theory

- **Worker:** `continuum-silisphere-poc` (`board_seq #7112`, `2026-12-06 UTC`)
- **Workspace:** `$HOME/Projects/expedition/studies/continuum-silisphere-v1/`
- **Budget / Spend / Policy (`Law 4`):** `$0.00` cloud spend, `CPU_ONLY` (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `~150 MiB` RSS), **`0` legacy `Qwen2.5`/`SmolLM2`**, `energy_power_status = CPU_ONLY_NO_ENERGY_OR_GPU_CLAIMS`, `B2` (`google/gemma-4-E2B-it`) = `DEFERRED_STAGE2_HOST_RAM_LT_12GIB_K06` (`3.5–4.0 GiB` host MemAvailable under concurrent swarm load).
- **Honest Verdict (`Law 4`):** **`PARTIAL`** (`4 / 5` pre-committed kill gates `PASS`: `KG-CS-1=True`, `KG-CS-2=False`, `KG-CS-3=True`, `KG-CS-4=True`, `KG-CS-5=True`; integrity `--check PASS`, `0` post-hoc threshold edits).

---

## 1. Phase 1: Portal Excavation, `SOP-19` Interposition & `SOP-12` Preregistration

- **Excavated Upstream Primitives:**
  - `Foundation-0/continuum` (`main` + PR `#34` `feat/continuum-core-lean`): `thesis/continuum.md` §I–§IV ($\aleph_0 < \mathfrak{c}$, observer gauge group $G_{\mathrm{obs}}$, invariant limit/Reynolds projection, $\delta_{\mathrm{emg}} \to 0$); `track-s147` 4-class finite-net obstruction taxonomy & 16-entry Periodic Table (`PT-01..PT-16`); `track-s250` `ContinuumCore` (`444` Pure-`Init` decls, `ContinuumTower`, `two_block_markov_lumpability_exact`).
  - `SiliSphere` (`track-s189`, `track-s235`, `track-s114`, `track-s164`): unit hypersphere $\mathbb{S}^{d-1}$ `safe_unit_norm`, rational `cayley_su2`, skew-symmetric `CayleyWoodburyR4` orthogonal transport, `FWHT`/`Had.16.3` isotropic mixing, `holosphere#23` `r_eff`/`v_cos` isotropy telemetry (braided with `track-s229` EpiJEPA log-det isotropy).
  - Cross-study formal interfaces: `PCWSCCompositionCert.lean` (`studies/pc-wsc-v1/`) & `PlatonicGaugeBridge.lean` (`studies/platonic-wsp-interp/`).
- **Turn-0 `SOP-19` Interposition:** Executed `portal_ingest_interpose.py` (`3/7` automated hits: `architecture_silicon`, `bio_connectome` signed-cycle frustration only w/ `NO_FORCED_BRIDGE` to biological spike kinetics, `optimization_quantization` `Had163`/`PC-WSC` Dual-Gram; explicit 7-pillar audit w/ `NO_FORCED_BRIDGE` to `OptiFab`, braided across `EXP-SGQ4-V1`, `EXP-MATH2STAT-WSP-V1`, `EXP-PLATONIC-WSP-INTERP-V1`).
- **Locked Records (`SOP-12` / `SOP-7`):**
  - `PREREGISTRATION.md` (`sha256: e0d9b2573104edc5f87886ef16501979a097f1b03b05d4b7cdb38a5d094963b7`)
  - `prereg_continuum_silisphere_v1.json` (`sha256: 125a4095949a761c2f840a90e92b4a30e6b5e9bfd615282634ea67c4cbd79b93`)
  - Queued `EXP-CONTSPH-V1` in `cartography/EXPERIMENTATION_QUEUE.md`, added `Portal 527` to `cartography/frontier_portals.md`, and logged `PREREG-CONTSPH-V1` in `verification/AUDIT_LOG.md` prior to execution.

---

## 2. Phase 2: Pure-`Init` Lean `4.36.0` Theory (`KG-CS-1 = PASS`)

- **Files:** `lean/ContinuumExtranumeric.lean` (`sha256: b3740b9a470c48d88ac66bdcfe36704428b834894ebaf36b0f5653d710b7efc0`), `lean/VerifyAxioms.lean` (`sha256: 65997effdbdf51c86190c48c302a2d91f0a534d7482925c0fe59f3be5bfc834b`), whitelisted `lakefile.toml`, `"packages": []` `lake-manifest.json`, `leanprover/lean4:v4.36.0`.
- **Kernel Verification:** Isolated `lake build` `RC=0` (`0` warnings, `0` `.lake/` left behind), `leanchecker --fresh ContinuumExtranumeric` `RC=0`, `leanchecker --fresh VerifyAxioms` `RC=0`, live `VerifyAxioms.lean` **`203 / 203` (`100.0%`) literal `[]` axioms** (`0` `propext`, `0` `Quot.sound`, `0` `Classical.choice`, `0` `funext`, `0` `sorry`, `0 B` stderr).
- **Formalized Pillars:** (1) `GaugeAction`, `IsGaugeQuotient`, constructive `quotient_universality_constructive`, Reynolds involution, `switchTriAction`; (2) `radix_slicing_aliasing_dichotomy_base3/7/13`, `radix_zero_drift_forces_collapse`, `fixed_grid_scale_obstruction_step2`, `fixed_grid_ratio_obstruction_step3`, `fixed_grid_monotone_warp_breaks_invariance`, constructive `finite_token_bucket_aliasing_obstruction`; (3) `cayley2D_normSq_exact`, `cayleySU2_unit_norm_exact`, arbitrary-$d$ `cayley_implicit_midpoint_normSq_exact` & `cayley_woodbury_rank1_normSq_exact`, `had4`/`had16` `IsScaledOrth` + `16x` spike dispersion, `coincLift`, `crossRatio_affine_invariant_cleared`, `strictOrderLift`, `signedCycle_switch_invariant` + non-collapse witnesses; (4) `L`-layer `benignNullspace_preserved_by_had16`, `dualGramQuad_had16_invariance`, `multilayer_pcwsc_drift_sum_bound`, `multilayer_continuum_zero_orbit_drift`, `multilayer_sphere_normSq_preservation`.

---

## 3. Phase 3: Ground-Up `Continuum-SiliSphere` Empirical POC (`3` Seeds: `101, 202, 303`)

Matched-parameter CPU PyTorch comparison (`param_ratio = 1.1606x <= 1.25x`, all in `88.7K–102.9K` params):

| Model | Params | Val ID Mean | **OOD Acc Mean** | E1 OOD | E2 OOD | E3 OOD | **OOD Orbit Drift (TV)** | Pred Flip | E4a Max Null | E4b Min `r_eff` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `B0` (Discrete Tok) | `91,716` | `0.6132` | `0.3288` | `0.2510` | `0.2313` | `0.5042` | `0.352322` | `0.4538` | `0.2687` | `1.4462` |
| `B1` (Euclidean Cont) | `88.7K–89.3K` | `0.6486` | `0.2635` | `0.2906` | `0.2521` | `0.2479` | `0.301861` | `0.4212` | `0.2604` | `1.2388` |
| `T1` (`SiliSphere-Core`) | `102.3K–102.9K` | `0.6333` | `0.2750` | `0.3104` | `0.2604` | `0.2542` | `0.340801` | `0.3924` | `0.2604` | `1.9386` |
| **`T2` (`Continuum-SiliSphere`)** | `100.0K–100.6K` | **`0.9569`** | **`0.8701`** | **`0.6104`** | **`1.0000`** | **`1.0000`** | **`0.001199`** | **`0.0014`** | `0.2771` | **`4.6529`** |

- **Core Findings & Honest `PARTIAL` Diagnosis (`Law 4`):**
  - `T2` beats `B0` by **`+0.5413`** and `B1` by **`+0.6066`** mean OOD accuracy (`3.6×–4.0×` above `+0.15` gate), achieves **`1.0000` (`0.0000` drift)** on both `E2` and `E3`, cuts OOD gauge-orbit drift by **`99.66%` vs `B0`** and **`99.60%` vs `B1`** (`KG-CS-3 PASS`), passes `E4a` matched nulls (`0.2771 <= 0.35`), `E4b` isotropy (`r_eff >= 4.65`, `|cos| <= 0.43`, constant collapse caught at `r_eff=1.00`), and exact sphere/Cayley norm conservation (`<= 1.79e-7`, `KG-CS-4 PASS`).
  - `KG-CS-2` fails ONLY its strict per-task floor on `E1` (`0.6104 < 0.80`, still `+0.359` vs `B0` / `+0.320` vs `B1`). Because `E1` gauge-orbit drift is near zero (`0.0036`, flip `0.42%`), this is **not** radix/symbol aliasing leakage; it isolates a genuine **2-layer pairwise relational-attention expressivity limit on 3-way associativity** over held-out unseen algebraic families — pointing directly to Stage-2 3-way/simplicial `SiliSphere` relational blocks.

---

## 4. Verification Parity, Hygiene & SHA-256 Anchors (`KG-CS-5 = PASS`)

- **Exact-$\mathbb{Q}$ Oracle (`extranumeric_oracle.py`, `5785e5575c28d814`):** `62 / 62` exact checks, `0` floats in AST, `0` bare asserts, `3x -I` bit-exact (`333e2a3b7f3c1a96e3d45237580bb402ded96fa57afa55afd82191f20f29f97f`, `payload_sha256: 39ac1fef9d2553f50d7ab11abf1d4e7a1a47ba84e2e07c9fe9677b3f79b043be`, `canonical_json_bytes=586`).
- **Live Verifier (`verify_continuum_silisphere.py --check`, `db885d2749d4cf17`):** `PASS` (`STAGE1_VERDICT.json` `2a3050acae1e65e2`, `payload_sha256: ac3c8932fdea4ad5b0e299fafd5f3599f05d39abcd6adaa407c2b20a1bff30bd`, `canonical_json_bytes=4020`; `STAGE1_REPORT.md` `6e4e310babb58041` byte-exact parity; `--static-lean` exits `RC=1` fail-closed).
- **R5 Adversarial Suite (`test_continuum_silisphere_r5.py`):** `11 / 11` tests covering `12 / 12` R5 controls (`R5-01..R5-12`) passing `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`).
- **Checksums & `audit-check`:** `SHA256SUMS` (`d6ea825a734f89b038c2174c9f5b2935cec5fc0679176f98e86eb7363317b095`, `14 / 14 OK`), `0` `.lake/`, `0` `__pycache__`/`.pyc`, `0` symlinks, `0` host leaks, `aletheia audit-check --safety-scan --include-host-hygiene --lean-audit --allow-project-import ContinuumExtranumeric` **`PASS`** (`15` files, `0` Lean findings, `0` safety findings).

---

## 5. `ORG_EXPORT_SPEC` (Drop-In Public Org PR Readiness — `SOP-11b` / `#7127` / `#7129`)

| Target Repo | Visibility / Branch | Drop-In Module Path | Ready Payload | Gate Status |
|---|---|---|---|---|
| `Foundation-0/ground0` | `isPrivate=false` (`main`) | `07-hyperspheric-geometry-and-quantization/continuum-extranumeric-lean/` | `lean/{ContinuumExtranumeric,VerifyAxioms}.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` (`203/203 []`, `leanchecker --fresh RC=0`) | Ready for `apros` PR (`0` secrets, `0` host paths, `0` internal IDs after prose pass) |
| `Foundation-0/continuum` | `isPrivate=false` (`main`) | `packages/continuum-extranumeric/` | Pure-`Init` Lean package + `extranumeric_oracle.py` (`62/62` exact-$\mathbb{Q}$) + `test_continuum_silisphere_r5.py` | Ready for `apros` PR (extends `PT-01..PT-16` & `ContinuumCore` with discrete-aliasing obstruction + quotient universality) |
| `Moissanite-Labs/holosphere` | `isPrivate=false` (`main`) | `research/continuum-silisphere-poc/` | `continuum_silisphere_poc.py`, `extranumeric_oracle.py`, `STAGE1_REPORT.md` (clean-room `SiliSphere` relational lift + `CayleyWoodburyR4` POC) | Ready for `apros` PR (`WEIGHTS=0`, CPU-only reproducible) |
| `Moissanite-Labs/pc-wsc` | `isPrivate=true` (`main`) | `lean/extensions/ContinuumExtranumericBridge.lean` | Section 4 `L`-layer `benignNullspace_preserved_by_had16` & `dualGramQuad_had16_invariance` + `multilayer_pcwsc_drift_sum_bound` | Ready for `[PRE-AUDIT / TEAM-OPEN]` PR (`isPrivate=true`) |
