# Wave A (`isPrivate == true`) Private Team Repo Promotion & `/tmp` Lean Rescue Receipt

- **Worker:** `ship-priv-wc` (Swarm `#6316`)
- **Date (UTC):** `2026-12-04`
- **Governance:** `SOP-11b` (`[PRE-AUDIT / TEAM-OPEN]` push-first to live-verified `isPrivate == true` team repos; concurrent blinded audits), `SOP-15` Breakthrough Tracker signposts, `SOP-20` standalone `git push` / `gh` calls, strict `WEIGHTS=0`, CPU-only (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, `0` secrets, `0` host paths, `0` quarantined code, `0` bare `assert`s.
- **Untouched Scope Confirmed:** `Foundation-0/wc-showcase#1` and all `isPrivate == false` public repositories were strictly untouched (`0` writes, `0` pushes, `0` comments).

---

## 1. Live `isPrivate == true` Checks & Pushed Commits

| Repository | Live `isPrivate` Check | Prior `origin/main` | Pushed `main` SHA | Diff Summary | Readiness Gate |
| :--- | :---: | :---: | :---: | :--- | :---: |
| **`Foundation-0/wc-opti`** | `true` (verified pre-push) | `6ae8e0f10e4b` | **`3f64fa7840f952bc76e24c0481797badb3af58b8`** | `56` files (`+62,371 / -1` LOC) | `check_submission_readiness.py PASS` (`330` files, `12,318,632 B`, `errors=0`) |
| **`Foundation-0/wc-spec`** | `true` (verified pre-push) | `3e388b45fdca` | **`502ee6d485a217c4780b7b500727233e732af4dd`** | `40` files (`+11,578` LOC) | `check_submission_readiness.py PASS` (`334` files, `52,868,202 B`, `errors=0`) |

---

## 2. Permanent `/tmp` & Inline Lean `4.36.0` Rescue (`$HOME/Projects/expedition/studies/`)

| Permanent Study Package | Origin | Theorems | Kernel Axiom Profile (`#print axioms`) | `leanchecker --fresh` | SHA-256 (`.lean`) | `audit-check --lean-audit` |
| :--- | :--- | :---: | :--- | :---: | :--- | :---: |
| `studies/quasimetric_holonomy_lean/` | Rescued from `/tmp/lean_check/QuasimetricHolonomy.lean` (`7615a810f339073b`) & `funext` eliminated via constructive `listSum_congr` | `25` public (`19` domain + `6` `listSum`) | `1 []`, `1 [propext]`, `23 [propext, Quot.sound]`; **`0` `Classical.choice`**, `0` `sorry`/`axiom`/`native_decide`/`funext` | **`RC=0`** | `888410dcf874dbdfcc1d5902bfd179fd283616a4052542ef67a397a34c803285` | **`PASS`** (`0` findings) |
| `studies/universal_jerk_conservation_lean/` | Extracted from `scratch/UNIVERSAL_JERK_PROBE.md:L206-286` & `grind` (`Classical.choice` leak) completely replaced with constructive `Int` algebra | `8` public | `1 []`, `7 [propext, Quot.sound]`; **`0` `Classical.choice`**, `0` `sorry`/`axiom`/`native_decide`/`grind` | **`RC=0`** | `1eb0640394b4433d7b4ca91e4b8be6dc075284f8ab860e0bf4ef06cf00b41975` | **`PASS`** (`0` findings) |
| `studies/aletheia_sop12_formal/` *(verified & promoted to `wc-spec`)* | Existing permanent study (`verify_sop12_formal.py --live-lean`) | `11` public | **`11/11` literal `[]`** (`0` axioms) | **`RC=0`** | `a53e7d341087c4e2af2ebdf518eb40a797ec643ed638d80ad84443627d674885` | **`PASS`** (`0` findings) |
| `studies/aletheia_law2b_formal/` *(verified & promoted to `wc-spec`)* | Existing permanent study (`verify_law2b_formal.py --live-lean`) | `11` public | **`11/11` literal `[]`** (`0` axioms) | **`RC=0`** | `1f23e61b1ad05390d05744d4d1b2684ead0a973ecded4e70b8164467e8786d63` | **`PASS`** (`0` findings) |

*(Honest Law-4 axiom note: `Sop12ZeroDrop` [`11/11`] and `Law2bTransformRescue` [`11/11`] are strictly literal `[]`. In Lean `4.36.0`, `Init.Data.Int` lemmas/omega pull in `[propext, Quot.sound]` even without `funext`/`grind`; both rescued integer-ring files have **`0` `Classical.choice`**, **`0` `sorryAx`**, **`0` `Lean.ofReduceBool`**, and **`0` external packages**, matching `wc-opti/lean/OptiEquiv.lean`'s choice-free Pure-`Init` contract.)*

---

## 3. Promoted Directory Inventory & `SHA256SUMS` Verification

### 3.1 `Foundation-0/wc-opti` (`3f64fa7840f952bc76e24c0481797badb3af58b8`)
- `experiments/dec04_detreduce_gate0/` (`10` files, `SHA256SUMS` `9/9 OK`): `DetReduce-Core` Fix A (`2`-pass `pow2` seq-`amax` + `Q_safe` `int64` `O(log|G|)` Gate-0 oracle `PASS GO sm_120a`), `test_dec04_detreduce_gate0.py`, `probe_detreduce_gate0.py` (L999 host-path scrubbed), `detreduce_gate0_results.json`, `probe_fp4_cayley_bent4.py`, `probe_l20_wm_dnu.py`, `HUNT_LIVE_PROBES.md`, `NEO_LAB_ACQUISITION_MASTERPLAN.md`, `PORTAL_SELENITE_QWEN4_EXCAVATION.md`, `README.md`.
- `experiments/dec04_grand_convergence_s5/` (`26` files, `SHA256SUMS` `25/25 OK`): Grand Convergence `S5` Fusion (`0.420x -> 0.388x` blind GMean), Boundary `PostTrain-KN` (`-41.2%` blind / `-35.2%` primary `dPTQ4`), 4-Kingdom Bio-Evo (`bio_locomotion_opt`, `wild_evo_tournament`, `dad_civil_evo`, `jerk_aniso_opt`, `universal_jerk`, `flora_myco`), `verify_grand_convergence_s5.py`, `GRAND_CONVERGENCE_FUSION.md`, `GRAND_CONVERGENCE_DEC04_COMPENDIUM.md`, `README.md`.
- `experiments/dec04_harmonic_gauge_e8/` (`11` files, `SHA256SUMS` `10/10 OK`): `probe_harmonic_gauge_fix.py` (L1704/1707 scrubbed), `harmonic_gauge_probe_results.json` (RFC-8259 strict `NaN -> null` normalized), `HARMONIC_GAUGE_PROBE.md`, `BEAUTY_MOL_NET_PROBE.md`, `probe_mol_geom_oracle.py` + JSON, `probe_aesthetic_net_shape.py` + JSON, `verify_harmonic_gauge_e8.py`, `README.md`.
- `experiments/dec04_halo_rlvr_apollo_tsd/` (`5` files, `SHA256SUMS` `4/4 OK`): `verify_apollo_rl_dynamics.py` (`117-157x` TSD bias cut, `100%` ESS, `10/10 -> 0/10` GARL collapse kill, `-99.3%` steady hack cut), `PORTAL_APOLLO_RL_DYNAMICS_EXCAVATION.md`, `PORTAL_COMMIT_TINKLING_EXCAVATION.md`, `README.md`.
- `lean/UniversalJerkConservation.lean` + `lean/VerifyUniversalJerkAxioms.lean` + `lean/lakefile.toml` (`lake build` `13` jobs PASS, `leanchecker --fresh OptiEquiv` & `UniversalJerkConservation` both `RC=0`).
- `experiments/INDEX.md` updated with `[PRE-AUDIT / TEAM-OPEN]` Dec-04 Wave A row.

### 3.2 `Foundation-0/wc-spec` (`502ee6d485a217c4780b7b500727233e732af4dd`)
- `experiments/dec04_halo_rlvr_cure/` (`11` files, `SHA256SUMS` `10/10 OK`): `HALO_DEC13_RLVR_CURE_SPEC.md` (`DetReduce-Core` Fix A + `DetReduce-TSD` + `J_q-CISPO` + `AdamW-JerkBrake` + `Plant 2-Count+Ca2+` + `gVisor Oracle-Lock` + `M4-Lite` Zone-B PDF Airlock), `verify_apollo_rl_dynamics.py`, `probe_universal_jerk.py` (L64 scrubbed), `probe_flora_myco.py`, sanitized portal reports, `README.md`.
- `experiments/dec04_inverse_psychophysics/` (`11` files, `SHA256SUMS` `10/10 OK`): `lean/QuasimetricHolonomy.lean` (`25` public / `19` domain thms, `leanchecker --fresh RC=0`), `lean/VerifyAxioms.lean`, `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/lean-toolchain`, `probe_psychophysics_residual.py` (L53 scrubbed), `psychophysics_residual_results.json`, `INVERSE_PSYCHOPHYSICS_EXPEDITION.md`, `verify_inverse_psychophysics.py`, `README.md`.
- `experiments/dec04_formal_governance_lean/` (`17` files, `SHA256SUMS` `16/16 OK`): `universal_jerk_conservation/` (`8` thms), `sop12_zero_drop/` (`11/11` literal `[]` + `verify_sop12_formal.py`), `law2b_transform_rescue/` (`11/11` literal `[]` + `verify_law2b_formal.py`), `README.md`.
- `experiments/INDEX.md` updated with `[PRE-AUDIT / TEAM-OPEN]` Dec-04 Wave A row.

---

## 4. Verification Receipts (`3x -I`, Lean `4.36.0`, `audit-check`, & Catches Resolved)

### 4.1 `3x -I` Bit-Exact Parity (`-I -B`, `-I -O -B`, `-I -B -W error`)
| Script | Verdict | Bit-Exact Digest |
| :--- | :---: | :--- |
| `wc-opti/experiments/dec04_detreduce_gate0/test_dec04_detreduce_gate0.py` | **`3x-I PASS`** | `b96ae0690a4bdc15` |
| `wc-opti/experiments/dec04_grand_convergence_s5/verify_grand_convergence_s5.py` | **`3x-I PASS`** | `0e2bcd223a7e347b` |
| `wc-opti/experiments/dec04_harmonic_gauge_e8/verify_harmonic_gauge_e8.py` | **`3x-I PASS`** | `fe1a9191e8eaf3bd` |
| `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd/verify_apollo_rl_dynamics.py` | **`3x-I PASS`** | `a3bcd24dcee42ac6` (canonical payload) |
| `wc-spec/experiments/dec04_halo_rlvr_cure/verify_apollo_rl_dynamics.py` | **`3x-I PASS`** | `a3bcd24dcee42ac6` (canonical payload) |
| `wc-spec/experiments/dec04_inverse_psychophysics/verify_inverse_psychophysics.py` | **`3x-I PASS`** | `a1946106da2559b2` |
| `wc-spec/experiments/dec04_formal_governance_lean/sop12_zero_drop/verify_sop12_formal.py --self-test` | **`3x-I PASS`** | `0cd3f1b10e517145` (`9/9` R5 + `--live-lean` `11/11 []`) |
| `wc-spec/experiments/dec04_formal_governance_lean/law2b_transform_rescue/verify_law2b_formal.py --self-test` | **`3x-I PASS`** | `bef98a3d6fbd2895` (`10/10` R5 + `--live-lean` `11/11 []`) |

### 4.2 `audit-check --safety-scan --include-host-hygiene` (All Targets `PASS`, `0` Leaks / `0` Host Paths / `0` Bare Asserts / `0` Strict JSON Errors / `0` `__pycache__`)
- `studies/quasimetric_holonomy_lean` (`--lean-audit`): **`PASS`** (`lean_files_checked=2`, `findings=0`)
- `studies/universal_jerk_conservation_lean` (`--lean-audit`): **`PASS`** (`lean_files_checked=2`, `findings=0`)
- `wc-opti/experiments/dec04_detreduce_gate0`: **`PASS`** (`10` files, `0` findings)
- `wc-opti/experiments/dec04_grand_convergence_s5`: **`PASS`** (`26` files, `0` findings)
- `wc-opti/experiments/dec04_harmonic_gauge_e8`: **`PASS`** (`11` files, `0` findings after normalizing divergent-ablation `NaN -> null`)
- `wc-opti/experiments/dec04_halo_rlvr_apollo_tsd`: **`PASS`** (`5` files, `0` findings)
- `wc-opti/lean` (`--lean-audit`): **`PASS`** (`lean_files_checked=4`, `0` findings)
- `wc-opti/experiments/INDEX.md`: **`PASS`**
- `wc-spec/experiments/dec04_halo_rlvr_cure`: **`PASS`** (`11` files, `0` findings)
- `wc-spec/experiments/dec04_inverse_psychophysics` (`--lean-audit`): **`PASS`** (`lean_files_checked=2`, `0` findings)
- `wc-spec/experiments/dec04_formal_governance_lean` (`--lean-audit`): **`PASS`** (`lean_files_checked=4`, `0` findings)
- `wc-spec/experiments/INDEX.md`: **`PASS`**

### 4.3 Pre-Push Catches Caught & Fixed
1. **5 Hardcoded Host Paths Scrubbed:** `probe_detreduce_gate0.py:L999`, `probe_grand_convergence_fusion.py:L2173/2424/2460`, `probe_universal_jerk.py:L64`, `probe_harmonic_gauge_fix.py:L1704/1707`, `probe_psychophysics_residual.py:L53` -> `Path(__file__).resolve().parent / ...`.
2. **Non-RFC-8259 Bare `NaN` Fixed (`audit-check` Catch):** Divergent high-LR ablation cells in `harmonic_gauge_probe_results.json` emitted bare `NaN`; normalized to strict JSON `null` (`161e7cec4c551511...`), documented with canonical upstream SHA `5942699a3fb647e1...` in `README.md`.
3. **Zero-`Classical.choice` Lean Upgrades:** Eliminated `grind` in `UniversalJerkConservation.lean` (0 `Classical.choice`) and `funext` in `QuasimetricHolonomy.lean` (`listSum_congr`).
4. **Repo Readiness Hygiene:** Sanitized internal policy tags (`SOP-*`, `CS-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`) in staged docs/docstrings for `scripts/check_submission_readiness.py` compliance (`0` errors on both repos) and purged all `.lake/` caches prior to commit.

---

## 5. `SOP-15` Breakthrough Tracker Signposts (Posted Live on Private Team Repos)

| Repository | Issue `#` | Comment URL |
| :--- | :---: | :--- |
| `Foundation-0/wc-opti` | `#1` | https://github.com/Foundation-0/wc-opti/issues/1#issuecomment-7422736526 |
| `Foundation-0/wc-opti` | `#2` | https://github.com/Foundation-0/wc-opti/issues/2#issuecomment-7422737132 |
| `Foundation-0/wc-opti` | `#3` | https://github.com/Foundation-0/wc-opti/issues/3#issuecomment-7422737645 |
| `Foundation-0/wc-spec` | `#1` | https://github.com/Foundation-0/wc-spec/issues/1#issuecomment-7422738173 |
| `Foundation-0/wc-spec` | `#2` | https://github.com/Foundation-0/wc-spec/issues/2#issuecomment-7422738662 |
| `Foundation-0/wc-spec` | `#3` | https://github.com/Foundation-0/wc-spec/issues/3#issuecomment-7422739194 |
