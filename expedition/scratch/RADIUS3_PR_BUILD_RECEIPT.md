# Pre-Audit Build & Verification Receipt — `79jke/radius-three-parity` Upstream PR

## Fork & Branch Provenance
- **Upstream target:** `https://github.com/79jke/radius-three-parity` (`MIT`, `main @ 5cca0557a2e932dde80534dd6ba2b028c193719d`, `v1.1.0`, `0` open PRs, `0` issues)
- **Fork repository:** `https://github.com/ahrazzle/radius-three-parity`
- **Feature branch:** `fix/kernel-alternating-and-fourth-rule`
- **Branch URL:** `https://github.com/ahrazzle/radius-three-parity/tree/fix/kernel-alternating-and-fourth-rule`
- **Commit SHA:** `8c2661929b5494a979aa2356872c4c956c1ad80b`
- **PR Status:** **NOT OPENED YET** (strict pre-submit blinded audit gate held; zero `gh pr create` calls executed)
- **Pinned toolchain preserved:** `leanprover/lean4:v4.19.0` (untouched; `README.md` and `paper/*` untouched)

## Diff Summary (`main..8c266192`)
```
 RadiusThreeParity/Alternating.lean       | 166 +++++++-
 RadiusThreeParity/FourRuleSwitching.lean | 703 +++++++++++++++++++++++++++++++
 RadiusThreeParity/Theorem.lean           |  38 +-
 lakefile.toml                            |   1 +
 4 files changed, 905 insertions(+), 3 deletions(-)
```

## Key Technical Results
1. **`RadiusThreeParity/Alternating.lean` — `2/2` `native_decide` Eliminated:**
   - Replaced `table_current` (`Fin 128`) and `preimages` (`Fin 4096`) with kernel-checked `checkBits` + prefix-pruning `checkAltExt` (`rfl`, `~2.24 s` on `leanprover/lean4:v4.19.0`, zero `maxHeartbeats` bump, zero signature changes).
   - `native_decide` count in `Alternating.lean`: `2 -> 0`.
2. **`RadiusThreeParity/FourRuleSwitching.lean` — Full Proof of 4th Rule `R3 = J ^ {21}` & 4-Rule Arbitrary Switching (`0` `native_decide`, `0` `sorry`):**
   - `R3` (`ParityRule4.erase21`): `0xd3ffd39023a0c390d300e090d0afc390`, toggling bond `21` (`010101`).
   - Formally proves `erase21_nonExpanding_witness` (`0b1011101010111 -> 0b1010101` with non-alternating flanking shifts `53` and `43`), explaining why `R3` breaks one-step alternating-interval expansion (`e_3 = 0`).
   - Introduces the `1111`-free stride-2 comb invariant (`CombAnchor`) with a uniform 9-bit kernel-checked leftward propagation lemma (`comb_step_bits`, 512 cases, shifts `-2` for `original`/`eraseBoth` and `-1` for `erase42`/`erase21`), proving:
     - `ParityRule4.inequivalent`: all 4 rules pairwise Klein-4 inequivalent (`{21, 42, 43, 58}` witnesses).
     - `ParityRule4.alternatingWords_vanish` & `agrees_after`: under ANY 4-rule schedule on odd `L = n + 1`, alternating 6-bit words vanish once `L <= max 5 (2 * t + 3)` (strictly sharper than `L - 5` for every odd `L >= 9`).
     - `ParityRule4.scheduledParity_of_solvesParity` & `erase21_solvesParity_of_solvesParity` (re-exported in `Theorem.lean` as `scheduledFourRuleSolvesParity` and `fourthRuleSolvesParity`).
   - Builds in `~4.84 s` on `leanprover/lean4:v4.19.0`, zero `maxHeartbeats` bump.

## Lean 4 Verification Gate
### Exact Toolchain (`leanprover/lean4:v4.19.0`)
- `lake build` (`102/102` targets): **`PASS`** (`RC=0`, `0` warnings, `0` errors, `0` `sorry`; incremental rebuild `2m03.66s` due to upstream `libRadiusThreeParityNative.so` init in `Theorem.lean`; `Alternating.lean` `2.24 s`, `FourRuleSwitching.lean` `4.84 s`, direct `Theorem.lean` check `2.49 s`).
- `lake env lean -DwarningAsError=true RadiusThreeParity/Alternating.lean`: **`PASS`** (`RC=0`, `0` warnings).
- `lake env lean -DwarningAsError=true RadiusThreeParity/FourRuleSwitching.lean`: **`PASS`** (`RC=0`, `0` warnings).
- `lake env lean -DwarningAsError=true RadiusThreeParity/Theorem.lean`: **`PASS`** (`RC=0`, `0` warnings).
- `#print axioms` exact output:
  - `RadiusThreeParity.ParityRule.inequivalent`: `[propext]`
  - `RadiusThreeParity.ParityRule.parity_update`: `[propext, Quot.sound]`
  - `RadiusThreeParity.ParityRule.alternatingWords_vanish`: `[propext, Quot.sound]`
  - `RadiusThreeParity.ParityRule.agrees_after`: `[propext, Quot.sound]`
  - `RadiusThreeParity.ParityRule.scheduledParity_of_solvesParity`: `[propext, Quot.sound]`
  - `RadiusThreeParity.ParityRule4.inequivalent`: `[propext]`
  - `RadiusThreeParity.ParityRule4.erase21_nonExpanding_witness`: `[propext]`
  - `RadiusThreeParity.ParityRule4.parity_update`: `[propext, Quot.sound]`
  - `RadiusThreeParity.ParityRule4.alternatingWords_vanish`: `[propext, Quot.sound]`
  - `RadiusThreeParity.ParityRule4.agrees_after`: `[propext, Quot.sound]`
  - `RadiusThreeParity.ParityRule4.scheduledParity_of_solvesParity`: `[propext, Quot.sound]`
  - `RadiusThreeParity.ParityRule4.erase21_solvesParity_of_solvesParity`: `[propext, Quot.sound]`
  - `RadiusThreeParity.radiusThreeSolvesParity`, `scheduledRadiusThreeSolvesParity`, `scheduledFourRuleSolvesParity`, `fourthRuleSolvesParity`: `[propext, Classical.choice, Lean.ofReduceBool, Quot.sound]` (non-kernel axioms inherited strictly from upstream `radiusThreeSolvesParity`).

### Independent `leanchecker --fresh` Gate (`leanprover/lean4:v4.36.0`)
- Note: `leanprover/lean4:v4.19.0` does not ship a `leanchecker` binary; therefore, an isolated copy of the zero-`native_decide` sub-DAG (`Automaton`, `Recurrence`, `Rank`, `GraphTrace`, `Words`, `MovingFrame`, `Alternating`, `FourRuleSwitching`, with 2 one-line v4.36.0 tactic-compat adjustments only in untouched upstream lines `GraphTrace.lean:112` and `Alternating.lean:311` while keeping all our new/modified lines verbatim) was compiled and independently re-checked from scratch under `leanprover/lean4:v4.36.0`:
  - `leanchecker --fresh RadiusThreeParity.Alternating`: **`RC=0`** (`1m22.75s`)
  - `leanchecker --fresh RadiusThreeParity.FourRuleSwitching`: **`RC=0`** (`1m21.42s`)

## Independent Exact Oracles
1. **Zero-Shared-Code Exact Python Oracle (`oracle_radius3.py`):**
   - File SHA-256: `07a2f4b52f80003655c7538f17736f029152bdc7bbde2d647a9606eb1bfff977`
   - `3x -I` bit-exact stdout SHA-256 (`-I -B`, `-I -O -B`, `-I -B -W error`): `a8e5f634ff5bb8b30a21b5ae6e7d42094cba90b5808109ff9ebb8b4a2714465a`
   - Canonical `payload_sha256`: `e6b463d9674e1485a2fe8115b18165b08c374dda11e187c07a5d1df74b592911`
   - Verifies: all 4 rule hex constants from `BOND_J`, pairwise Klein-4 distances (`4` for all 6 pairs; `{21, 42, 43, 58}` witness coverage), Durham distances (`R0:26, R1:26, R2:26, R3:30`), all finite tables (`table_current`, `preimages`, `anchor_of_alt`, `anchor_back`, `comb_step`), exhaustive odd rings `L=1..17` (`R0` `Tmax(17)=25`, `R3` `Tmax(17)=25`, `0` failures), exhaustive 4-rule vanishing on odd `L=1..13` (`0,0,0,1,2,2,3 <= 0,0,0,2,3,4,5`), seeded sampling on `L in {21,31,51,101}` (`0` failures), and `3/3` negative controls (even `L=6` non-convergence, perturbed parity violation, wrong comb shift `s=0` yielding 4 counterexamples).
2. **Exhaustive C Verification (`L = 7..25`):**
   - Independent C bit-ring runner confirmed `100%` convergence of `R3` across all `2^L` states for every odd `L in {7,9,11,13,15,17,19,21,23,25}` (`33,554,432` states at `L=25`, `0` counterexamples).

## Hygiene & Static Audit Gates (`aletheia audit-check`)
- `RadiusThreeParity/Alternating.lean --lean-audit --allow-project-import RadiusThreeParity --safety-scan`: **`PASS`** (`0` findings, `0` notices, `0` leaks)
- `RadiusThreeParity/FourRuleSwitching.lean --lean-audit --allow-project-import RadiusThreeParity --safety-scan`: **`PASS`** (`0` findings, `0` notices, `0` leaks)
- `RadiusThreeParity/Theorem.lean --safety-scan`: **`PASS`** (`0` findings, `0` leaks)
- `lakefile.toml --safety-scan`: **`PASS`** (`0` findings, `0` leaks)
- `oracle_radius3.py --safety-scan --strict-unseeded --scripts`: **`PASS`** (`r4_scripts_passed: 1`, `0` findings, `0` bare asserts, `0` leaks)
- `PR_DRAFT_RADIUS3_PARITY.md --safety-scan`: verified clean after creation (see snapshot manifest).
- Zero upstream files copied into `$HOME/Projects/expedition/`.

## Blinded Audit Snapshot
- Staged at: `$HOME/.cache/aletheia-snaps/radius3_pr_r1_audit/`
- Contents: `patch.diff`, `RadiusThreeParity/Alternating.lean`, `RadiusThreeParity/FourRuleSwitching.lean`, `RadiusThreeParity/Theorem.lean`, `lakefile.toml`, `lean-toolchain`, `PR_DRAFT_RADIUS3_PARITY.md`, `oracle_radius3.py`, `MANIFEST.sha256` (read-only permissions `chmod -R a-w`).
