# Build receipt for the comparator patch

Repo `tristanbuckmaster/navier-stokes`, commit `04d6f97e4a3092e2ab0f210a319eb97b551068ee`. Toolchain file `lean/lean-toolchain` is `leanprover/lean4:v4.33.1`. Lake reports `Lake version 5.0.0-src+819816b (Lean version 4.33.1)`, exit 0, empty stderr.

The patch is `issue26_comparator.patch`. It edits five tracked files and adds `lean/comparator-cell-layer-challenge.json`. The edited files are `lean/comparator-certificate.json`, `lean/comparator-fractional-certificate.json`, `lean/CertificateChallenge.lean`, `lean/ExtendedCertificateChallenge.lean`, and `lean/FractionalCertificateChallenge.lean`.

`lean/comparator-cell-layer.json` stays at HEAD. Diff stat: 6 files changed, 36 insertions, 2 deletions.

## `git apply --check`

On a clean checkout of that commit, `git apply --check issue26_comparator.patch` exited 0. Stdout was empty. Stderr was empty. The same check on the cached tree exited 0 with empty stdout and empty stderr. Both trees stayed `main...origin/main`.

Headers come from `git diff --cached` with source prefix `a/` and destination prefix `b/`. Each `diff --git` line uses those prefixes. The added file is mode `100644`. Its source side is `/dev/null` and its destination side is `b/lean/comparator-cell-layer-challenge.json`.

The new file sets `challenge_module` to `CellLayerChallenge` and `solution_module` to `Solution`. It lists the three `Breakdown.CellLayerSystem` theorems that `comparator-cell-layer.json` already lists. Permitted axioms stay `propext`, `Quot.sound`, and `Classical.choice`. `enable_nanoda` stays false. `comparator-cell-layer.json` keeps `challenge_module` `CellLayerTheorems`.

The seven comparator files list 30 theorem names. 27 of those names are unique. The three cell-layer names appear in both cell-layer files, and the other 24 names appear once. That unique set is the set named in `lean/scripts/PrintAxioms.lean`. Every comparator file still has `"solution_module": "Solution"`.

The `lake build` below elaborated the three added `sorry` stubs and their import parents. Those `.lean` hunks are the same bytes as in this patch. The cell-layer JSON split is later than that build. Lake does not read the comparator JSON files, so the split does not change that exit code.

## `lake build`

Command, from `lean/`, under the host lean pool:

`lake build CertificateChallenge CoerciveChallenge ExtendedCertificateChallenge ExtendedCoerciveChallenge FractionalCertificateChallenge`

Exit code 0. Stderr was empty. Stdout:

```
⚠ [8706/8717] Replayed Challenge
warning: Challenge.lean:101:8: declaration uses `sorry`
warning: Challenge.lean:104:8: declaration uses `sorry`
warning: Challenge.lean:107:8: declaration uses `sorry`
⚠ [8707/8717] Replayed FractionalChallenge
warning: FractionalChallenge.lean:74:8: declaration uses `sorry`
warning: FractionalChallenge.lean:78:8: declaration uses `sorry`
⚠ [8708/8717] Built CertificateChallenge (6.5s)
warning: CertificateChallenge.lean:219:8: declaration uses `sorry`
warning: CertificateChallenge.lean:222:8: declaration uses `sorry`
⚠ [8710/8717] Built FractionalCertificateChallenge (7.9s)
warning: FractionalCertificateChallenge.lean:335:8: declaration uses `sorry`
warning: FractionalCertificateChallenge.lean:341:8: declaration uses `sorry`
⚠ [8712/8717] Built CoerciveChallenge (14s)
warning: CoerciveChallenge.lean:507:8: declaration uses `sorry`
warning: CoerciveChallenge.lean:574:8: declaration uses `sorry`
warning: CoerciveChallenge.lean:592:8: declaration uses `sorry`
warning: CoerciveChallenge.lean:936:8: declaration uses `sorry`
⚠ [8714/8717] Built ExtendedCertificateChallenge (5.8s)
warning: ExtendedCertificateChallenge.lean:257:8: declaration uses `sorry`
warning: ExtendedCertificateChallenge.lean:261:8: declaration uses `sorry`
warning: ExtendedCertificateChallenge.lean:265:8: declaration uses `sorry`
warning: ExtendedCertificateChallenge.lean:269:8: declaration uses `sorry`
⚠ [8716/8717] Built ExtendedCoerciveChallenge (9.3s)
warning: ExtendedCoerciveChallenge.lean:210:8: declaration uses `sorry`
warning: ExtendedCoerciveChallenge.lean:229:8: declaration uses `sorry`
warning: ExtendedCoerciveChallenge.lean:347:5: Variable name `hm` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hm

Note: This linter can be disabled with `set_option linter.unusedVariables false`
warning: ExtendedCoerciveChallenge.lean:348:5: Variable name `hW` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hW

Note: This linter can be disabled with `set_option linter.unusedVariables false`
warning: ExtendedCoerciveChallenge.lean:349:5: Variable name `hwb` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hwb

Note: This linter can be disabled with `set_option linter.unusedVariables false`
warning: ExtendedCoerciveChallenge.lean:350:5: Variable name `hactm` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hactm

Note: This linter can be disabled with `set_option linter.unusedVariables false`
warning: ExtendedCoerciveChallenge.lean:351:5: Variable name `hactp` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hactp

Note: This linter can be disabled with `set_option linter.unusedVariables false`
warning: ExtendedCoerciveChallenge.lean:352:5: Variable name `hact2` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hact2

Note: This linter can be disabled with `set_option linter.unusedVariables false`
warning: ExtendedCoerciveChallenge.lean:367:8: declaration uses `sorry`
warning: ExtendedCoerciveChallenge.lean:445:194: Variable name `D` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _D

Note: This linter can be disabled with `set_option linter.unusedVariables false`
warning: ExtendedCoerciveChallenge.lean:526:45: Variable name `j` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _j

Note: This linter can be disabled with `set_option linter.unusedVariables false`
Build completed successfully (8717 jobs).
```

The new `sorry` warnings are `CertificateChallenge.lean:222`, `ExtendedCertificateChallenge.lean:269`, and `FractionalCertificateChallenge.lean:341`. Those are the three added statement stubs. The other `sorry` warnings are declarations that were already `sorry`.

`CoerciveChallenge.lean` and `ExtendedCoerciveChallenge.lean` were rebuilt because they import the edited files. The patch does not edit them. The unused-name warnings are in that unchanged `ExtendedCoerciveChallenge.lean` text.

`CellLayerChallenge` was not a target of this build. The patch leaves `CellLayerChallenge.lean` unchanged and adds a JSON file that names that module. `Solution.olean` is not in the cache, and this run did not build `Solution`.

## `#print axioms`

A first `lean` file imported `ExtendedCoerciveChallenge` and `FractionalCertificateChallenge` together. Exit code 1. Stderr was empty. Stdout was:

```
/tmp/issue26_build/PrintWired.lean:1:0: error: import FractionalChallenge failed, environment already contains 'Breakdown.Space' from Challenge
```

Those two roots each define `Breakdown.Space`. The comparator loads one challenge module per JSON file, so the axioms were printed in two runs.

`lake env lean` on a file that imports only `ExtendedCoerciveChallenge`: exit 0, empty stderr. Stdout:

```
'Breakdown.isExtendedCertificate_withUnitWeight' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Breakdown.isExtendedCertificate_atProfile' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Breakdown.CoerciveWeak.IsWeakSecondDerivState.secondDeriv_symm' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'Breakdown.CoerciveWeak.vortGradMap_secondDerivField' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
'Breakdown.CoerciveWeak.pieceMultiplierDensityWeak' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Breakdown.certificate_breakdown_on_space' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
'Breakdown.extended_certificate_breakdown_on_space' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

`lake env lean` on a file that imports only `FractionalCertificateChallenge`: exit 0, empty stderr. Stdout:

```
'Breakdown.fractional_certificate_breakdown' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

`sorryAx` is expected on this side. The statement files prove these declarations with `sorry`. The JSON `permitted_axioms` list is the check for `Solution`, which is not this environment.

`Solution.olean` was absent, so axioms of the proofs in `Solution.lean` were not printed. Building `Solution` needs the `Breakdown` library modules that are not in the olean cache. No comparator executable is in the repo, so the JSON files were not run as a comparator.

## Limit

Elaborated and printed here: the challenge modules the patch edits, plus the import parents `CoerciveChallenge` and `ExtendedCoerciveChallenge`. Not elaborated here: `Solution`, and not re-checked here: a comparator process comparing those proofs with the new statement stubs.
