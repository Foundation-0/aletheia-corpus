# MATH0 645-Theorem PR Shipped Receipt

## PR

- **URL:** https://github.com/Foundation-0/math0/pull/452
- **Number:** #452
- **Title:** ShtukaG2: 645 theorems in pure Init Lean across five modules
- **State:** OPEN
- **Base:** `main`
- **Head:** `feat/shtuka-g2-tariff-abc-pure-init`
- **Commit SHA:** `f4a9f02220b59db868bdf82332ba1e76694cd784`

## Module Paths

All under `studies/shtuka-g2-tariff-abc/`:

| File | Theorems | Source |
| --- | --- | --- |
| `ShtukaG2/Tariff.lean` | 49 | `door8_tariff_and_saturation/SharpTariffAndSaturation.lean` |
| `ShtukaG2/LogDet.lean` | 154 | `door9_logdet_g2_unification/LogDetG2ConeUnification.lean` |
| `ShtukaG2/Classification.lean` | 125 | `door10b_classification_ext_lean/ShtukaClassificationAndExtBlindness.lean` |
| `ShtukaG2/AbcHall.lean` | 82 | `door13_sharp_abc_hall_cone/SharpEffectiveABCHallAndCone.lean` |
| `ShtukaG2/Tomography.lean` | 235 | `door14_split_g2_shtuka_tomography/SplitG2TorusShtukaTomography.lean` |
| **Total** | **645** | |

Supporting files: `ShtukaG2.lean` (root importer), `AxiomAudit.lean`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` (v4.37.1), `README.md`, `SHA256SUMS`.

## Namespace Renaming

| Old | New |
| --- | --- |
| `Door8` | `ShtukaG2.Tariff` |
| `Door9` | `ShtukaG2.LogDet` |
| `Door10B` | `ShtukaG2.Classification` |
| `Door13` | `ShtukaG2.AbcHall` |
| `Door14` | `ShtukaG2.Tomography` |

All `#print axioms` lines removed (replaced by `AxiomAudit.lean`). All `Door N` comment references rewritten in plain mathematical language. No theorem statements or proof terms altered.

## Compilation

- **Toolchain:** `leanprover/lean4:v4.37.1`
- **`lake build`:** RC=0, zero warnings (`warningAsError = true` in `lakefile.toml`)
- **Build time:** ~93 seconds for all 5 modules

## leanchecker --fresh Exit Codes

| Module | RC |
| --- | --- |
| `ShtukaG2.Tariff` | 0 |
| `ShtukaG2.LogDet` | 0 |
| `ShtukaG2.Classification` | 0 |
| `ShtukaG2.AbcHall` | 0 |
| `ShtukaG2.Tomography` | 0 |
| `ShtukaG2` (root) | 0 |

## Axiom Audit

- **Strict (2-axiom):** RC=1 (expected; `Classical.choice` used by 1910 theorems via standard arithmetic tactics)
- **Allow-choice (3-axiom):** `SHTUKA_AUDIT_ALLOW_CHOICE=1` RC=0, `AXIOM_AUDIT_OK`
- **Observed axioms:** `propext`, `Quot.sound`, `Classical.choice` only
- **Custom axioms:** 0
- **sorryAx:** 0
- **Source theorem count (audit):** 2382 (includes private lemmas and generated declarations)
- **Explicit `theorem`/`lemma` count (grep):** 645

## Safety Grep (all clean)

- `Door N` references: 0
- Host paths (`/home/`, `/Users/`, `/root/`): 0
- Internal IDs (`LPI-`, `SOP-`, `CS-`, `EXP-Q`, `KG-`, `Track S`, `AUDIT-`, `Smith #`): 0
- `sorry`/`admit`: 0
- Custom `axiom`: 0
- `native_decide`: 0
- `unsafe`: 0
- Em dashes (U+2014): 0

## apros Gate

- **README.md:** `verify_apros_gate.py --dupes --strict` -> PASS, 0 failures, 0 warnings
- **PR body:** `verify_apros_gate.py --dupes --strict` -> PASS, 0 failures, 0 warnings

## SHA256SUMS

`sha256sum -c --strict SHA256SUMS` passes on all 11 files.

## Teardown

- Worktree `$HOME/.cache/wt_math0_shtuka_g2_645` removed via `git worktree remove --force`
- Temp files (`transform_shtuka.py`, `pr_body.md`) deleted
- No leftover `.lake/` or `__pycache__` in the repository
