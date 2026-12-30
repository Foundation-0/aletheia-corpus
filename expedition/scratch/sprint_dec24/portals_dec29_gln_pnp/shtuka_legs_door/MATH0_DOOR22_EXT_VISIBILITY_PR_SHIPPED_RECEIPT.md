# Door 22 ShtukaExtVisibility - Math0 PR Shipped Receipt

## PR Details

- **PR URL:** https://github.com/Foundation-0/math0/pull/453
- **Repository:** Foundation-0/math0
- **Branch:** `feat/shtuka-ext-visibility-pure-init`
- **Base:** `main`
- **Commit SHA:** `4204cbc33035dc6e635a7b943ab303f87f4ac4c2`
- **Title:** Add ShtukaExtVisibility: 131 pure-Init theorems on trace blindness and building apices

## Source

- **Source directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door22_ext_visibility_lean/`
- **Target directory:** `studies/shtuka-ext-visibility/`
- **Files copied:** 12 (11 source/config + `.gitignore`)
  - `lean-toolchain`
  - `lakefile.toml`
  - `lake-manifest.json`
  - `ShtukaExtVisibility.lean`
  - `AxiomAudit.lean`
  - `ShtukaExtVisibility/ParabolicOneBit.lean` (31 theorems)
  - `ShtukaExtVisibility/BruhatTitsApex.lean` (51 theorems)
  - `ShtukaExtVisibility/BiextensionSector.lean` (10 theorems)
  - `ShtukaExtVisibility/KempfNessInversion.lean` (16 theorems)
  - `ShtukaExtVisibility/DerivedShtukaModels.lean` (23 theorems)
  - `verify.py`
  - `README.md` (written fresh, apros-compliant)
  - `.gitignore` (excludes `.lake/`)

## Verification Gates

### 1. Clean Lean Build

- `lake build` RC=0, zero warnings (`warningAsError = true`)
- `lake build AxiomAudit` RC=0

### 2. Fresh Kernel Replay (leanchecker --fresh)

| Target | RC |
| :--- | :--- |
| `ShtukaExtVisibility.ParabolicOneBit` | 0 |
| `ShtukaExtVisibility.BruhatTitsApex` | 0 |
| `ShtukaExtVisibility.BiextensionSector` | 0 |
| `ShtukaExtVisibility.KempfNessInversion` | 0 |
| `ShtukaExtVisibility.DerivedShtukaModels` | 0 |
| `ShtukaExtVisibility` | 0 |
| `AxiomAudit` | 0 |

**Result: 7/7 RC=0**

### 3. Hygiene Checks

- `sorry` / `admit`: 0 found
- Custom axioms: 0 found (only `propext`, `Classical.choice`, `Quot.sound`)
- `/home/` host paths in committed files: 0 found
- Internal IDs (`Door 22`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`): 0 found

### 4. apros External Writing Gate

Command: `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict`

| File | Result |
| :--- | :--- |
| `README.md` | PASS (0 failures, 0 warnings) |
| PR body | PASS (0 failures, 0 warnings) |

**Result: 0/0 PASS**

## Worktree Cleanup

- **Worktree path:** `/tmp/math0-door22-ship`
- **Created from:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0` (remote: `https://github.com/Foundation-0/math0.git`)
- **Removal command:** `git worktree remove --force /tmp/math0-door22-ship`
- **Status:** Removed cleanly. `git worktree list` confirms absence.
- **Temp PR body file:** `/tmp/math0-door22-pr-body.md` removed.

## Theorem Count

131 theorems across 5 modules, all proved from `Init` (Lean core library) with zero external dependencies. Lean 4.37.1.
