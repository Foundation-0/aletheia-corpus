# KERNELS103 Discourse Theory Ship Receipt

**PR:** https://github.com/Moissanite-Labs/kernels/pull/107
**Branch:** `feat/kernels103-discourse-register-theory`
**Base:** `main`
**Refs:** #103 (does NOT close)
**Date:** 2026-12-30

## Shipped files (studies/kernels103-discourse-register-theory/)

| File | SHA-256 |
|---|---|
| `README.md` | `ac1c664c78dce8ee9bdd2fd6bc6a52f51c95c5607a7f62a156094474d323847f` |
| `REPORT.md` | `ab9ce5d4e6913aa494aa602e4311603ec12e7081542cf98950563cffca1a8f14` |
| `discourse_register_sim.py` | `24f5cdc742096218e1b4a58d0036e38042583bba3c23a49760cbe488bcb5e341` |
| `verify_theory.py` | `f76ee994e1899f6764694497fa3530097035eff070f4116227b832643cf609b3` |
| `mutate_theory.py` | `1efe076f12dde07601a30fbe5f5356ea3c5c8887ecdb472c752b0a13fce05bfd` |
| `run_r4.py` | `2c527a3442fddbca01ce527b057e86e40c87e483fc1f95ce9c30c6092a1eeb16` |
| `R4.json` | `994b96fd705dae233b29caf0efa761e9539bcafaa8c2db8e184fc29c2f00962c` |
| `SHA256SUMS.txt` | (manifest over the 7 files above) |

## Refactoring applied for self-containment

The source `verify_kernels103_theory.py` read sibling frozen tapes via
`ROOT.parent.joinpath("stage1_gpu_run")` and
`ROOT.parent.joinpath("astra64_scope_gate")`. The public
`verify_theory.py` removes:

- `check_tapes`, `check_scope`, `FrozenReader`, `archived`, `frozen_run`,
  `decode_event` functions and the `TAPE_PIN` constant
- `--require-tapes` CLI flag and all `ROOT.parent` sibling path logic
- `csv`, `gzip` imports and `chain` from itertools (only used by removed code)
- Internal ID references in docstrings ("ASTRA-61", "ASTRA-64")

All remaining theorems (Myhill-Nerode boundary, 2,346-continuation
minimality, 0/144 -> 144/144 delayed retrieval, rational LP gate-polytope
certificates, object-guarded RETRACT algebra, 45/45 mutation kills) run
100% self-contained in a fresh clone. Frozen replay tapes are referenced
in PR #105 and PR #106 and are not bundled.

File renames: `verify_kernels103_theory.py` -> `verify_theory.py`,
`mutate_kernels103_theory.py` -> `mutate_theory.py`.
`discourse_register_sim.py` and `run_r4.py` keep their names (refactored
internally).

## Verification results

### Staged (pre-push)

- apros gate `README.md` + `REPORT.md` + PR body: **0 failures, 0 warnings** (`--dupes --strict`)
- Leak scan (full directory): **0 hits**
- Bare `assert` AST walk across all 4 `.py` files: **0**
- Em/en dash scan: **0**
- `sha256sum -c SHA256SUMS.txt`: **RC=0**, all 7 files OK
- `verify_theory.py` (default and `--standalone`): **PASS**
- `mutate_theory.py`: **PASS, 45/45 killed**
- `run_r4.py --standalone | cmp - R4.json`: **byte-identical**
- `run_r4.py` (no args): **RC=0**
- 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`): **0 stderr, byte-identical stdout** per script

### Fresh clone (post-push, since deleted)

- `sha256sum -c SHA256SUMS.txt`: **RC=0**, all 7 files OK
- Leak scan: **0 hits**
- Bare `assert` scan: **0** across all 4 files
- `run_r4.py --standalone | cmp - R4.json`: **byte-identical**
- `verify_theory.py`: **RC=0**
- `mutate_theory.py`: **PASS, 45/45**
- apros gate on fresh `README.md` + `REPORT.md`: **0/0**

### Live PR body (fetched via `gh`)

- apros gate `--dupes --strict`: **0 failures, 0 warnings**
- Leak scan: **0 hits**
- Last line: `Posted via an automated research workflow on behalf of ahrazzle.`

## Cleanup

Both staging directories deleted:
- `$HOME/.cache/pr_stage/kernels103_discourse_theory`
- `$HOME/.cache/pr_stage/kernels103_discourse_theory_verify`

## Notes

- PR references #103 with "Refs #103" (does not close).
- No comment posted on #103 (per brief; will link in next follow-up).
- PR #105 (delayed replay tapes) and PR #106 (short-gate verdict,
  `SHORT_GATE_INFEASIBLE`) referenced exactly once each in all documents
  (--dupes compliant).
- Commit has no vendor/CLI co-author trailer.
