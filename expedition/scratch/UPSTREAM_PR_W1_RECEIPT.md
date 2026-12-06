# Upstream PR Staging Receipt (`upstream-pr-stage-w1`)

- **Date (UTC):** `2026-12-05`
- **Scope:** Local patch staging and `apros`-voiced PR/issue drafting (`$0.00` spend, `0` `git push`, `0` `gh pr create`, `0` `gh issue create`).
- **Staged Directory:** `$HOME/Projects/expedition/scratch/upstream_prs_w1/` (`9` files: `4` minimal git patches + `4` PR drafts + `1` Gate-0 issue draft; `aletheia audit-check --safety-scan --include-host-hygiene` **PASS**).
- **Queue Ledger:** `$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` verified (`lamm-mit/ByTheirOwnMaking` and `open-agent-infra/RSInfer` present & updated alongside `kindelia/Kindelia`, `bendlang/bend`, `HigherOrderCO/HVM2`, and `richardsondx/lean-stochastic-thermodynamics`; `audit-check --safety-scan --include-host-hygiene` **PASS**).

---

## 1. Live GitHub Audit & Duplicate Check Matrix

| Repo | Status (`isPrivate` / `isArchived`) | License (`CONTRIBUTING.md`) | Base Commit (`HEAD`) | Duplicate PR / Issue Audit | Action Taken |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`kindelia/Kindelia`** | `false` / **`false` (active)** | **`null`** (none) | `ff64423d2d7303c45a91d9140446209c4b3cb2ed` | PRs `#332-#334` already open; `0` open/closed `LICENSE` issues/PRs | **Staged Gate-0 License Issue Draft** (`0` cloned bytes; C/Bend backlog remains Gate-0 gated) |
| **`HigherOrderCO/HVM2`** | `false` / **`false` (active)** | **`Apache-2.0`** (none) | `654276018084b8f44a22b562dd68ab18583bfb5b` | `0` open PRs; `#2` open issue (`ROCm/TheRock`), `#1` closed — `0` duplicates | **Staged Patch + PR Draft** (`src/run.c`, `src/run.cu`) |
| **`HigherOrderCO/bend2-mirror`** | `false` / **`true` (ARCHIVED)** | `Apache-2.0` | — | Archived read-only mirror | **Skipped (archived)** |
| **`HigherOrderCO/Bend2` & `HVM4`** | `false` / `false` | **`null`** (`Bend2` issues disabled; `HVM4` has `#60`) | — | License quarantine (`0` copied lines); `#60` already covers `HVM4` license | **Skipped (quarantined)** |
| **`bendlang/bend`** | `false` / `false` (active) | `Apache-2.0` (`CONTRIB: -`) | — | `WONTFIX.txt` `#993/#1075` (checker exponential/overflow), `#1066` (no device-copy model), `AGENTS.md` (`bend2/bend.ts` do-not-edit) | **Skipped (`WONTFIX_GATED`)** |
| **`HigherOrderCO/{Bend1,HVM1,HVM3,Kind}`** | `false` / `false` (active) | `Apache-2.0` (`Bend1`, `CONTRIB`) / `MIT` | — | `0` queued defects | **No action needed** |
| **`richardsondx/lean-stochastic-thermodynamics`** | `false` / **`false` (active)** | **`MIT`** (none) | `51e8a4fa682c097f3b9ab824bf080cc680567b82` | `0` open/closed PRs, `0` open/closed issues | **Staged Patch + PR Draft** (`lean/StochasticThermodynamics.lean`, `GAP.md`) |
| **`lamm-mit/ByTheirOwnMaking`** | `false` / **`false` (active)** | **`Apache-2.0`** (none) | `b836571a2bbf051ddf8eecdd878cc4b29fba0b8e` | `0` open/closed PRs, `0` open/closed issues | **Staged Patch + PR Draft** (`src/alchemi_rsi_experiment.py`, `tests/test_reference_capture.py`) |
| **`open-agent-infra/RSInfer`** | `false` / **`false` (active)** | **`Apache-2.0`** (none) | `2cb4788363fc743792a8a34550f5c1d2ca670175` | `1` open PR (`#6` Mooncake PD disaggregation; `0` files in `engine/core/manifest/`), `0` open issues | **Staged Patch + PR Draft** (`engine/core/manifest/checks.py`, `tests/units/core/test_manifest.py`) |

---

## 2. Staged Patches, Drafts & SHA-256 Index

| Artifact Path (under `$HOME/Projects/expedition/scratch/upstream_prs_w1/`) | Target Repo | SHA-256 | Forward `git apply --check` | Safety Scan |
| :--- | :--- | :--- | :--- | :--- |
| `HVM2.patch` | `HigherOrderCO/HVM2` | `f0fd5dd020e0600ec273893ebeb528f1b76f7a488625ec03a504e1e016a70ec8` | `PASS` | `PASS` |
| `HVM2_PR_DRAFT.md` | `HigherOrderCO/HVM2` | `fc5d46dc09fedb11bde149dd776af617d3a6220256b99ddf32d51d01bf44bfb1` | N/A | `PASS` |
| `kindelia_Kindelia_ISSUE_DRAFT.md` | `kindelia/Kindelia` | `7215090cad8c9b74c7505c59804e7c40b0f587bc5fea4ec85e620bc5f4dbb886` | N/A | `PASS` |
| `lean-stochastic-thermodynamics.patch` | `richardsondx/lean-stochastic-thermodynamics` | `5a25862ec8c892349f9a0d2b1d2b6271bc7e7d033c98d0b9e44d70093d948955` | `PASS` | `PASS` |
| `lean-stochastic-thermodynamics_PR_DRAFT.md` | `richardsondx/lean-stochastic-thermodynamics` | `274d0bd8710d52d3064b4f91c8d88ba42a9abc8a1bc9089a0481078048811a2e` | N/A | `PASS` |
| `ByTheirOwnMaking.patch` | `lamm-mit/ByTheirOwnMaking` | `599aa2c44e30b1c44406cb066711a7d2fcf3b715798f5d4b746b7baed6fcc9f1` | `PASS` | `PASS` |
| `ByTheirOwnMaking_PR_DRAFT.md` | `lamm-mit/ByTheirOwnMaking` | `d17929b9432bdf141821564f9b8bbb3b2e4f139da0f7a2ed87367711b395eb4f` | N/A | `PASS` |
| `RSInfer.patch` | `open-agent-infra/RSInfer` | `45c0c0abebeae4a1ab2ed16812885fdeca42202aaf3c2ec3b5645301c5fde40b` | `PASS` | `PASS` |
| `RSInfer_PR_DRAFT.md` | `open-agent-infra/RSInfer` | `60333eb3d5dc07ad3b810052d1eda986a5e3327743b5882f6e6812f5e436b6cf` | N/A | `PASS` |

---

## 3. Verification Verdicts

1. **`HigherOrderCO/HVM2`** (`$HOME/Projects/expedition/worktrees/upstream_HVM2`):
   - **Pre-fix repro:** GCC emitted `-Wuse-after-free` on `src/run.cu:624` (`ferror(fp)` after `fclose(fp)`); standalone `ASan+UBSan` probe reproduced `global-buffer-overflow` at index `256` on `FILE_POINTERS[256]` when looping to `sizeof(FILE_POINTERS)` (`2048`); `book_init` bound `"DL_CLOSE"` to `io_dl_open` in `src/run.c:733` and `src/run.cu:848`; `src/cmp.rs:269` `FIXME` confirmed moot (`NONE = 0xFFFFFFFF` has tag `7 = SWI`, not `REF`).
   - **Post-fix verdict (`PASS`, scoped):** `cargo build` + `cargo test --lib` (`1 passed`, `0` `-Wuse-after-free` warnings on `src/run.cu` / `src/run.c`); `./target/debug/hvm run-c` `5/5` PASS across `tests/programs/io/*.hvm`; standalone C harness (`gcc -O1 -g -Werror=use-after-free -Werror=array-bounds -fsanitize=address,undefined -fno-sanitize-recover=all`) `HVM2_IO_BOUNDS_OK`. *(Scope note: CUDA runtime execution `run-cu` was not invoked, and baseline `tests/run.rs` snapshot `empty.hvm` already failed on `main` due to Rust panic header thread ID format.)*
2. **`richardsondx/lean-stochastic-thermodynamics`** (`$HOME/Projects/expedition/worktrees/upstream_lean-stochastic-thermodynamics`):
   - **Pre-fix check:** Confirmed `G1` (`TURBound`/`TURStatement` unproved schemas) and `G8` (`FluxData.F_pos` quantifying over `i = j`).
   - **Post-fix verdict (`PASS`):** Lean `v4.36.0` `lake build StochasticThermodynamics` (`3986 jobs`, `0` new warnings); `#print axioms` confirms `[propext, Classical.choice, Quot.sound]` (`0` `sorryAx`, `0` custom axioms) across all 6 original + 6 new exported theorems (`offDiagEntropyProduction_nonneg`, `entropyTerm_ge_sq_div`, `Unicyclic3Rates.master_equation_stationary`, `offDiagEntropyProduction_eq_two_mul_entropyRate`, `Unicyclic3Rates.turBound`, `Unicyclic3Rates.turStatement`); `leanchecker StochasticThermodynamics` (`RC=0`) and `leanchecker --fresh StochasticThermodynamics` (`RC=0`, replayed all `3,986` modules).
3. **`lamm-mit/ByTheirOwnMaking`** (`$HOME/Projects/expedition/worktrees/upstream_ByTheirOwnMaking`):
   - **Pre-fix repro:** Calling `OrthogonalExpandingLoRALinear.finalize_reference_capture()` with `torch.zeros((8, 64))` returned `V_in_ref` shape `(64, 8)` instead of `(64, 0)`.
   - **Post-fix verdict (`PASS`):** `tests/test_reference_capture.py` (`4/4` tests) passed across all 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`); `audit-check --safety-scan --include-host-hygiene` **PASS** on both `src/alchemi_rsi_experiment.py` and `tests/test_reference_capture.py`.
4. **`open-agent-infra/RSInfer`** (`$HOME/Projects/expedition/worktrees/upstream_RSInfer`):
   - **Post-fix verdict (`PASS`):** `pytest tests/units/core/ tests/units/frontend/test_manifest.py tests/scenarios/test_no_temporary_checks.py -q` passed **`65/65`** across all 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), including `test_frontend_and_request_table_units_obey_the_engine_rules` over the live `engine/` tree and 11 new positive/negative regression cases; `audit-check --safety-scan --include-host-hygiene` **PASS** on `engine/core/manifest/checks.py`.

---

## 4. PI Sign-Off Checklist (Pre-Submission)

- [ ] Blinded external audit (`SOP-11`) clearances reviewed for each patch + draft.
- [ ] PI explicit sign-off (`SOP-12`) obtained before creating any fork branch, pushing, or opening any PR/issue:
  - [ ] `kindelia/Kindelia` Gate-0 License Clarification Issue (`kindelia_Kindelia_ISSUE_DRAFT.md`).
  - [ ] `HigherOrderCO/HVM2` IO bounds/UAF/`DL_CLOSE` PR (`HVM2.patch` + `HVM2_PR_DRAFT.md`).
  - [ ] `richardsondx/lean-stochastic-thermodynamics` `G1`+`G8` Lean `4.36.0` PR (`lean-stochastic-thermodynamics.patch` + `lean-stochastic-thermodynamics_PR_DRAFT.md`).
  - [ ] `lamm-mit/ByTheirOwnMaking` `finalize_reference_capture` `-0:` PR (`ByTheirOwnMaking.patch` + `ByTheirOwnMaking_PR_DRAFT.md`).
  - [ ] `open-agent-infra/RSInfer` `checks.py` AST hardening PR (`RSInfer.patch` + `RSInfer_PR_DRAFT.md`, verify rebase against `#6` if `#6` lands first).
- [ ] Confirm `0` raw home paths, `0` internal IDs, and `0` secrets before paste/push (`aletheia audit-check --safety-scan --include-host-hygiene` re-verified).
