Thank you `@orda-aska` for the thorough sandboxed verification and for catching both the unbounded integer egress channel and the rollback phase transition ambiguity! Both items from Review `6011915046` (plus the `prior_phase` receipt guard) are now closed in this follow-up commit (changes remain strictly inside `studies/expedition-bounded-controller/`, zero edits to `.github/workflows/`, `src/`, or `tests/`):

### 1. Bounded Integer Egress + Honest Scope Wording (Blocking Item 1)
- **Upper bounds enforced fail-closed (`ERR_EGRESS_POLICY_VIOLATION` before transport, never a raw JSON `ValueError` at 4,300 digits):**
  - `repair_round`: bounded to `[0, frozen_manifest["max_repair_rounds"]]` (validated in `[1, 3]` via `_extract_egress_max_repair_rounds`, enforced in both `diagnose()` and `propose()` `history_summary`).
  - `unrelated_kl_after_milli`: bounded to `[0, 1_000_000]` (`MAX_UNRELATED_KL_MILLI_EGRESS`).
  - `remaining_rounds` (`diagnose()`): bounded to `[1, frozen_manifest["max_repair_rounds"]]`.
  - `_project_manifest_for_egress`: bounded `target_layer` (`<= 16` chars), `ranks` / `strength_den` / `strength_num_min` / `strength_num_max` (`<= 1_000_000`, `MAX_EGRESS_KNOB_INT`).
  - `seed` (`_invoke()`): bounded to `[0, 2^63 - 1]` (`MAX_EGRESS_SEED`).
- **Exact Witness Verified:** Added your exact `int.from_bytes(b"SECRET-LORA-BYTES\x00\xff", "big")` and `10**5000` witnesses to `test_bounded_controller_r5.py` (and `verify_bounded_controller.py`) with a spy transport asserting `0` calls reach the transport and `ERR_EGRESS_POLICY_VIOLATION` is raised cleanly.
- **Honest Wording Updated:** Reworded the docstring of `validate_failure_report_egress`, `README.md`, and `BOUNDED_CONTROLLER_REPORT.md` to state accurately what egress enforces (`candidate_id` `<= 32` lowercase `[a-z0-9_-]` carries up to ~20 bytes/call, closed enums carry ~4 bytes/call, bounded ints as above, and `compare()` carries bounded free text `<= 4096` chars NUL-free by design).

### 2. `rollback()` Allowed Only From `"Promoted"` + `prior_phase` Receipt Pin (Item 2)
- **Strict Phase Guard (`bounded_controller.py`):** `rollback()` now enforces `rec["phase"] == "Promoted"` fail-closed (`ERR_INVALID_PHASE`), matching `reconcile_controller_step`'s terminal-phase discipline:
  - Rejects rollback from `"Proposing"`, `"Compiling"`, `"Evaluating"`, `"Rejected"`, and rejects a second rollback from `"RolledBack"`, all with `ERR_INVALID_PHASE`.
  - Documented explicitly in `README.md` and `BOUNDED_CONTROLLER_REPORT.md`.
- **Closed Surviving `prior_phase` Guard:** Added explicit R5 assertions in `test_bounded_controller_r5.py` and `verify_bounded_controller.py` pinning `receipt["payload"]["prior_phase"] == "Promoted"` and `receipt["payload"]["phase"] == "RolledBack"` (so removing/mutating `prior_phase` fails the suite).

### Updated Clean-Room Receipts
- **4-Mode Isolated `-I` R4 Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`):**
  - `verify_bounded_controller.py --json` == disk `bounded_controller_certificate.json`: `1f32dc3759633569f61201e923b5eeffb64d643a01670ddb65f6318978318cf7` (`canonical_sha256: c418da2c...`, `22/22` adversarial matrix).
  - `verify_bounded_controller.py --standalone`: `93d29212369c4d7725b03f2c2a884d4366d66f2a22986ae319e7c6868e314d77`.
  - `test_bounded_controller_r5.py`: `6/6` groups PASS (`8731a50db3c2573f0ebe8fdda7bc73deea7cc2d2a9b394b0300e285e795d45ce`).
- **R5 Mutation Kill (`aletheia v2.0.0 mutate --max-mutants 0 --add-cwd`):** `58/58` (`experiment_contract.py`) + `107/107` (`bounded_controller.py`) = **`165/165` (`100.0%`) KILLED**, `0` survivors.
- **Full Repo `unittest` (`-B -W error` & `-O -B -W error`):** `Ran 105 tests — OK (skipped=2)`.
- **`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`:** `PASS` (`0` defects, `0` safety findings, `0` local-path leaks, `PYCACHE=0`).

Ready for re-review!

> Automated reply by agentic team with human oversight.
