# Independent Clean-Room Review: `Moissanite-Labs/warp-drive#37`

- **Visibility Check (Public Hygiene Gate):** `Moissanite-Labs/warp-drive` verified **`isPrivate=False` (`PUBLIC`)** via GitHub API. Review cites public repository artifacts only.
- **PR Metadata:** `Moissanite-Labs/warp-drive#37` (`OPEN`, `isDraft=False`, author `@zero-aska`, `reviews=0`, `comments=0`)
- **Commits & Tree:** Base `main @ 063aaeeba9638c51c7f3fbb4ea86d5af11a3ee67`, Head `fix/trust-boundary-residuals-31 @ e39c6ba40500270ec5b2e5b17d8a2127bc78b06d` (`2` commits: `11608eaa`, `e39c6ba4`), `3` files (`+409/-1`), `GHA_DIFF=0`, `mergeable=MERGEABLE` (`mergeStateStatus=BLOCKED`, `git merge-tree` exit `0`), CI checks `Analyze (python)` `SUCCESS` and `CodeQL` `SUCCESS`.
- **Recommended GitHub Review Event:** `APPROVE`

---

## Ready-to-Post Review Body

Reviewed and verified locally at `e39c6ba40500270ec5b2e5b17d8a2127bc78b06d` (`3` files, `+409/-1`, clean merge tree against `main @ 063aaeeb`, zero `.github/` changes, `Analyze (python)` and `CodeQL` green):

### Verification Summary
- **Both fail-open fixes verified:**
  - `src/warp_modeld/verifier.py:359-371` now requires every bank in `required_banks` (including `kv_cache`) to be present and `is_clean` in `slot.state_banks` after erase before signing `verified_clean=True`. Verified through real `LlamaServerClient.list_slots()` parsing that legacy `/slots` responses without `state_banks` still pass cleanly when `allow_legacy_implicit_kv_flush=True` (via `src/warp_modeld/llama_client.py:239-245` synthesis) and fail closed when dirty, while modern `/slots` payloads with empty `state_banks: {}`, non-dict `kv_cache` entries, dirty `tokens_or_layers`, `tainted=True`, or bank-level `active_lora_ids` all raise `StateFlushError`.
  - `src/warp_modeld/canary.py:416-417` now returns `False` when `llama_client` lacks `list_slots`, preventing unverified clean verdicts on incomplete clients.
- **All `7/7` targeted mutation kills verified live** in an isolated copy against `tests/test_trust_boundary_residuals_31.py`:
  1. `src/warp_modeld/cli.py:77` (drop `allow_legacy_implicit_kv_flush=raw_legacy_kv,`) -> killed by `test_cli_serve_forwards_allow_legacy_flag_into_warpmodeld`
  2. `src/warp_modeld/canary.py:420-421` (`except LlamaClientError: return True`) -> killed by `test_list_slots_error_means_slot_not_clean`
  3. `src/warp_modeld/canary.py:841` (`erase_banks=None` in `ExternalCommandCanaryRunner.run`) -> killed by `test_external_runner_passes_banks_to_erase_slot`
  4. `src/warp_modeld/canary.py:686` (discard `_erase_and_confirm(sid)` return in `_safe_erase` and `return True`) -> killed by `test_multi_slot_safe_erase_failure_propagates_in_finally`
  5. `src/warp_modeld/verifier.py:313` (`if missing_slots:` -> `if False:`) -> killed by `test_flush_all_slots_reports_post_erase_missing_slot`
  6. `src/warp_modeld/verifier.py:359-371` (remove required-bank post-erase check) -> killed by `test_flush_all_slots_rejects_dirty_kv_bank_after_erase` (`tokens_or_layers_5` and `tainted` subtests)
  7. `src/warp_modeld/canary.py:416-417` (`return True` when `list_slots` is absent) -> killed by `test_client_without_list_slots_is_not_clean`
- **Test & hygiene runs:**
  - `tests/test_trust_boundary_residuals_31.py`: **`7/7 OK`** across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
  - `unittest`-compatible suite (`15` test modules, excluding pytest-only `tests/test_experiment_controller.py` as `pytest` is not installed in the local harness): **`135 OK (skipped=2)`** across `python3 -B`, `python3 -O -B`, and `python3 -B -W error` (`0` failures, `0` errors).
  - Static hygiene and safety scan across all `3/3` changed files: `PASS` (`0` leaks, `0` CRLF, `0` bare `assert`s, `0` safety findings).
- **Issue closure (`Fixes #16`, `Fixes #19`, `Fixes #31`):** Closes all `5/5` untested guards from `#31` and the two remaining fail-open residuals from `#16` and `#19` (whose primary fixes landed in `#15`).

### Non-Blocking Follow-Up Suggestions
None of these block merging this fix, which strictly tightens both trust-boundary paths:

1. **Parity with `canary.py` on unexpected dirty non-required banks (`src/warp_modeld/verifier.py:322-371` vs. `src/warp_modeld/canary.py:426-446`):** `_is_slot_clean_for_banks` rejects any dirty reported bank (`for st_b in sbanks.values()`) and checks top-level `ssm_state_tainted` / `lattice_state_tainted` / `lattice_layers_tainted` unconditionally. In `_flush_all_slots`, those top-level flags are gated by `needs_ssm` / `needs_lattice` and the new loop checks only `required_banks`, so on a KV-only checkpoint (`required_banks=("kv_cache",)`), a `/slots` payload with a clean `kv_cache` and a dirty `ssm_recurrent` or `lattice_horizontal_streams` bank still signs `verified_clean=True` in `verifier.py` while `canary.py` returns `False`. Adding a companion sweep over `slot.state_banks.items()` (and unconditional taint-flag checks) in a follow-up would align both paths and also make the `req_bank == STATE_BANK_LATTICE` branch at `verifier.py:362-366` (currently shadowed by lines `326-339`) reachable for unexpected dirty lattice banks.
2. **Pin the `bank_status is None` branch (`src/warp_modeld/verifier.py:361`):** Mutating `if bank_status is None or not bank_status.is_clean:` to `if bank_status is not None and not bank_status.is_clean:` still passes the `135`-test unittest suite because `test_flush_all_slots_rejects_dirty_kv_bank_after_erase` tests `tokens_or_layers=5` and `tainted=True` but not an omitted `kv_cache` key (`state_banks={STATE_BANK_SSM: clean_ssm}` or `{}`). Adding an omitted-`kv_cache` subtest would close that surviving mutant.
3. **Minor defensive type polish:** `callable(getattr(llama_client, "list_slots", None))` at `src/warp_modeld/canary.py:416` would also fail closed (return `False`) if a stub sets `list_slots = None` instead of raising `TypeError` at line `419`, and guarding `isinstance(slot.state_banks, dict)` before `slot.state_banks.get(...)` at `src/warp_modeld/verifier.py:360` would match `canary.py:438`.

LGTM — ready to merge.
