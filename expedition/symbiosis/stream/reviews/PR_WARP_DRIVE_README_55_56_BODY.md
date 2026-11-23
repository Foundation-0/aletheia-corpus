## Summary

Reconciles `README.md` test-runner commands and offline test counts against live `main` (`4653d62e`) and clearly labels the `2026-11-19` live `llama-server` timing line as an unarchived past author-host run with no committed run receipt in this repository.

Closes #55
Closes #56

## Changes (`README.md`)

1. **Test runners & offline counts (`#55`, lines 38-48 and 83):**
   - Documents both runners explicitly:
     - `PYTHONPATH=src pytest tests/` -> **245 passed, 2 skipped** (`247` collected across `15` test modules at `main @ 4653d62e`: `126` passing `unittest.TestCase` methods across `13` stdlib modules, `16` functions in `tests/test_experiment_contract.py`, and `103` parametrized cases in `tests/test_experiment_controller.py`, up `+27` from `218` passed / `2` skipped at `063aaee` after PR `#59`).
     - `PYTHONPATH=src python3 -m unittest discover -s tests -v` -> **128 `unittest.TestCase` items (`126` passed, `2` skipped)** when `pytest` is installed (explicitly noting that `unittest discover` omits the `119` `pytest`-style experiment tests and fails to import `tests/test_experiment_controller.py` on hosts without `pytest`).
   - Names both opt-in live skipped tests and their gating environment variables: `tests/test_live_llama_smoke.py` (`WARP_LIVE_LLAMA_TEST=1`, `WARP_LIVE_BASE_GGUF`, `WEFT_SRC`) and `tests/test_live_cerebras_smoke.py` (`WARP_LIVE_CEREBRAS_TEST=1`, `CEREBRAS_API_KEY`).
2. **Unarchived past author-host live run disclosure (`#56`, line 85):**
   - Relabels the `16.71 us` / `4.90 s` / `4.22 ms` / `84,384`-byte LoRA bullet as a **past unarchived author-host live run** (`2026-11-19`, commit `763355f`, unrecorded CPU host running `llama-server` 0.5.0 build 11146 / commit `7fe450e19` on `Qwen2.5-1.5B-Instruct`; no `.gguf`, log, or `.jsonl` receipt committed in this repository).
   - Separates those past host numbers from what the committed opt-in harness (`tests/test_live_llama_smoke.py::TestLiveLlamaSmoke::test_live_full_stage1_to_stage4_real_llama_server_and_weft_lora`) actually asserts (`stage2_elapsed_ns < 5_000_000` [`5 ms`], `5` live shadow canaries, slot-0 erase, bit-exact base output restoration, and a 4-receipt HMAC-SHA256 ledger chain).

## Verification

- Verified exact test breakdown live on `main @ 4653d62e`:
  - `128` `unittest.TestCase` tests (`126` passed, `2` skipped: `test_live_full_stage1_to_stage4_real_llama_server_and_weft_lora` and `test_live_propose_records_served_model`).
  - `16/16` passing in `tests/test_experiment_contract.py`.
  - `103/103` passing parametrized cases in `tests/test_experiment_controller.py` (`+27` vs `76` at `063aaee`, confirming `218 + 27 = 245` passed + `2` skipped).
- Verified `git show 763355f` and repository grep confirming the `2026-11-19` provenance date and absence of any tracked `.gguf`/log/`.jsonl` receipt for the line 79 timings.
- Merge-tree checks (`git merge-tree --write-tree`): clean `RC=0` against `origin/main` (`4653d62e`) and open PRs `#36`, `#42`, `#43`, `#60`, `#61`, `#62`, `#63`, `#64`. Expected 1-line conflict on `README.md:77` against open PR `#41` (`0d3b5514`), which edits that same line with an earlier `174` count.
- `aletheia v2.0.0 audit-check README.md --strict-ancestors --safety-scan`: `PASS` (`0` leaks/CRLF/safety findings).
