# External & Deterministic Delta-3 Audit — `aletheia#123` `S121`–`S127` Follow-Ups (`#4113`)

- **Timestamp (UTC):** `2026-11-26T19:41:00Z`
- **Target Repo & Commit:** `publish/aletheia-issue123-s121-s127-followups` (`fix/issue-123-s121-s127-followups @ 3cbe76aa6984cb5ded01d0049b838f3c30d20082`, strict `+1` off live `origin/main @ 49abcbac6641`, `git merge-tree --write-tree origin/main HEAD` -> `RC=0`, `4` modified files strictly under `studies/tracks_s121_s124_s127/`)
- **Provenance (recorded externally, zero model/harness identity inside external prompts):**
  - Disjoint External Collaborator: `grok 1.0.92` (`grok-4.7-build-fast`, read-only archive snapshot, `4,283 B`, `RC=0` — disjoint from Delta-2 `claude 2.1.332`)
  - Independent Local Deterministic & Adversarial Verification (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`): `aletheia audit-check --strict-ancestors`, `3× -I` `--check-zone-b --json` & `test_tracks_s121_s124_s127.py`, dual `aletheia mutate`, `54`-site `BoolOp` sweep, and live CLI hardening/tamper probes
- **Overall Verdict:** **`PASS`** (`HIGH 0 · MED 0 · LOW 0`)

---

## 1. Audited Artifact SHA-256 Manifest (`4` Files)

| File | SHA-256 |
|---|---|
| `studies/tracks_s121_s124_s127/README.md` | `b00dbbe24cef3fd76f296b429c0175abd9e93ae67b9b59e029dad89811526348` |
| `studies/tracks_s121_s124_s127/track_s121_loopcd_platosphere/mlos_zone_b_w11_loopcd_platosphere.json` | `3ee24c5ae3f2bca8083bd9abb2946c9667275ac12ec667e83877d780a0f318bb` |
| `studies/tracks_s121_s124_s127/track_s121_loopcd_platosphere/run_w11_live_loopcd_platosphere.py` | `ede4ed6ea4061416060ce685d27cb8f0b291602f0d5257f85f1197d8cfbd6d53` |
| `studies/tracks_s121_s124_s127/track_s121_loopcd_platosphere/test_w11_live_loopcd_platosphere_r5.py` | `fbd4156f87d803040f839dc08777835cca786a888ce6ecabc2d3d153e6f7a592` |

---

## 2. Deterministic, Mutation, & Live Tamper Matrix (`100% PASS`)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| Mergeability vs `origin/main` | `git merge-tree --write-tree origin/main HEAD` | **`RC=0`** (clean, `4` files strictly under `studies/tracks_s121_s124_s127/`) |
| `aletheia audit-check` | `--strict-ancestors --safety-scan --strict-unseeded` | **`PASS`** (`passed: True`) |
| `3× -I` Zone-B CLI Determinism | `-I -B`, `-I -O -B`, `-I -B -W error` on `--check-zone-b --json` | Bit-identical SHA-256 `cb7403bc0fdec3669d7080a28138684b99814dfed65c8391f47a69e89c624f47` ×3 |
| Integration & R5 Tests | `python3 {-I -B, -I -O -B, -I -B -W error} tests/test_tracks_s121_s124_s127.py` | **`6/6 OK ×3`** (`35.148s`, `30.752s`, `37.310s`) |
| Dual `aletheia mutate` | `mutate run_w11_live_loopcd_platosphere.py --max-mutants 0 --timeout 60 --workers 4` (`default` & `--guards require_ok`) | **`69/69 = 100.0%` KILLED** (`default`) & **`69/69 = 100.0%` KILLED** (`require_ok`), `0` survived, `null_mutant: passed`, `truncated: False` |
| Whole-File AST `BoolOp` Sweep | Direct `and <-> or` mutation sweep across verifier | **`54/54 = 100.0%` KILLED** (`0` survived) |
| Prior MED #1 (`\u00e9`*64) | Replace `receipt_sha256` with non-ASCII 64-char string | **`RC=2`** `RECEIPT_SHA_MISSING` (zero traceback) |
| Prior MED #2 (`determinism_pins`) | Replace `determinism_pins` with `{}` + re-hash receipt | **`RC=2`** `RECEIPT_HARDWARE_INVALID` |
| Prior MED #3 (`Probe A` stripped) | Strip Probe A + re-hash payload & receipt | **`RC=2`** `RESULTS_SCHEMA_INVALID` |
| FIFO / Bad UTF-8 / `4400`-digit / Depth-65 / Ancestor Symlink / Missing Zone-B `--selftest-stdlib` | Live subprocess boundary probes (`PYTHONINTMAXSTRDIGITS=0` for `4400`-digit) | All rejected fail-closed (`RC=2`, zero tracebacks): `ZONEB_FILE_MISSING`, `RECEIPT_JSON_INVALID`, `ZONEB_PREREG_MISSING` |

---

## 3. Closure of Prior Delta-2 Findings

1. **Prior MED #1 (`^[0-9a-f]{64}\Z` / `^[0-9a-f]{40}\Z` before `hmac.compare_digest`):** Closed cleanly (`run_w11_live_loopcd_platosphere.py:117-118,:760-767,:785-792,:844-848`). Both `"A"*64` and `"\u00e9"*64` reject with structured `RESULTS_SHA_MISSING` / `RECEIPT_SHA_MISSING` (`RC=2`).
2. **Prior MED #2 (`EXPECTED_DETERMINISM_PINS`, `host`, `gpu_telemetry_available`, allowlists):** Closed cleanly (`:44-94,:751-830`) with strict `is True`/`is False` and `type(exit_code) is int` guards.
3. **Prior MED #3 (`_verify_probe_a_and_b_contents` & default committed pins):** Closed cleanly (`:40-42,:637-733`). Recomputes Probe A grids/summary and Probe B gates/means/verdict from raw inputs, guards `OverflowError`, and enforces committed pins by default when `track_dir is None` (or `--require-committed-pins`).
4. **Prior MED #4 (`git_head` cross-check & `README.md` parity):** Closed cleanly (`:835-869`, `mlos_zone_b_w11_loopcd_platosphere.json:10-21,:58-66`, `README.md:35`).
5. **Prior LOW #5 (`dir_fd` `O_DIRECTORY|O_NOFOLLOW`, `_GIT_EXE_CANDIDATES`, fail-closed `--selftest-stdlib`, `main()` error handling):** Closed cleanly (`:110,:160-211,:472-516,:906-914,:1957-1997`). Both `Wave11ProbeError`, `OSError` (incl. `BrokenPipeError`), and `OverflowError` exit `2` with zero tracebacks.

---

## 4. Verdict

**`PASS`** — All `5/5` Delta-2 findings verified closed across code, live tamper probes, `69/69` dual mutation, `54/54 BoolOp`, `3× -I`, `audit-check`, and disjoint `grok-4.7-build-fast` external audit (`0` open findings). Ready to push as `Foundation-0/aletheia` `#123` update.
