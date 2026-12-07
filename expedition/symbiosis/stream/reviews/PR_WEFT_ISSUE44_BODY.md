## Summary

Implements the mechanical revert-atomicity and fail-closed validation slice of #44 in `weft/runtime/gateway/gateway.py` (explicitly keeping #44's separate policy questions — 85/15 economic rounding for amount `1`, lineage-vs-direct `get_creator` priority, payee fallback, and local Solidity/EVM toolchain setup — untouched).

### Mechanical Fixes (`weft/runtime/gateway/gateway.py`)

1. **Atomic revert semantics in `adjudicate_tension_dispute` (#44 headline gap):**
   - Validates `caller == governor_core`, exact `type(confirm_malicious) is bool`, `type(dispute_id) is int and dispute_id in self.disputes` (`ASL_ERROR: DISPUTE_NONEXISTENT`, replacing raw `KeyError` and closing `dispute_id=True` aliasing `1`), unadjudicated state, independent-adjudicator check, and sufficient slashing balance **before** mutating `dispute.adjudicated`, `dispute.confirmed_malicious`, `dispute.recipient`, `balances`, or `event_log`.
   - When slashing fails (`ASL_ERROR: INSUFFICIENT_SLASHING_BALANCE`), the dispute remains cleanly unadjudicated and retryable once funded — matching EVM/Solidity revert semantics (`TensionGovernor.sol:102-108`).
   - Emits `DisputeAdjudicated` (`EVENT_TOPIC_HASHES["DisputeAdjudicated"]`) atomically on commit (`recipient` when `confirm_malicious=True`, `ZERO_ADDRESS` when `False`), and uses `.get(swarm, 0) - penalty` so `critical_fraction_penalty == 0` on an unfunded swarm does not raise `KeyError`.
2. **Fail-closed tension telemetry validation in `report_tension_fracture`:**
   - Rejects non-finite (`NaN`, `+Inf`, `-Inf`), negative, boolean, non-numeric, and float-overflowing (`10**400`) telemetry (`ASL_ERROR: INVALID_TENSION_TELEMETRY`) instead of opening slashable disputes through `verify_tension_bound`'s `excision_triggered=True` fallback.
3. **Fail-closed input and constructor invariants across `LedgerTriadSimulator` & `validate_rpc_endpoint`:**
   - Rejects zero/blank/non-string addresses and hashes (`ZERO_ADDRESS`, `ZERO_BYTES32`, `""`), negative/float/boolean amounts (closing negative minting, float truncation in `execute_excision_valve`, and `bool` coercion), invalid simulator constructor bounds, and non-bool `allow_remote` / `authorized` flags — leaving all modeled state and `event_log` byte-identical on every rejected call.
4. **R5 Revert-Atomicity Test Suite (`weft/runtime/gateway/test_gateway_revert_atomicity.py`):**
   - Zero bare `assert`s; verifies full deep-snapshot revert invariance across every error path, exact boundary retry after funding, `NaN`/`±Inf`/`10**400`/negative telemetry rejections, and pins that #44's policy boundaries (`(1, 0)` split on amount `1` and direct-registration precedence in `get_creator`) remain intentionally unchanged.

Refs #44.

## Verification

- **4-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -I -B`):** `python3 <flags> weft/runtime/gateway/test_gateway_revert_atomicity.py` passes **`6/6 OK`** across all four modes.
- **CI Discovery & Lane Check:** `python3 <flags> -m unittest discover -s weft/runtime/gateway -p 'test_*.py'` passes **`11/11 OK`** across `-B`, `-O -B`, and `-B -W error`; `python3 -I -B scripts/check_lanes.py` exits `0`.
- **Whole-File Mutation & AST `BoolOp` Strength (external `aletheia v2.0.0` verification, `-O -B -W error`):**
  - Live `aletheia v2.0.0 mutate weft/runtime/gateway/gateway.py --max-mutants 0 --add-cwd --guards _require_non_negative_int _require_finite_non_negative_tension`: **`53/53` (`100.0%`, `survived=0`, `truncated=False`) KILLED**.
  - Exhaustive whole-file AST `BoolOp` (`and` <-> `or`) sweep across `weft/runtime/gateway/gateway.py`: **`12/12` (`100.0%`, `survived=[]`) KILLED**.
  - `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan`: `PASS` on both touched files (`0` bare `assert`s, `0` leaks, `0` CRLF, `0` pycache, `0` safety findings).
- **Merge Compatibility:** Clean `git merge-tree --write-tree` (`RC=0`) against live `origin/main` (`c08b9695`) and all `13/13` mergeable open `Moissanite-Labs/weft` PRs (`#132`, `#171`, `#173`, `#182`, `#206`, `#211`, `#212`, `#217`, `#219`, `#221`, `#224`, `#225`, `#227`; zero file overlap with superseded `#180`/`#181`, which already conflict with `origin/main` on `papers/03-certified-morphogenesis/` and `weft/runtime/plasm/`).
