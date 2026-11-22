# Staged PR #16 Updated Body & Reply to Review 6011158111 (`Proven-Commons/mcproof#16`)

> **Status:** Staged locally after commit `d8e92d84201ae5d840816cbd2733bdb4755b18fa` on branch `feat/hardening-mcp-gaps-and-issue12`. Do NOT push or post to GitHub until pre-push verification clears.

---

## Part 1: Updated PR #16 Body (100% Repo-Accurate)

### Summary

Hardens fail-closed certificate, portfolio, LP, and sandbox validation in `src/mcproof/domain_protocol.py`, adds Issue `#12` post-hoc oracle-vs-grader gap accounting and opt-in subtier early-stop gating in `src/mcproof/repair_loop.py`, and adds a dedicated in-repo regression and guard-coverage test suite in `tests/test_pr16_hardening_and_issue12.py`.

### Changes

#### 1. `src/mcproof/domain_protocol.py`
- **Sandbox `injected_globals` key validation (`L429`):** validates keys with `re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]{0,63}", key)` (rejecting trailing newlines and non-identifier keys that could break preamble injection).
- **Portfolio bounds (`audit_portfolio_bounds`, `L605-680`):** fails closed on empty/non-sequence inputs (`CERT_PORTFOLIO_EMPTY`), non-mapping rows, non-count bounds, non-string `epistemic_status`, all three bound inversions (`proven_floor > shortest_known`, `shortest_known > live_record`, and transitive `proven_floor > live_record`), and whitespace-padded `epistemic_status` (`raw_row_status.strip().upper() in ("VERIFIED", "PROVEN")`) on unregistered IDs.
- **Unicode visibility & recursive witness validation (`_citation_text_visible`, `_witness_value_valid`, `L686-713`):** filters Unicode invisible/separator/control/nonspacing-mark categories (`Cc`, `Cf`, `Cn`, `Cs`, `Mn`, `Zl`, `Zp`, `Zs`) plus blank-looking filler codepoints (`U+2800`, `U+3164`, `U+FFA0`, `U+115F`, `U+1160`, `U+17B4`, `U+17B5`, `U+180E`, `U+034F`)—blocking standalone variation selectors (`U+FE00`, `U+FE0F`, `U+E0100`, `U+180B`) while preserving NFD accented text (`e\u0301`)—and recursively rejects `None`, `bool`, `float`, blank strings, empty containers (`[]`, `{}`), nested empty containers (`[[]]`, `[{}]`, `[{"a": ""}]`), and over-deep structures (`depth > 16`).
- **Dual witness keys (`audit_transition_certificate`, `L1116-1147`):** validates **all** present keys in `("witness", "winning_witness")` for non-emptiness and (when `witness_cost` is absent) length consistency against `proven_floor`.
- **`must_fail_controls` (`A6`) coverage (`L994-1039`):** enforces non-blank visible control names, rejects `control_records` omitting `oracle_invoked` or `unexpectedly_passed`, and enforces `CERT_A6_CONTROL_COVERAGE_INCOMPLETE` whenever non-empty `must_fail_controls` is declared—including when `control_records` is omitted entirely (closing the default `mcproof audit-cert` path as well as Python callers).
- **Differential engines (`F-01`), TCB pins (`F-03`), instance digests, and `F-08`:** validates every present engine list in `("oracles_checked", "engines_verified", "checkers_executed")`, every present digest key in `tcb_pins` (`checker_sha256`, `checker_auditor_py_sha256`), and non-zero lowercase 64-hex `SHA256_64_RE.fullmatch` format on `witness_or_proof_sha256`, `instance_sha256`, and `canonical_instance_sha256` (`CERT_INSTANCE_DIGEST_MALFORMED`), plus `certified_lower_bound` type validation.
- **Exact rational LP certifier (`verify_rational_lp_certificate`, `L1306-1420`):** fails closed on non-object inputs (`LP_CERT_NOT_AN_OBJECT`), non-string `mode`, non-list `A`/`b`/`y`/`c` or non-list rows of `A` (`LP_CERT_MALFORMED`), and empty systems (`LP_CERT_EMPTY_SYSTEM`).

#### 2. `src/mcproof/repair_loop.py` & `src/mcproof/__init__.py`
- **Backward-compatible default & label-free best-turn retention (`run_repair_item`, `L1630-1864`):** keeps `forbid_subtier_early_stop: bool = False` as the default so existing callers and custom oracles (including `test_standalone_label_free_loop_stagnation_and_checkpoint_pure_stdlib`) retain their contract. When opt-in `forbid_subtier_early_stop=True` or `allow_early_stop=False` blocks early stopping, tracks the earliest highest-tier oracle-passing turn (`VERIFIED`/`PROVEN` > subtier > failed, using only label-free inference signals) so passing candidates are never silently dropped for a worse later turn.
- **Per-turn oracle-vs-grader gap accounting (`summarize_oracle_grader_gap`, `L2035-2105`):** counts oracle passes from per-turn `inference_passed` whenever turn records exist (falling back to `inference_certified` for compact receipts without `turns`), so families with early-stopping disabled or subtier-blocked still measure their true false-pass rate instead of reporting `0` / `UNMEASURED_OR_UNDERPOWERED_ORACLE_GAP`.
- **Eligibility gate wired into `run_repair_split` (`L1892-2023`):** evaluates `evaluate_early_stop_eligibility` on every split receipt (`early_stop_eligibility`), supports optional `prior_gap_summary` to automatically disable early stopping for ineligible families, normalizes `early_stop_disabled_families` case-insensitively, and invalidates stale checkpoint entries via `_checkpoint_record_valid` (`L1867-1889`) whenever stopping policy tightens (including `max_turns == 1` flips) or `max_turns` changes.
- Exports `summarize_oracle_grader_gap` and `evaluate_early_stop_eligibility` in `src/mcproof/__init__.py`.

#### 3. `tests/test_pr16_hardening_and_issue12.py`
- Adds 12 test functions covering every new guard across `domain_protocol.py` and `repair_loop.py` (including `mcproof audit-cert` CLI coverage) and all 19 previously untested rule names in `domain_protocol.py`, bringing named-rule coverage in `tests/` to `47/47` (`100%`).

### Verification (In-Repo Commands & Observed Counts)

```bash
# Offline unit, protocol, audit, and repair-loop suite (excluding elan-dependent confinement tests)
PYTHONPATH=src python -B -m pytest tests/ --ignore=tests/test_candidate_confinement.py -p no:cacheprovider
# Observed: 99 passed, 31 skipped (0 failed)

# Optimized-mode (-O) check across all protocol, audit, regex, and Issue #12 test modules
PYTHONPATH=src python -O -B -m pytest \
  tests/test_pr16_hardening_and_issue12.py \
  tests/test_domain_and_repair_loop.py \
  tests/test_audit_rule_coverage.py \
  tests/test_audit_type_confusion.py \
  tests/test_audit_status_fail_closed.py \
  tests/test_neon_audit_regressions.py \
  tests/test_regex_fullmatch.py \
  -p no:cacheprovider
# Observed: 100% pass (0 failed)
```

- Named rule coverage in `src/mcproof/domain_protocol.py`: `47/47` rules asserted in `tests/` (`0` missing).
- Single-guard deletion mutation sweep across all 49 new/hardened guards (`34` in `domain_protocol.py`, `15` in `repair_loop.py`) under `python -O -B`: `49/49` killed (`0` survivors).
- Seeded adversarial fuzz sweep (`5000` inputs across `audit_transition_certificate`, `audit_portfolio_bounds`, and `verify_rational_lp_certificate`): `0` unhandled exceptions.

---

## Part 2: Reply Comment to `@orda-aska` (Review `6011158111`)

Thanks for the thorough review and concrete counterexamples—every one of the 7 items is addressed in `d8e92d84201ae5d840816cbd2733bdb4755b18fa`:

1. **`repair_loop.py` default & dropped passing turn (`L1643`, `L1765-1845`):** Restored `forbid_subtier_early_stop: bool = False` as the backward-compatible default in both `run_repair_item` and `run_repair_split` (`test_standalone_label_free_loop_stagnation_and_checkpoint_pure_stdlib` passes again with `turns_used == 3`). When `forbid_subtier_early_stop=True` or `allow_early_stop=False` blocks early stopping, `run_repair_item` now retains the earliest highest-tier oracle-passing turn (`VERIFIED`/`PROVEN` > subtier > failed, strictly label-free) instead of silently dropping turn 1 in favor of a worse turn 4.
2. **Dual witness keys, blank Unicode, and nested empty containers (`domain_protocol.py:686-713, 906-915, 1116-1147`):** `_citation_text_visible` now filters Unicode invisible/separator/control/nonspacing-mark categories (`Cc`, `Cf`, `Cn`, `Cs`, `Mn`, `Zl`, `Zp`, `Zs`) plus blank-looking fillers (`U+2800`, `U+3164`, `U+FFA0`, `U+115F`, `U+1160`, `U+17B4`, `U+17B5`, `U+180E`, `U+034F`), rejecting standalone variation selectors while preserving NFD accented strings. Added recursive `_witness_value_valid` rejecting empty/nested-empty containers (`[]`, `{}`, `[[]]`, `[{}]`, `[{"a": ""}]`, etc.), and updated `audit_transition_certificate` to validate **every** present key in `("witness", "winning_witness")` for both non-emptiness and `proven_floor` length consistency.
3. **`must_fail_controls` coverage when `control_records` is omitted (`domain_protocol.py:1031-1039`):** Enforced `CERT_A6_CONTROL_COVERAGE_INCOMPLETE` whenever non-empty `must_fail_controls` is present, even when `control_records` is omitted and `require_must_fail_controls=False` (closing both the Python API and `mcproof audit-cert` at `cli.py:363`).
4. **Issue `#12` gap counting, eligibility wiring, and checkpoint invalidation (`repair_loop.py:1867-2112`):**
   - `summarize_oracle_grader_gap` now counts oracle passes and false passes from per-turn `inference_passed`/`eval_passed` whenever `turns` is present (falling back to `inference_certified` for compact receipts without `turns`), so blocked/disabled families report their measured false-pass rate rather than `0` / `UNMEASURED_OR_UNDERPOWERED_ORACLE_GAP`.
   - Wired `evaluate_early_stop_eligibility` directly into `run_repair_split` (returned as `early_stop_eligibility` and optionally consumed pre-run via `prior_gap_summary`).
   - Added `_checkpoint_record_valid` to invalidate stale checkpoint entries whenever `early_stop_disabled_families` or `forbid_subtier_early_stop=True` tightens the stopping policy (including `max_turns == 1` flips) or `max_turns` changes.
5. **In-repo test suite (`tests/test_pr16_hardening_and_issue12.py`):** Added 12 tests covering every new guard plus all 19 previously untested rule names in `domain_protocol.py` (`47/47` named rules in `tests/`, `0` missing; `49/49` single-guard deletions killed with `0` survivors; `99 passed, 31 skipped` in `tests/` excluding elan-dependent confinement tests).
6. **PR description accuracy:** Updated the PR body to state `re.fullmatch` (not `\Z`), remove external non-repo artifact citations, and list only in-repo commands and observed counts.
7. **Portfolio whitespace-padded `epistemic_status` (`domain_protocol.py:633-672`):** Added type validation for non-string `epistemic_status` and `.strip().upper()` normalization before checking `("VERIFIED", "PROVEN")` on unregistered IDs.
