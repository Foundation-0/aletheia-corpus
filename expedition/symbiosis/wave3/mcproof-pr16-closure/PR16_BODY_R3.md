### Summary

Hardens fail-closed certificate, portfolio, LP, and sandbox validation in `src/mcproof/domain_protocol.py`, adds opt-in Issue `#12` post-hoc oracle-vs-grader gap accounting and subtier early-stop gating in `src/mcproof/repair_loop.py` (keeping `forbid_subtier_early_stop: bool = False` as the backward-compatible default while Issue `#12` remains labelled `needs decision`), and adds a dedicated offline, `-O`-safe regression and boundary test suite in `tests/test_pr16_hardening_and_issue12.py`.

### Changes

#### 1. `src/mcproof/domain_protocol.py`
- **Sandbox `injected_globals` key validation (`L427-440`):** sorts keys with `key=repr` (so mixed non-string/string keys fail closed without raising `TypeError`) and validates keys with `re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]{0,63}", key)`.
- **Portfolio bounds (`audit_portfolio_bounds`, `L605-683`):** fails closed on empty/non-sequence inputs (`CERT_PORTFOLIO_EMPTY`), non-mapping rows, non-count bounds, non-string `epistemic_status`, all three strict bound inversions (`proven_floor > shortest_known`, `shortest_known > live_record`, and `proven_floor > live_record`, while accepting equality), and whitespace-padded `epistemic_status` (`raw_row_status.strip().upper() in ("VERIFIED", "PROVEN")`) on unregistered IDs.
- **Unicode visibility & recursive witness validation (`_citation_text_visible`, `_witness_value_valid`, `L686-714`):** filters Unicode invisible/separator/control/nonspacing-mark categories (`Cc`, `Cf`, `Cn`, `Cs`, `Mn`, `Zl`, `Zp`, `Zs`) plus blank-looking filler codepoints (`U+2800`, `U+3164`, `U+FFA0`, `U+115F`, `U+1160`, `U+17B4`, `U+17B5`, `U+180E`, `U+034F`), and recursively rejects `None`, `bool`, `float`, blank strings, empty/nested-empty containers, non-string mapping keys, and over-deep structures (`depth > 16`).
- **Dual witness keys & explicit cost checks (`audit_transition_certificate`, `L1115-1150`):** validates **all** present keys in `("witness", "winning_witness")` for both `VERIFIED` and `PROVEN` certificates and checks explicit `witness_cost` (or witness length when `witness_cost` is omitted) against `proven_floor`.
- **`must_fail_controls` (`A6`) coverage (`L985-1040`):** enforces non-blank visible control names with `.strip()` normalization across both `must_fail_controls` and `control_records`, handles non-list `control_records` cleanly without `TypeError`, rejects records omitting `oracle_invoked` or `unexpectedly_passed`, and enforces `CERT_A6_CONTROL_COVERAGE_INCOMPLETE` whenever non-empty `must_fail_controls` is declared—including when `control_records` is omitted entirely.
- **Differential engines (`F-01`), TCB pins (`F-03`), instance digests, and `F-08`:** validates every present engine list in `("oracles_checked", "engines_verified", "checkers_executed")` (rejecting non-string entries and whitespace-duplicate engine names), requires at least one valid non-zero lowercase 64-hex key in `tcb_pins` (`checker_sha256`, `checker_auditor_py_sha256`), validates `witness_or_proof_sha256`, `instance_sha256`, and `canonical_instance_sha256` types and non-zero 64-hex format, and validates `certified_lower_bound`.
- **Exact rational LP certifier (`verify_rational_lp_certificate`, `L1306-1420`):** fails closed on non-object inputs (`LP_CERT_NOT_AN_OBJECT`), non-string `mode`, non-list `A`/`b`/`y`/`c` (rejecting string iterables such as `"1"`) or non-list rows of `A` (`LP_CERT_MALFORMED`), and empty systems (`LP_CERT_EMPTY_SYSTEM`).

#### 2. `src/mcproof/repair_loop.py` & `src/mcproof/__init__.py`
- **Backward-compatible default & label-free best-turn retention (`run_repair_item`):** keeps `forbid_subtier_early_stop: bool = False` as the default so existing callers and custom oracles retain their contract; when opt-in `forbid_subtier_early_stop=True` or `allow_early_stop=False` blocks early stopping, retains the earliest highest-tier oracle-passing turn (`VERIFIED`/`PROVEN` > subtier > failed, using only label-free inference signals).
- **Per-turn oracle-vs-grader gap accounting (`summarize_oracle_grader_gap`):** counts oracle passes from per-turn `inference_passed` whenever turn records exist (falling back to `inference_certified` for compact receipts without `turns`).
- **Eligibility gate & checkpoint invalidation (`run_repair_split`, `_checkpoint_record_valid`):** evaluates `evaluate_early_stop_eligibility` on every split receipt, supports optional `prior_gap_summary`, normalizes `early_stop_disabled_families` case-insensitively, and invalidates stale checkpoint entries whenever stopping policy tightens (including `max_turns == 1` flips) or `max_turns` changes.
- Exports `summarize_oracle_grader_gap` and `evaluate_early_stop_eligibility` in `src/mcproof/__init__.py`.

#### 3. `tests/test_pr16_hardening_and_issue12.py`
- Adds `32` offline (`tiktoken`-free, `-O`-safe via `helpers.py` checks rather than bare `assert`s) unit tests covering:
  - Every new guard across `domain_protocol.py` and `repair_loop.py` (including `mcproof audit-cert` CLI coverage),
  - All `47/47` named rule identifiers emitted in `src/mcproof/domain_protocol.py` (`0` untested rules in `tests/`),
  - All `20` accept/reject boundary cases from Review `6012069978` (`test_review_6012069978_01_...` through `test_review_6012069978_20_...`).

### Verification (Directly Reproducible In-Repo Commands & Observed Counts)

```bash
# 1. Offline suite excluding elan/Lean4-dependent confinement tests (-I -B and -I -O -B)
PYTHONPATH=src python -I -B -m pytest tests/ --ignore=tests/test_candidate_confinement.py -p no:cacheprovider
# Observed: 119 passed, 31 skipped (0 failed)

PYTHONPATH=src python -I -O -B -m pytest tests/ --ignore=tests/test_candidate_confinement.py -p no:cacheprovider
# Observed: 119 passed, 31 skipped (0 failed)

# 2. Dedicated PR #16 & Issue #12 offline suite (-I -O -B)
PYTHONPATH=src python -I -O -B -m pytest tests/test_pr16_hardening_and_issue12.py -p no:cacheprovider
# Observed: 32 passed (0 skipped, 0 failed)

# 3. Protocol, audit, regex, and repair-loop modules (-I -O -B)
PYTHONPATH=src python -I -O -B -m pytest \
  tests/test_pr16_hardening_and_issue12.py \
  tests/test_domain_and_repair_loop.py \
  tests/test_audit_rule_coverage.py \
  tests/test_audit_type_confusion.py \
  tests/test_audit_status_fail_closed.py \
  tests/test_neon_audit_regressions.py \
  tests/test_regex_fullmatch.py \
  -p no:cacheprovider
# Observed: 101 passed, 13 skipped (0 failed)

# 4. Named rule coverage check across src/mcproof/domain_protocol.py
python -I -B -c 'import re; from pathlib import Path; src = Path("src/mcproof/domain_protocol.py").read_text(); rules = sorted(set(re.findall(r"\"rule\":\s*\"([A-Z0-9_]+)\"", src))); tests = "\n".join(p.read_text() for p in Path("tests").glob("test_*.py")); missing = [r for r in rules if r not in tests]; print(f"{len(rules)-len(missing)}/{len(rules)} missing={missing}")'
# Observed: 47/47 missing=[]
```
