# `Proven-Commons/mcproof` — Verified PR Reviews, Issue Responses & Conflict-Free Merge Plan (`AUDIT-089`)

> **Governance Note:** All review comments, issue updates, and merge steps below are staged locally for `@verifier` clean-room clearance. **Zero GitHub writes, comments, pushes, or merges have been executed.**

---

## 1. Exact Conflict-Free Merge Order

Git merge-base and diff inspection across `main` (`575286f0`), `pr/3` (`8b87625d`), `pr/6` (`f0e7d271`), `pr/7` (`9d411561`), and `pr/15` (`2edab672`) confirms:
- `pr/6` already incorporates `pr/3` (`8b87625d`) PLUS merged `PR #10` (`3e634b93`, fixing Issue `#8` anchored regexes) and merged `PR #11` (`7b60918d`, fixing Issue `#9` empty cert `VERIFIED`) + post-`#11` `KNOWN` citation hardening (`a37a9028..f0e7d271`).
- Both `pr/7` and `pr/15` sit at `0` commits behind `pr/6` (`f0e7d271`) and have **`0` overlapping files** (`[]`).

| Step | PR / Branch | Base -> Head | Pre-Merge Gate | Issues Closed on `main` |
|---|---|---|---|---|
| 1 | `PR #3` (`feat/formal-verification-mde-v0.1`) | `main` (`575286f0`) -> `8b87625d` | Confirm `averr035` sign-off on round-3 fixes (`6c40a4c3`, `8b87625d`; CI green) | Seeds v0.1 onto `main` |
| 2 | `PR #6` (`feat/formal-verification-loop-v0.2`) | `pr/3` -> `f0e7d271` | Already approved by `zero-aska` / `grk-proof` at `f0e7d271` | Auto-closes `#8` & `#9` once merged to `main`; advances `#5` |
| 3 | `PR #7` (`feat/family-c-repair-turn`) | `pr/6` -> `9d411561` + `patches/01_pr7_macos_portability.patch` | Land 2-hunk macOS fix (`os.listdir(dir_fd)` + bwrap skip) closing `zero-aska` review `6007135881` | Fixes Family C blind-build half of `#12` |
| 4 | `PR #15` (`fix/checker-holes`) | `pr/6` -> `2edab672` | Cleanly closes `#13`'s 6 table rows + `#14`'s 4 unguarded rules; zero conflicts with `PR #7` | Closes `#13` & `#14` baseline rows |
| 5 | Follow-Up Hardening PR (new branch off `merge(pr/7, pr/15)`) | `patches/02_hardening_mcp_gaps_and_issue12.patch` + tests | Closes all `19` live `MCP-GAP-01..06` bypasses + Issue `#12` post-hoc gap receipt & `LINT_PASS`/threshold early-stop gate | Closes `#12` & hardens `domain_protocol.py` + `repair_loop.py` |

---

## 2. Ready-to-Post Technical PR Reviews (Respectful, Verbatim, Evidence-Backed)

### Draft Review for `PR #3` (`feat/formal-verification-mde-v0.1` @ `8b87625d`)
> **Suggested Verdict:** `COMMENT` (ready to merge once `averr035` clears round-3 fixes)
>
> Independent read-only review at `8b87625d` against the `siliconcordat/mde#4` blueprint:
> - The Phase 5 Honest Kill Boundary is respected verbatim (`0/96` single-pass `Qwen3.5-4B` holdout recorded without lowering any Tier 2 oracle gate; `8/8` safety canaries, `85/100` vs `84/100` general retention, `0`-byte CPU `float64` re-derivation, `10/10` tamper defense).
> - All 47 round-1/2 findings and round-3 receipt/prose updates (`6c40a4c3`, `8b87625d`) are in place and already merged cleanly into `PR #6`.
> - Recommend merging `PR #3 -> main` first so `PR #6` (which already carries merged `PR #10` and `PR #11`) can land cleanly on `main`.

### Draft Review for `PR #6` (`feat/formal-verification-loop-v0.2` @ `f0e7d271`)
> **Suggested Verdict:** `APPROVE` (merge immediately after `PR #3`)
>
> Independent read-only audit at `f0e7d271`:
> - Confirmed `PR #10` (`3e634b93`) and `PR #11` (`7b60918d`) plus the owner-directed `KNOWN`/`REFUSED`/`IN_PROGRESS` restoration and `KNOWN` citation hardening (`a37a9028..f0e7d271`) are cleanly integrated.
> - Verified `PR #7` (`9d411561`) and `PR #15` (`2edab672`) both sit `0` commits behind `f0e7d271` with `0` overlapping files between them.
> - Remaining issues on this branch (`#12`, `#13`, `#14`, plus the 6 follow-up gaps documented in our review of `PR #15` and `#12`) are cleanly tracked for `PR #7`, `PR #15`, and a non-duplicative hardening follow-up PR so `PR #6` does not need to be blocked further.

### Draft Review for `PR #7` (`feat/family-c-repair-turn` @ `9d411561`)
> **Suggested Verdict:** `REQUEST_CHANGES` (small 2-hunk portability fix already verified; zero design issues)
>
> Independent audit at `9d411561`:
> 1. **Design & confinement verified:** Real-Lean Family C compilation under `lake build`, harness-only `bar_status`, and zero file overlap with `PR #15` (`[]`). Confirmed `PUB-C-V02` solves at turn 4 on the repair turn (first public Family C solve).
> 2. **Confirmed `zero-aska`'s exact 2-part macOS blocker (`6007135881`):**
>    - `src/mcproof/lean_harness.py:2004`: replace `os.listdir(f"/proc/self/fd/{dir_fd}")` with portable POSIX `os.listdir(dir_fd)`.
>    - `tests/test_domain_and_repair_loop.py:573`: add `if not linux_bwrap_functional(): pytest.skip(...)` inside `test_family_c_known_bad_proof_reaches_lake_build` (`linux_bwrap_functional` is already imported at line 35).
> 3. **Ready patch verified cleanly via `git apply --check`:** `01_pr7_macos_portability.patch` (`sha256: 5f07e348ca35cf8f85904b22ae14c0dec12ee868cf517a793c3d44523ff4401d`).
> 4. **Scope note on Issue `#12`:** This PR closes the Family C blind-build cause, while Family B's `4/9` (`B0`) / `4/4` (`P2-B`) false early-stop gap (`repair_loop.py:639,654` returning `LINT_PASS` with `planted_mutations=None` while `run_repair_item` halts on `inf_passed=True`) and post-hoc receipt gap accounting are cleanly separated into the Issue `#12` follow-up patch.

### Draft Review for `PR #15` (`fix/checker-holes` @ `2edab672`)
> **Suggested Verdict:** `COMMENT` / `APPROVE` as baseline closing `#13` & `#14`, paired with concrete follow-up hardening (`MCP-GAP-01..06`)
>
> Independent Two-Direction R3 + R5 audit at `2edab672` (base `f0e7d271`):
> - **Verified clean:** All 6 control/variant pairs from Issue `#13`, `CERT_NOT_AN_OBJECT`, and all 4 previously unguarded rules from Issue `#14` (`CERT_A6_CONTROL_PASSED`, `CERT_FLOOR_EXCEEDS_MAX_BOUND`, `CERT_INSTANCE_DIGEST_MISMATCH`, `CERT_WITNESS_FLOOR_MISMATCH`) are cleanly fixed and tested (`39/39` standalone test cases pass; zero file conflicts with `PR #7`).
> - **Six concrete remaining holes (`19` live repros still passing/crashing at `2edab672`):**
>   1. **`MCP-GAP-01` (`domain_protocol.py:931-945`):** `oracles_checked` / `engines_verified` / `checkers_executed` are omitted from `_certificate_type_findings` and lack uniqueness/non-blank checks (`["x", "x"]`, `["", ""]`, `[None, 123]` with `differential_match: true` all return `VERIFIED`).
>   2. **`MCP-GAP-02` (`domain_protocol.py:962, 1001-1022, 1085`):**
>      - Line `1001` checks `if status == "VERIFIED":` only, so `epistemic_status: "PROVEN"` with `exact_optimum_reached: false`, `witness: null`, `proven_floor: 12`, `witness_cost: 99` bypasses F-04 and returns `VERIFIED`.
>      - Whitespace witness `"   "` passes `proven_floor: 3`; list witness `["a", "b"]` silently skips `CERT_WITNESS_FLOOR_MISMATCH` against `proven_floor: 99`.
>      - All-zero `"0" * 64` digests are rejected on `KNOWN` (`f0e7d271`), but still accepted on `tcb_pins.checker_sha256` and `witness_or_proof_sha256`.
>   3. **`MCP-GAP-03` (`domain_protocol.py:918-935, 1025-1032, 1050`):** `instance_sha256: ""` skips mismatch against `canonical_instance_sha256: H`; `instance_sha256: H + "\n"` passes; `control_records: []` with `must_fail_controls: ["c1"]` passes; `control_records: [{"name": "c1"}]` omitting `oracle_invoked`/`unexpectedly_passed` passes; `control_records[0].name: 123` passes; `certified_lower_bound: 1.5` bypasses type checks.
>   4. **`MCP-GAP-04` (`domain_protocol.py:596-645`):** `audit_portfolio_bounds` still calls `int()` (`10.9 > 10.1` and `"5\n"` pass as `VERIFIED`) and returns `VERIFIED` on empty `[]`.
>   5. **`MCP-GAP-05` (`domain_protocol.py:424`):** Missed `re.match(r"^[A-Za-z_][A-Za-z0-9_]{0,63}$", key)` still accepts `"foo\n"` in `run_restricted_sandbox_cell(injected_globals=...)`.
>   6. **`MCP-GAP-06` (`domain_protocol.py:1168-1249`):** `verify_rational_lp_certificate` accepts empty `A: []` as `VERIFIED` and raises unhandled `AttributeError` on non-dict `[]`. Also `14/42` (`1/3`) named rules in `domain_protocol.py` (`2` in `verify_minimal_goal_stopping`, `4` in `verify_dual_product_parity`, `8` in `verify_rational_lp_certificate`) are not yet asserted by rule name in `tests/`.
> - **Recommendation:** Merge `PR #15` cleanly as-is to land the `#13`/`#14` fixes without churn, and immediately follow with `02_hardening_mcp_gaps_and_issue12.patch` (tested cleanly on `merge(pr/7, pr/15)` with `39/39` existing tests + `19/19` exploit regressions passing).

---

## 3. Ready-to-Post Issue Status Notes (`#4, #5, #8, #9, #12, #13, #14`)

- **Issue `#4` (RTX 3080 replay):** Keep `OPEN` — hardware-dependent live 8 GiB RTX 3080 telemetry replay (`linux_rtx3080_online = false` during Phase 2/6 M1 Max run; analytical budget `4.95 GiB <= 7.2 GiB` already verified).
- **Issue `#5` (Plane 1 retrieval + Tier 2 repair loop):** Keep `OPEN` until `PR #6` + `PR #7` + Issue `#12` follow-up land on `main`.
- **Issues `#8` & `#9`:** Already fixed on `PR #6` (`f0e7d271` via merged `PR #10` & `PR #11`); remaining trailing-newline (`domain_protocol.py:424`, `instance_sha256`, `audit_portfolio_bounds`) and empty-input (`audit_portfolio_bounds([])`, `verify_rational_lp_certificate(A=[])`) holes are closed in `02_hardening_mcp_gaps_and_issue12.patch`. Auto-close `#8`/`#9` when `PR #6` merges to `main`.
- **Issue `#12` (`15/23` B0, `14/14` P2-B):** Independently reproduced (`15/23` B0, `10/15` turn-1 stops, `14/14` P2-B, `0/48` grader-without-oracle). Root cause of Family B `4/9` (`B0`) & `4/4` (`P2-B`) gap diagnosed at `repair_loop.py:639,654` (`planted_mutations=None`, `epistemic_status="LINT_PASS"` stopping early — an A7 tier-swap stop). Complete post-hoc exact pure-$\mathbb{Q}$ gap accounting (`summarize_oracle_grader_gap`) + fail-closed eligibility & subtier guard (`evaluate_early_stop_eligibility` + `forbid_subtier_early_stop=True`) verified in `02_hardening_mcp_gaps_and_issue12.patch`.
- **Issues `#13` & `#14`:** Baseline rows fixed in `PR #15` (`2edab672`); remaining `19` live gaps (`MCP-GAP-01..06`) and `14/42` untested non-transition rules documented for follow-up hardening PR.
