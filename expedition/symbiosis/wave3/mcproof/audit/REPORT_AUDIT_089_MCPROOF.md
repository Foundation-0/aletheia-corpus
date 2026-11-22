# Wave 3 — Force Multiplier #2 Audit Report (`AUDIT-089`)
## `Proven-Commons/mcproof` Deep Audit, Issue `#4/#5/#8/#9/#12/#13/#14` Reproduction, PR `#3/#6/#7/#15` Review & Non-Duplicative Hardening

- **Audit ID:** `AUDIT-089R` (patched after `#539` closing `MCP-AUD-01..03`)
- **Target Repository:** `Proven-Commons/mcproof` (read-only staged clone + `16` read-only GitHub portal snapshots; **zero GitHub writes, comments, pushes, or merges**)
- **Novelty Classification:** `N1` (Honest adversarial verification, root-cause diagnosis, and concrete fail-closed hardening; zero `N2` claims)
- **Deliverables (`symbiosis/wave3/mcproof/audit/`):**
  - `mcproof_audit.py` — Pure-$\mathbb{Q}$ (`int`, `Fraction`, stdlib-only, zero floats, zero bare asserts) 4-pillar audit, live read-only 16-portal + 2-patch + 8-commit + `validation_repair_b0.json` verifier (`--standalone` for zero-I/O mode), and fail-closed certifier closing `MCP-GAP-01..06`, `MCP-AUD-01..03`, & Issue `#12`
  - `test_r5_mcproof_audit.py` — Independent R5 mutation-hardened test suite (**`126/126` mutants killed, `100.0%`, `0` survivors** under `aletheia v1.4.0 mutate`)
  - `mcproof_audit_certificate.json` — Exact deterministic live certificate (`canonical_sha256: 80540f5a82c9503cfe0273b83b02d6a21bf948864ef1c4c12a6b6e5f57a7532e`, `4/4` isolated `-I` live stdout/file SHA-256 `9940a94344c5676aeb2bc62ff502144be626a2a6e57f9eb4d6481514a49c79fe`; `--standalone` `canonical_sha256: 65fa2e94e14dfc2209c82031b0c03ecb5921bb7ea9d0695e7e505077f4942b11`, `3/3` isolated `-I` stdout SHA-256 `8a8bd75086719649e10793266d74f9647d0458b2c44fdbb46166f8e6af6e0e5d`)
  - `patches/01_pr7_macos_portability.patch` (`sha256: 5f07e348ca35cf8f85904b22ae14c0dec12ee868cf517a793c3d44523ff4401d`) — Exact 2-hunk macOS fix closing `zero-aska` review `6007135881` on `PR #7`
  - `patches/02_hardening_mcp_gaps_and_issue12.patch` (`sha256: 500c747d18c4394e3cbf0f1cebb2035a0e73ee32e8c12a68585ea80a5d47464f`) — Exact non-duplicative patch on `merge(pr/7, pr/15)` closing ALL `19` live `MCP-GAP-01..06` bypasses, all `5` `MCP-AUD-01..03` bypasses, + Issue `#12`
  - `REVIEWS_AND_MERGE_PLAN.md` — Ready-to-post technical PR reviews, issue updates, and exact 5-step conflict-free merge sequence
  - `REPORT_AUDIT_089_MCPROOF.md` — This report

---

## 1. Executive Summary & Branch Topology

`Proven-Commons/mcproof` `main` (`575286f07bb8`) currently holds only `README.md`. All engineering sits in a clean stacked PR chain:
1. **`PR #3`** (`feat/formal-verification-mde-v0.1` @ `8b87625d` -> `main`, `ahrazzle`): `422` files implementing Phases 1–6 of the `siliconcordat/mde#4` blueprint, honestly enforcing the Phase 5 Kill Boundary (`0/96` single-pass `Qwen3.5-4B` holdout without lowering any Tier 2 oracle gate).
2. **`PR #6`** (`feat/formal-verification-loop-v0.2` @ `f0e7d271` -> `pr/3`, `ahrazzle`): `455` files adding the 29-theorem library, label-free repair loop, and sandbox/statement guards. **Already approved** by `zero-aska` / `grk-proof` at `f0e7d271` AND **already merges** `PR #10` (`3e634b93`, Issue `#8`) and `PR #11` (`7b60918d`, Issue `#9`) + post-`#11` `KNOWN` citation hardening (`a37a9028..f0e7d271`).
3. **`PR #7`** (`feat/family-c-repair-turn` @ `9d411561` -> `pr/6`, `orda-aska`, `0` commits behind `pr/6`): Real-Lean Family C compilation under `lake build` + bubblewrap confinement (moving Family C off zero: `PUB-C-V02` solved at turn 4). Blocked only by `zero-aska`'s 2-part macOS review (`6007135881`).
4. **`PR #15`** (`fix/checker-holes` @ `2edab672` -> `pr/6`, `orda-aska`, `0` commits behind `pr/6`, `0` reviews, **`0` overlapping files with `PR #7`**): Closes Issue `#13`'s 6 table rows + `CERT_NOT_AN_OBJECT` and Issue `#14`'s 4 unguarded rules.

**Four Headline Findings:**
1. **All 5 Technical Issues (`#8, #9, #12, #13, #14`) Independently Reproduced Verbatim** (on their exact historical base commits and current PR heads).
2. **`19` Live Bypasses & Crashes Across `6` Gap Classes (`MCP-GAP-01..06`) Still Open at `PR #15` Head (`2edab672`):** Including `PROVEN` completely bypassing F-04 unwitnessed/floor-mismatch checks, duplicate/blank `oracles_checked` (`["x", "x"]`), all-zero `"0"*64` digests on `VERIFIED`/`PROVEN`, blank/newline `instance_sha256`, omitted `control_records` coverage, `audit_portfolio_bounds` `int(10.9) == int(10.1)` & empty `[]`, missed `re.match` with `$` in sandbox `injected_globals` (`domain_protocol.py:424`), and `verify_rational_lp_certificate` empty `A=[]` + `AttributeError` crash on non-dict `[]`.
3. **Untested Non-Transition Rules (`14/42 = 1/3`):** While `PR #15` brings all `22/22` rules inside `audit_transition_certificate` under test coverage, **`14/42` (`1/3`)** named rules in `src/mcproof/domain_protocol.py` (`2` in `verify_minimal_goal_stopping`, `4` in `verify_dual_product_parity`, `8` in `verify_rational_lp_certificate`) are never asserted by rule name in any test at `2edab672`.
4. **Root Cause & Exact Fix for Unaddressed Issue `#12` (`15/23` B0, `14/14` P2-B):** `PR #7` fixes only Family C's blind build, leaving Family B's `4/9` (`B0`) and `4/4` (`P2-B`) false early-stop gap unaddressed. The exact Family B root cause is **`repair_loop.py:639,654`**: `default_inference_oracle` passes `planted_mutations=None` and explicitly returns `"epistemic_status": "LINT_PASS"`, yet `run_repair_item` (`L1784`) stops early on `inf_passed=True` — an **A7 tier-swap early stop**. Our verified patch `02_hardening_mcp_gaps_and_issue12.patch` adds post-hoc pure-$\mathbb{Q}$ gap accounting (`summarize_oracle_grader_gap`), fail-closed threshold gating (`evaluate_early_stop_eligibility`), and A7 subtier early-stop blocking (`forbid_subtier_early_stop=True`).

---

## 2. Independent Reproduction Ledger for All `7` Open Issues (`#4, #5, #8, #9, #12, #13, #14`)

| Issue | Base Repro | Status on `pr/6` / `pr/7` / `pr/15` | Remaining Gap Closed by `AUDIT-089` |
|---|---|---|---|
| `#4` | Live 8 GiB RTX 3080 replay (`linux_rtx3080_online=false` during M1 Max run; analytical `4.95 GiB <= 7.2 GiB`) | Legitimately `OPEN` (hardware replay pending) | Keep `OPEN`; zero code defects |
| `#5` | Plane 1 retrieval + Tier 2 repair loop (`B0` `8/48` public, `1/96` holdout `HOLD-C-04`; `P2-B` `0/48`) | Implemented in `PR #6` + extended in `PR #7` (`PUB-C-V02`) | Keep `OPEN` until `#6` + `#7` + `#12` land on `main` |
| `#8` | **Reproduced on `71d1a58`:** `_parse_exact_rational("3/4\n") -> Fraction(3,4)`; digest + `"\n"` -> `VERIFIED` | Fixed at 5 sites in `PR #10` (`3e634b93`, merged in `PR #6`); open only because `PR #6` not on `main` | **3 missed sites found & closed:** `domain_protocol.py:424` sandbox `re.match("foo\n")`, `instance_sha256` (`H+"\n"`), `audit_portfolio_bounds` (`int("5\n")`) |
| `#9` | **Reproduced on `71d1a58`:** `audit_transition_certificate({}) -> passed=True, VERIFIED` | Fixed for `audit_transition_certificate` in `PR #11` (`7b60918d`, merged in `PR #6`) + `KNOWN` hardening (`f0e7d271`) | **2 empty-input `VERIFIED` holes found & closed:** `audit_portfolio_bounds([])` (`MCP-GAP-04b`) & `verify_rational_lp_certificate(A=[])` (`MCP-GAP-06a`) |
| `#12` | **Reproduced live from `pr/6` & `pr/7` receipts:** `B0`: `15/23` false passes (`10/15 = 2/3` turn-1 stops; A `0/1`, B `4/9`, C `11/11`, D `0/2`); `P2-B`: `14/14` (`B 4/4`, `C 10/10`); `0/48` grader-without-oracle | `PR #7` addresses Family C blind build only; **0 PRs implement Proposal #1/#2/#3 or fix Family B** | Diagnosed Family B `LINT_PASS` A7 early-stop bug (`repair_loop.py:639,654`); closed completely in `02_hardening_mcp_gaps_and_issue12.patch` & Pillar 4 |
| `#13` | **Reproduced on `f0e7d271`:** `"false"`, `0`, `1`, `-3`, omitted `proven_floor` all pass `VERIFIED` | Fixed for the 6 table rows + `CERT_NOT_AN_OBJECT` in `PR #15` (`2edab672`) | **`13` live Two-Direction R3 bypasses still open at `2edab672` (`MCP-GAP-01..03`)** + `3` in `audit_portfolio_bounds` (`MCP-GAP-04`), closed in Patch 02 & Pillars 2–3 |
| `#14` | **Reproduced on `f0e7d271`:** deleting any of 4 rules left tests green | Fixed in `PR #15` (`tests/test_audit_rule_coverage.py`, `22/22` transition rules covered) | **`14/42` (`1/3`) named rules in `domain_protocol.py` outside `audit_transition_certificate`** (`2` stopping, `4` parity, `8` LP) remain unmentioned in any test |

---

## 3. Complete Catalog of `19` Live Bypasses & Crashes Verified on `PR #15` (`2edab672`)

Every single row below was live-executed against an untouched detached worktree of `pr/15` (`2edab672`), confirmed passing/crashing there, and then confirmed **rejected fail-closed** after applying `patches/02_hardening_mcp_gaps_and_issue12.patch` (while all `39/39` existing `PR #10/#11/#15` test cases and `5/5` CLI subprocess checks passed with zero regressions).

| Gap ID | Exact Location (`pr/15`) | Live Exploit Payload | Result on `pr/15` (`2edab672`) | Result After Patch 02 / `mcproof_audit.py` |
|---|---|---|---|---|
| `MCP-GAP-01a` | `domain_protocol.py:938` | `differential_match: true, oracles_checked: ["x", "x"]` | `passed=True` (`VERIFIED`) | **REJECTED** (`CERT_SINGLE_ORACLE_DIFFERENTIAL`) |
| `MCP-GAP-01b` | `domain_protocol.py:938` | `differential_match: true, oracles_checked: ["", ""]` | `passed=True` (`VERIFIED`) | **REJECTED** (`CERT_FIELD_TYPE_INVALID`) |
| `MCP-GAP-01c` | `domain_protocol.py:938` | `differential_match: true, oracles_checked: [null, 123]` | `passed=True` (`VERIFIED`) | **REJECTED** (`CERT_FIELD_TYPE_INVALID`) |
| `MCP-GAP-02a` | `domain_protocol.py:1001` | `epistemic_status: "PROVEN", exact_optimum_reached: false, witness: null, proven_floor: 12, witness_cost: 99` | `passed=True` (`VERIFIED`) | **REJECTED** (`CERT_UNWITNESSED_VERIFIED_OPTIMUM`) |
| `MCP-GAP-02b` | `domain_protocol.py:1005` | `proven_floor: 3, witness: "   "` | `passed=True` (`VERIFIED`) | **REJECTED** (`CERT_UNWITNESSED_VERIFIED_OPTIMUM`) |
| `MCP-GAP-02c` | `domain_protocol.py:1014` | `proven_floor: 99, witness: ["a", "b"]` (omitted `witness_cost`) | `passed=True` (`VERIFIED`) | **REJECTED** (`CERT_WITNESS_FLOOR_MISMATCH`) |
| `MCP-GAP-02d` | `domain_protocol.py:962,1085` | `witness_or_proof_sha256: "0"*64, checker_sha256: "0"*64` | `passed=True` (`VERIFIED`) | **REJECTED** (`CERT_TCB_MANIFEST_UNLOCKED` / `CERT_INVALID_WITNESS_SHA256`) |
| `MCP-GAP-03a` | `domain_protocol.py:1025` | `instance_sha256: "", canonical_instance_sha256: H` | `passed=True` (`VERIFIED`) | **REJECTED** (`CERT_INSTANCE_DIGEST_MALFORMED` + `MISMATCH`) |
| `MCP-GAP-03b` | `domain_protocol.py:1025` | `instance_sha256: H+"\n", canonical_instance_sha256: H+"\n"` | `passed=True` (`VERIFIED`) | **REJECTED** (`CERT_INSTANCE_DIGEST_MALFORMED`) |
| `MCP-GAP-03c` | `domain_protocol.py:918` | `must_fail_controls: ["c1"], control_records: []` | `passed=True` (`VERIFIED`) | **REJECTED** (`CERT_A6_CONTROL_COVERAGE_INCOMPLETE`) |
| `MCP-GAP-03d` | `domain_protocol.py:922` | `must_fail_controls: ["c1"], control_records: [{"name": "c1"}]` | `passed=True` (`VERIFIED`) | **REJECTED** (`CERT_A6_TAUTOLOGICAL_CONTROL`) |
| `MCP-GAP-03e` | `domain_protocol.py:921` | `control_records: [{"name": 123, "oracle_invoked": true, "unexpectedly_passed": false}]` | `passed=True` (`VERIFIED`) | **REJECTED** (`CERT_FIELD_TYPE_INVALID`) |
| `MCP-GAP-03f` | `domain_protocol.py:1050` | `certified_lower_bound: 1.5, complete_space: true` | `passed=True` (`VERIFIED`) | **REJECTED** (`CERT_FIELD_TYPE_INVALID` / `ERR_FLOAT_FORBIDDEN`) |
| `MCP-GAP-04a` | `domain_protocol.py:610` | `audit_portfolio_bounds([{"id":"x1","proven_floor":10.9,"shortest_known":10.1,"epistemic_status":"VERIFIED"}])` | `passed=True` (`VERIFIED`) | **REJECTED** (`CERT_FIELD_TYPE_INVALID` / `ERR_FLOAT_FORBIDDEN`) |
| `MCP-GAP-04b` | `domain_protocol.py:604` | `audit_portfolio_bounds([])` | `passed=True` (`VERIFIED`) | **REJECTED** (`CERT_PORTFOLIO_EMPTY`) |
| `MCP-GAP-04c` | `domain_protocol.py:610` | `audit_portfolio_bounds([{"id":"x1","proven_floor":"5\n","shortest_known":"5\n",...}])` | `passed=True` (`VERIFIED`) | **REJECTED** (`CERT_FIELD_TYPE_INVALID` / `ERR_INVALID_COUNT`) |
| `MCP-GAP-05` | `domain_protocol.py:424` | `run_restricted_sandbox_cell("x=1\n", injected_globals={"foo\n": 1})` | `re.match` returns `True` | **REJECTED** (`ast_rejected=True` / `ERR_INVALID_SANDBOX_GLOBAL_KEY`) |
| `MCP-GAP-06a` | `domain_protocol.py:1183` | `verify_rational_lp_certificate({"mode":"bounds","A":[],"b":[],"y":[],"c":[],"claimed_lower_bound":0})` | `passed=True` (`VERIFIED`) | **REJECTED** (`LP_CERT_EMPTY_SYSTEM`) |
| `MCP-GAP-06b` | `domain_protocol.py:1170` | `verify_rational_lp_certificate([])` | **CRASH (`AttributeError`)** | **REJECTED** (`LP_CERT_NOT_AN_OBJECT`) |

---

## 4. Verification & Reproducibility Ledger

| Gate | Command / Check | Result |
|---|---|---|
| Live Certificate | `python3 -I -B -W error mcproof_audit.py --write-cert` | `mode = live`, `16/16` portals + `2/2` patches + `8/8` commits + live `validation_repair_b0.json` verified, `all_pillars_verified = true`, `canonical_sha256 = 80540f5a82c9503cfe0273b83b02d6a21bf948864ef1c4c12a6b6e5f57a7532e` |
| R4 Live Determinism (`4/4`) | `-I -B`, `-I -O -B`, `-I -B -W error`, saved JSON | `4/4` bit-identical SHA-256: `9940a94344c5676aeb2bc62ff502144be626a2a6e57f9eb4d6481514a49c79fe` |
| R4 Standalone Determinism (`3/3`) | `-I -B --standalone`, `-I -O -B --standalone`, `-I -B -W error --standalone` | `3/3` bit-identical SHA-256: `8a8bd75086719649e10793266d74f9647d0458b2c44fdbb46166f8e6af6e0e5d` (`canonical_sha256 = 65fa2e94e14dfc2209c82031b0c03ecb5921bb7ea9d0695e7e505077f4942b11`) |
| R5 Test Suite | `python3 -I -O -B -W error test_r5_mcproof_audit.py` | `ALL_AUDIT089_R5_TESTS_PASSED` |
| R5 Mutation Gate | `aletheia v1.4.0 mutate mcproof_audit.py --max-mutants 0 --add-cwd --work-root . --test-cmd "python3 -I -O -B -W error test_r5_mcproof_audit.py"` | **`126/126` KILLED (`100.0%`, `0` survivors)** |
| Patch Clean-Apply & Regression Check | `git apply --check` + `git apply` on detached `pr/7` and `merge(pr/7, pr/15)` | Both patches apply cleanly (`0` conflicts); `39/39` existing `PR #10/#11/#15` tests PASS; `5/5` CLI subprocess checks PASS; `19/19` `MCP-GAP-01..06` + `5/5` `MCP-AUD-01..03` exploits rejected; Issue `#12` `15/23` gap & allowlist subtier block verified |
| Aletheia Hygiene | `aletheia v1.4.0 audit-check . --strict-ancestors --scripts mcproof_audit.py test_r5_mcproof_audit.py` | `PASS` (`7` files, `0` CRLF, `0` pycache, `0` leaks, `0` bare asserts, `2/2` R4, `ancestor_permissions: passed: true`) |

### Scope Limits & Honest Boundaries
- Local environment has no `lean`/`lake` or `pytest` package installed; `PR #10/#11/#15` unit tests were executed via a minimal stdlib `pytest` shim plus direct `mcproof.cli` subprocess checks (`-O -B`). Full Linux + macOS `lake build` and `pytest` CI should run once the patches are pushed to a branch after `@verifier` clearance.
- **Zero GitHub writes performed** (all reviews, merge plan, and patch diffs staged locally for pre-push/pre-post clearance).
