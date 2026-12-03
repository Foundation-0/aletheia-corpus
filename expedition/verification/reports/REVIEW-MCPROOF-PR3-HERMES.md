# External Independent Adversarial PR Verification Report: `Proven-Commons/mcproof` (`PR #3`, `HEAD 116789cc`)

- **Report ID:** `REVIEW-MCPROOF-PR3-HERMES`
- **Date (UTC):** `2026-11-25T10:00Z`
- **Reviewer Provenance:** Nous **Hermes Agent** (`hermes v0.23.4`, `--oneshot -Q --run-budget 240 -t file,terminal --ignore-rules`, strictly read-only, zero model/harness identity in prompt)
- **Target Repo & Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/mcproof-pr3-r12-hardening` (`HEAD 116789ccae4166f76ec61341ad13a03a8f9f55da` vs `origin/feat/formal-verification-mde-v0.1`, `5 files, +819/-76`)
- **Cross-Family Companion Review:** `REVIEW-MCPROOF-PR3-CLAUDE.md` (`APPROVE`) -> **DUAL CROSS-FAMILY `APPROVE`**
- **Verdict:** **`APPROVE`** (All 11 prior triage items `P0-1..P0-6` + `X-1..X-5` AND `#2649` `Char := '"'` `soko` handoff verified closed live; `9/9 OK ×3` `-I` modes; `0` bare `assert`s; `git status` clean)
- **Repo Hygiene Post-Run:** `git status --porcelain` empty, scratch probe deleted from `~/.hermes/cache/scratch`

---

VERDICT: APPROVE

Scope confirmed: HEAD 116789ccae4166f76ec61341ad13a03a8f9f55da; diff vs origin/feat/formal-verification-mde-v0.1 is exactly 5 files, +819/-76 (git show --stat; git diff --stat).

LIVE RECEIPTS (PYTHONDONTWRITEBYTECODE=1, CUDA_VISIBLE_DEVICES="")
- python3 -I -B tests/test_pr3_r12_hardening.py → Ran 9 tests, OK (0.033s)
- python3 -I -O -B … → Ran 9 tests, OK (0.084s)
- python3 -I -B -W error … → Ran 9 tests, OK (0.097s)
- git status --porcelain → empty before and after all work; no repo files written; scratch probe deleted from ~/.hermes/cache/scratch
- No 500s live-Lean pytest integration tests were run.

CLOSURE OF ALL 11 ITEMS + CHAR-LITERAL FIX

P0-1 canonical JSON: lineage.py:67-73 — canonical_json_bytes uses allow_nan=False at line 73. Live probe: NaN → ValueError.

P0-2 downstream hash/payload paths all route through it:
- lineage.py:103 compute_zone_manifest_id (also aligns canonical ensure_ascii/sort_keys; test T1 at tests:45-56 confirms existing zone digest unchanged)
- repair_loop.py:35 import, 339/349 compute_failure_signature, 780/783 _post_json, 1964 JSONL checkpoints
- tests:58-143 cover NaN rejection, signature determinism, POST abort-before-urlopen, byte-exact checkpoint line and NaN checkpoint failure

P0-3 sandbox env: lean_harness.py:188-210 — caller_env explicitly ignored at 194; LEAN_PATH only added from harness_lean_path at 208-209; used at 232 and re-applied under env -i / bwrap --clearenv at 243, 281-283. Live probe: caller LEAN_PATH → None; explicit → /trusted.

X-1 env scrub: lean_harness.py:1425-1437 (11 vars), 1440-1444 (_lean_env pops all 11); live probe count = 11. linux_bwrap_functional at 315-350 uses dict(os.environ) at 332 only — zero os.environ assignments/pop/update anywhere in the file (grep = 0). Probe stdout marker now required at 349.

P0-4 soko load cleanup: lean_harness.py:438-450 — exec_module wrapped at 445-449, sys.modules.pop at 448, RuntimeError re-raise; test at tests:280-288 proves cleanup.

X-5 soko report schema: lean_harness.py:1354-1381 — handoff text sanitized at 1354; Mapping check 1356, findings-list check 1358-1360, ok/passed bool at 1361-1368, finding_count consistency 1369-1372, contradiction/fail-open checks 1373-1376, per-finding mapping check 1379-1381. Matches the real auditor schema at [REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/soko/soko_mcp/lean4_auditor.py:137-141 (ok, finding_count, findings). Tests at tests:257-278 cover 8 malformed reports.

P0-5 static rules: lean_harness.py:63-87 — init/builtin_init at 64-67, FORBIDDEN_EXPORT_ATTR 68-72, FORBIDDEN_DBG 73-77, FORBIDDEN_PANIC 78-82, #guard/#guard_msgs in FORBIDDEN_EVAL_COMMAND 83-87. COMPILE_BLOCKING_LINT_RULES at 93-103 includes all five; comparator token coverage extended (finding_blocks_comparator / _LAKE_COMMAND_RE near 1961-1983). Tests at tests:149-199 cover 14 positive cases + 2 clean controls and assert set membership.

X-4 + Char-literal soko fix: lean_harness.py:585-656 — blank_chars parameter at 585; raw strings 526-553/617-619; char literals 556-582/628-637 (replaced with 'c', newlines preserved); guillemet identifiers 620-627 with _lean_ident_end 496-513; identifier primes preserved by _is_lean_id_rest at 483-489. Soko handoff at 1354 uses blank_chars=True. Live probe confirmed: `def c : Char := '"' … def «"» …` sanitizes to `def c : Char := 'c' … def «_» …` with import Mathlib visible, and `x'` survives intact. Tests at tests:201-255 assert needle visibility and even quote count for six lexer bypass cases.

P0-6 short-name hijack: lean_harness.py:1122 uses only `env.find? fullN`; grep for `find? shortN` returns nothing. Test at tests:368-403 inspects the generated driver and asserts MISSING_PROMPT_THEOREM_NAME.

X-3 symlink confinement: lean_harness.py:1537-1549 (_checked_project_dir: abspath + lstat of every component before any resolve; raises on S_ISLNK), 1552-1575 (_read_toolchain_nofollow: O_DIRECTORY|O_NOFOLLOW dir fd, O_NOFOLLOW file, fstat S_ISREG). Used at 1595 and 2383-2387; tests at tests:473-511 cover symlinked root, parent, .lake, and toolchain.

X-2 rational DoS: domain_protocol.py:1288 MAX_DUAL_OBJECTIVE_BITS=850; 1297-1310 pre-int() digit bounds at 1299, 1304, 1307 before int() at 1306/1309; 1425-1434 caps dual_objective at "<capped>" when numerator/denominator bit length exceeds 850. Test at tests:517-562 disables Python's own int-str limit, then proves 5000-digit tokens are rejected pre-int and the 10-denominator case is capped.

Zero bare asserts: grep count = 0 in tests/test_pr3_r12_hardening.py (all checks use unittest self.assert*, which is why -O passes identically).

NON-BLOCKING OBSERVATIONS
- Remaining json.dumps at repair_loop.py:1324, 1491, 1500, 1501, 1540, 1541 are local artifact/report writers (comparator manifest, fixture mirror, feed/chart data), not untrusted-result hash inputs or HTTP payloads; they are outside the enumerated closures.
- Test T8 temporarily sets sys.set_int_max_str_digits(0) at tests:520 but restores it in finally at 535-536.

No blocking defects found; the requested fail-closed closure is complete and verified by live execution.
