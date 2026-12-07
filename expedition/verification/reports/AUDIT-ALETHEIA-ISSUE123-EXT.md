# External & Deterministic Audit — `Foundation-0/aletheia#123`

- **Target:** `Foundation-0/aletheia#123` (`fix/issue-123-s121-s127-followups`, `isPrivate == false`)
- **Commit Reviewed:** `335f07ce1e51270f3d34f7e57d8c718b33a750f0`
- **Auditor Provenance:** External deterministic suite (`3× -I` parity, `aletheia` audit-check / mutate) + external reviews (`claude 2.1.332` `sonnet`, `vibe 3.1.4` `deepseek-v4-1-flash-1017`) + live CLI reproduction
- **Verdict:** **`NEEDS-FIX`**

---

## 1. 4-File Delta SHA-256 Manifest

| File | SHA-256 |
|---|---|
| `studies/tracks_s121_s124_s127/README.md` | `5e26852faef45ed1aed4daa87c1d1f6025b3caf8437c00b876ba7625f515756b` |
| `studies/tracks_s121_s124_s127/track_s121_loopcd_platosphere/mlos_zone_b_w11_loopcd_platosphere.json` | `3ee24c5ae3f2bca8083bd9abb2946c9667275ac12ec667e83877d780a0f318bb` |
| `studies/tracks_s121_s124_s127/track_s121_loopcd_platosphere/run_w11_live_loopcd_platosphere.py` | `e8e275d406813b7355c488bb1617bfe136e60b37fee3b54f70f620d074895f51` |
| `studies/tracks_s121_s124_s127/track_s121_loopcd_platosphere/test_w11_live_loopcd_platosphere_r5.py` | `d48784f3fdb8e1b8015e09aec5036311b19fc8570fdbf51600250edbc94863a3` |

---

## 2. Deterministic Baseline (`PASS` on Existing Smoke Checks)

- **Mergeability:** `git merge-tree --write-tree RC=0` vs `origin/main`.
- **Isolated `3× -I` Parity:** `run_w11_live_loopcd_platosphere.py --check-zone-b` (`-I -B`, `-I -O -B`, `-I -B -W error`) emits identical output (`receipt_sha256=7f31de378b1b067c1edce9f5cc12400b1649ae3e95e6291568d90ccab0889fb0`); `test_w11_live_loopcd_platosphere_r5.py` passes `4 / 4` (`0.270s–0.292s`) across all `3` modes.
- **Scoped `aletheia audit-check`:** `PASS` (`leak_count: 0`, `bare_assert_count: 0`, `r4_scripts_passed: 2`).
- **Confirmed Improvements:** `_resolve_prereg_sha256` removes the `pinned_standalone` synthetic PASS fallback; `git_head is None` and `git_head_status == "not_captured_at_run_time"` are enforced inside `verify_w11_zone_b_bundle`; sanitization SHA provenance table in `README.md` clearly distinguishes excluded raw lock hashes from in-tree hashes.

---

## 3. Blocking Findings (Live-Reproduced)

1. **`HIGH` — Corrupt/Non-Dict Artifact Crashes With Uncaught Traceback (`rc=1`, Contradicts `rc=2` Contract):**
   - `main()` ([`run_w11_live_loopcd_platosphere.py#L1363-L1379`](studies/tracks_s121_s124_s127/track_s121_loopcd_platosphere/run_w11_live_loopcd_platosphere.py#L1363-L1379)) catches only `Wave11ProbeError` inside `--check-zone-b`, while `verify_w11_zone_b_bundle` reads/parses JSON via raw `json.loads(...read_text(...))` (`:319`, `:327`).
   - **Live Reproductions:** Writing `{bad json` into `mlos_zone_b_w11_loopcd_platosphere.json` exits **`RC=1`** with an uncaught `json.decoder.JSONDecodeError` traceback; writing `[]` exits **`RC=1`** with an uncaught `AttributeError: 'list' object has no attribute 'get'` (instead of `rc=2` with structured `FAIL S121_ZONE_B`).
   - Additionally, `--selftest-stdlib` (`:1386`) and `--run-gpu` (`:1361`) invoke `_resolve_prereg_sha256` / `require_ok` outside any `Wave11ProbeError` handler (leaving uncaught tracebacks `rc=1`), and the R5 selftest check only asserts `returncode != 0` + `"PREREG_MISSING" in stderr`.
2. **`HIGH` — PR-Modified Module Itself Scores Only `64.52%` (`20 / 31`) Under `aletheia mutate` & Is Omitted From `README.md` Table:**
   - Live run of `aletheia mutate studies/tracks_s121_s124_s127/track_s121_loopcd_platosphere/run_w11_live_loopcd_platosphere.py --work-root /dev/shm/.../studies/tracks_s121_s124_s127 --guards require_ok --max-mutants 0 --workers 4 --test-cmd "python3 -I -B track_s121_loopcd_platosphere/test_w11_live_loopcd_platosphere_r5.py"` returned **`verdict: 'FAIL'`** (`20 / 31 = 64.52%` killed, **`11` survived**: lines `264`, `287`, `420`, `601`, `725×2`, `789`, `804`, `808`, `845`, `1322`).
   - `README.md:48-57` sums `6` untouched sibling stdlib modules (`268 / 268`) plus `bench_gegenbauer_vs_monomial_attn.py` (`37 / 37`, labeled `0 survived, truncated = False` alongside `(33 / 37 torch-free)`) without mutating `run_w11_live_loopcd_platosphere.py` (nor shipping a machine-readable JSON mutation receipt, and using `-B` vs `-I -B` in the `README.md` recipe).
3. **`MED` — No Code Path Emits `git_head_status`, Legacy `notes/` Resolver Untested, & CLI Error Code Docs Drift:**
   - `git_head_status` appears only in verifier checks (`:342`, `:349`), not in any Zone-B receipt generator; pinning `git_head is None` also rejects honest receipts containing a real commit hash instead of tying `git_head is None <=> git_head_status == "not_captured_at_run_time"`.
   - `test_w11_live_loopcd_platosphere_r5.py` lacks CLI `rc=2` + `"Traceback" not in stderr` checks for corrupt/non-dict JSON, tampered `receipt_sha256`, `RECEIPT_BINDING_MISMATCH`, `--json` FAIL output, and the legacy `notes/` PREREG branch (`README.md:35` also cites `PREREG_MISSING` while CLI emits `ZONEB_PREREG_MISSING`).
