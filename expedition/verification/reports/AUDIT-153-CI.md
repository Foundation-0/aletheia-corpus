# Independent Clean-Room Strict-FF CI Sign-Off: `AUDIT-153-CI`

- **Audit ID:** `AUDIT-153-CI`
- **Target:** `publish/aletheia-s53-sensor-tomography/` (`evidence/track-s53-beyond-language-sensor-tomography/`, `Foundation-0/aletheia#67`)
- **Strict-FF Commit:** `09abcec8da2a2f4389ac53dee2e3930113ee5181` (strict fast-forward onto `AUDIT-153R3 VERIFIED` `1495b7acf15b77ce60f62e6a6f70b39354240e5c`; `origin/main` `e750006f6bd81f61718eb6195c7ef788f857fef8`; tree `bd8f8f316e0a344657005083555947a27ef82013`)
- **Verdict:** **`VERIFIED`** (`0` CRITICAL, `0` HIGH, `0` MEDIUM, `0` LOW; ready for strict-FF push to `Foundation-0/aletheia#67` upon user authorization)
- **Privacy & Read-Only Lock:** Strictly `11` public files ONLY (`AV_FILES_PRESENT = 0`; `local_raw_av/` never opened, read, listed, or copied); `publish/aletheia-s53-sensor-tomography/`, `track-s53-beyond-language-sensor-tomography/`, and `AUDIT_LOG.md` kept strictly untouched; ephemeral `0o700` verification snap deleted (`GP_SNAPS = 0`).

---

## 1. Strict-FF Git Identity, Freeze Preservation & Privacy Verification

- **Strict Fast-Forward & DCO:** `HEAD = 09abcec8da2a2f4389ac53dee2e3930113ee5181`, `HEAD~1 = 1495b7acf15b77ce60f62e6a6f70b39354240e5c`, `HEAD~2 = e750006f6bd81f61718eb6195c7ef788f857fef8`, `COMMITS_AHEAD = 2`, `DCO = 2/2`, `DIRTY = 0`, `REPO_PYC = 0`.
- **Minimal Diff (`1495b7ac..09abcec8`):** Strictly `3 files changed, 56 insertions(+), 3 deletions(-)`:
  - `sensor_tomography_audit.py` (`+12/-1`): adds `_CERT_TO_DEFAULT_RAW` mapping the three canonical certificate filenames to their sibling snapshot filenames when `--raw` is omitted, while strictly preserving explicit `--raw` overrides (`1,213` L, `54,969` B, `0o644`, `fa894bad62e4bb0a10f798dac4ed54b8fdc7cf1da314749894b16e71330341c6`).
  - `test_sensor_tomography_r5.py` (`+42/-0`): adds end-to-end CLI regression tests covering default auto-pairing across all three canonical certificate filenames plus explicit mismatched `--raw` rejection (`RC = 2`, `RAW_SHA_MISMATCH`) (`1,027` L, `61,373` B, `0o644`, `ff8ba6333d5ce0ca8fbe7fa87a1d40c8170c2afcb31b14b0c5c37dcc0747a7ad`).
  - `BEYOND_LANGUAGE_SENSOR_REPORT.md` (`+2/-2`): updates manifest rows for the two edited Python files (`171` L, `22,401` B, `0o644`, `d5ec0f045f6ea3ed9cd73a7b258aee892a2382607f8f53a94bdb0e7755beaff8`).
- **Bit-Identical Sync & Frozen Core Lock:** `11/11 cmp -s` exact byte and mode parity between `publish/aletheia-s53-sensor-tomography/evidence/track-s53-beyond-language-sensor-tomography/` and `track-s53-beyond-language-sensor-tomography/`; all `8/8` frozen core files remain `100.0%` bit-identical untouched (`a30f6bea...`, `b379124b...`, `6379283a...`, `130a7ab0...`, `ac191f23...`, `510a9a76...`, `35704929...`, `b127d37b...`, with `0o600` on all `6` JSON artifacts); `AV_FILES_PRESENT = 0`.

---

## 2. Simulated GitHub Actions `evidence-tracks` Loop (`chmod 644 *.json`)

Executed the exact `.github/workflows/aletheia-ci.yml:104-135` loop inside an isolated `0o700` snap after `chmod 644 *.json`:

| Check (with `chmod 644 *.json`) | Result | Independent Receipt |
|---|---|---|
| `test_sensor_tomography_r5.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`PASS`** | **`9/9 OK ×3`** |
| `sensor_tomography_audit.py --check phase2_controlled_certificate.json` (no `--raw`) | **`PASS`** | `RC=0`, `valid=true`, `payload_sha256=4a592baa...`, `raw_snapshot_sha256=130a7ab0...` |
| `sensor_tomography_audit.py --check pre_rapl_baseline_certificate.json` (no `--raw`) | **`PASS`** | `RC=0`, `valid=true`, `payload_sha256=11abd3dd...`, `raw_snapshot_sha256=510a9a76...` |
| `sensor_tomography_audit.py --check sensor_tomography_certificate.json` (no `--raw`) | **`PASS`** | `RC=0`, `valid=true`, `payload_sha256=bd0859c2...`, `raw_snapshot_sha256=35704929...` |
| `--check phase2_controlled_certificate.json --raw raw_sensor_snapshot.json` | **`PASS`** | Fail-closed `RC=2`, `RAW_SHA_MISMATCH` |

---

## 3. Independent Official Gate Receipts (`100.0%` PASS)

- **4-Surface v2.1 `zone_b_fuzzer`:** **`82 / 82` PASS** (`25/25 CLI + 19/19 VCD_CERT + 19/19 VCD_RAW + 19/19 VCD_PAYLOAD`, `bypasses = 0`, `crashes = 0`).
- **Live `aletheia-fast-mutate` (`--guards require_ok --workers 4 --timeout 180 --max-mutants 0`):** **`200 / 200` (`100.0%`, `killed = 200`, `survived = 0`, `timeout = 0`, `truncated = False`, `null_mutant = passed`, `PASS`)**.
- **Whole-File DFS AST Boolean-Operator Mutation (Operator Swap + Subcondition Deletion):** **`72 / 72` (`100.0%`, `24` nodes, `69` non-timeout kills + `3` loop-termination timeouts at `L511`, `survivors = []`)**.
- **Repo-Wide `tests/run_all.py` ×3 (`-I -B`, `-I -O -B`, `-I -B -W error`):** **`168 / 168 OK ×3`** (bit-identical `stdout_sha256 = 57787bf0ff1554367abceb927c38700e33c5738e767a9402c8f04f6d5828890b`, including `test_28`).
- **Dual `aletheia audit-check --strict-ancestors --safety-scan --scripts` (`aletheia-fix-lean-gates-v2` & `aletheia-v2`):** **`PASS ×2`** (`11` files, `2/2` R4 scripts passed, `0` findings, `0` leaks, `0` CRLF, `0` bare `assert`s).
