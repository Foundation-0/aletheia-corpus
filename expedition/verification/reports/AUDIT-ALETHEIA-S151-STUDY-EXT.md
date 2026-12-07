# Cross-Architecture External Audit Report — `AUDIT-ALETHEIA-S151-STUDY-EXT` (`feat/study-multimodal-historical-interposition @ 31b1f998`)

- **Audit ID / Queue Item:** `AUDIT-ALETHEIA-S151-STUDY-EXT` (`#3775`, `#3776`)
- **Repository / Commit:** `Foundation-0/aletheia` (`isPrivate == false`), local branch `feat/study-multimodal-historical-interposition` @ `31b1f99897dacf07097b3f6ed8daf13ae3351e34` (`+1` DCO commit off `origin/main @ d380844c8728d25fc5e220061c2420b7fcbe2b7f`, `6` new files)
- **Timestamp (UTC):** `2026-11-26T13:38:00Z`
- **External Collaborator & Verification Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `claude 2.1.332` (`-p --model sonnet --permission-mode plan` read-only on `/dev/shm/cr_aletheia_s151`) -> **`NEEDS-FIX` (`PARTIAL PASS`, Findings A–F + Law-4 issues)**
  2. `vibe 3.1.4` (`zai-glm-5-3-flash` and `zai-glm-5-3` `--time-limit 150`) timed out `RC=3` before output completion; `claude` findings directly confirmed against disk files in `/dev/shm/cr_aletheia_s151`.
  3. **Direct Router Verification:** 6-file SHA-256 verification matching `#3775`, `verify_multimodal_interposition.py --check-bundle` (`PASS`), `tests/run_all.py` (`265/265 OK`, `13/13` self-check, `0` bare asserts), `aletheia mutate verify_multimodal_interposition.py --work-root . --add-cwd` (`103/103 = 100.0%` KILLED, `0` survived), `aletheia audit-check studies/multimodal_historical_interposition --strict-ancestors --safety-scan --strict-unseeded --scripts verify_multimodal_interposition.py` (`passed: True`, `0` findings), and live `git merge-tree --write-tree` (`RC=0` against both `origin/main` `be187fc8...` and `origin/pr-120` `0f3c743f...`).

---

## 1. Overall Verdict: **NEEDS-FIX** — Strong leak/energy hygiene and H20-B2 FALSIFIED honesty, but 5 concrete scientific/binding gaps must be fixed before push

### Hygiene & Passing Controls Verified
- **Zero uncontrolled laptop energy claims & zero raw media/PII leaks:** `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED` throughout; no W/J/mJ/tok/RAPL/NVML figures, no raw audio/video dumps, no BSSID/MAC/SSID, no `/home/` paths, no internal tags/`@` handles.
- **`H20-B2` (53-TET) `FALSIFIED` (`p_holm = 0.759`) & `H20-A1/A2/B3` `PARTIAL`:** Honestly preserved and tested.
- **Deterministic checks:** `265/265` tests OK, `103/103` (`100.0%`) mutate, `0` audit-check findings, `2/2` merge-tree `RC=0`.

### Actionable Findings Requiring Repair

1. **HIGH — `H20-C2 CONFIRMED` rests on exploratory post-hoc best-of-profiles selection (`Finding D`):**
   - `verify_multimodal_interposition.py:573-580` selects `max(reds)` across three governor profiles: the default `70/78/85` ladder yields `4.50x` (**below** the `>= 5.0x` preregistered gate!), while exploratory `2 C` (`5.63x`) and `5 C` (`12.57x`) profiles with `91/93/95` knees pass on different bang-bang switch baselines (`1,458` vs `261`), and `PREREGISTRATION.md:40` omits deadbands/best-of selection.
   - **Fix:** Grade default profile cleanly (`PARTIAL` or downgrade `H20-C2` from unreserved `CONFIRMED` unless pre-specified), explicitly disclosing the `4.50x` default vs exploratory `91/93/95` profiles.

2. **HIGH — `PREREGISTRATION.md` embeds post-acquisition outcomes & overstated shutoff wording (`Finding E`):**
   - `PREREGISTRATION.md:3` states exact realized frame/timing outcomes (`3,898` frames, window ending `05:45:05`, `115 s` teardown before ceiling) and commit metadata is after acquisition; rename/label honestly as a *Frozen Analysis Plan* rather than a pre-data preregistration.
   - Directly verified `stopped_before_hard_stop: false` (`stop_epoch_s` ended `5.1s` past the `05:45:00` stop), while docstring/`README.md` imply strict compliance — disclose the `+5.1s` shutdown tail upfront consistently in `README.md` and `REPORT.md`.

3. **HIGH — `open_room_interposition_results.json:1149` text/verdict contradiction:**
   - Directly verified in `/dev/shm/cr_aletheia_s151/studies/multimodal_historical_interposition/open_room_interposition_results.json:1149` vs `:1158`: `"H20-B3"` has `"verdict_notes"` starting `"Hermitian CSD projected-inertia rank separation CONFIRMED..."` while `:1158` sets `"H20-B3": "PARTIAL"`. Align phrasing cleanly so both verdict and note consistently state `PARTIAL` (inertia separation confirmed, transient damping not significant).
   - Also address casual causal overstatement (`REPORT.md:38`: `"directly witnessing the physical causal chain"`) and lack of null calibration on `H20-C1` holonomy.

4. **MEDIUM — `--check-bundle` binds canonicalized JSON rather than raw bytes + duplicate-key check (`Findings A & B`):**
   - `PINNED_RESULTS_SHA256` hashes canonicalized output after `json.loads`, allowing whitespace/key-order rewrites and duplicate-key smuggling to pass `--check-bundle`, while `--check` alone does not verify on-disk pins. Pin the raw file bytes SHA-256 + add `object_pairs_hook` duplicate-key + `parse_float`/`parse_constant` rejection, and clarify `--check` vs `--check-bundle` in `README.md`.

5. **MEDIUM — Test & guard hardening (`Finding F` & `Finding 2`):**
   - Add an in-suite AST test verifying pure exact-`Fraction`/`int` operator functions contain zero floats, zero `ast.Div` (if applicable), and zero `math.log`/transcendental imports; close MAC/email/`C:\Users\`/`0x2D W`/`hp` energy & leak guard gaps plus regression tests.

---

## 2. Deterministic Gates & Verified Manifest

| Gate | Result |
|---|---|
| `verify_multimodal_interposition.py --check-bundle` (`-I -B`) | **`PASS`** (`preregistration_sha256 = b9bf78cb...`, `results_sha256 = 0c20686d...`) |
| `python3 -I -B tests/run_all.py` (`/dev/shm` clone) | **`265 / 265 OK`**, R5 self-check `13/13 (100.0%)`, `0` bare asserts |
| `aletheia mutate verify_multimodal_interposition.py --work-root . --add-cwd` | **`103 / 103 = 100.0%` KILLED** (`0` survived, `truncated: False`) |
| `aletheia audit-check studies/multimodal_historical_interposition ...` | **`PASS`** (`0` safety/ancestor/path findings, `r4_scripts_passed: 1`) |
| Live `git merge-tree --write-tree` vs `origin/main` & `origin/pr-120` | **`2 / 2 RC=0`** (`be187fc8...`, `0f3c743f...`) |

- **Reviewed 6-File SHA-256s (`31b1f998`):**
  - `studies/multimodal_historical_interposition/PREREGISTRATION.md`: `b9bf78cb615f6b92cb15fe883e2f9407aa174a028ea6971a04e283cb1d8a5ca4`
  - `studies/multimodal_historical_interposition/open_room_interposition_results.json`: `2e452fe6316dfe537e59249ac9fc372828a06b20e50b00d8c54a9c80bec36ed9`
  - `studies/multimodal_historical_interposition/verify_multimodal_interposition.py`: `2f02f54eef0f5f398c9101e8314e9d0027eb76342dabdab0a390e762d3dac237`
  - `studies/multimodal_historical_interposition/REPORT.md`: `44db46e8720cc91c784ffcaffa2ba8ce6ccda3e17656456837ec951abc25513d`
  - `studies/multimodal_historical_interposition/README.md`: `78e8eb1ce3f868135943962ddd689c97a82992d2ee0abeedf2dd137b781a47aa`
  - `tests/test_study_multimodal_historical_interposition.py`: `f9a1a01764a81cb2b1f67f879443f50c7bd74d212bc0514c9984527a2e6b934e`
