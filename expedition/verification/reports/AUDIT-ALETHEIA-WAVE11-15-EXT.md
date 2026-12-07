# AUDIT-ALETHEIA-WAVE11-15-EXT — Cross-Architecture Verification Report (`aletheia` Wave 11–15 Studies, `#3562`)

- **Target Branch / Commit:** `publish/aletheia-wave11-15-studies` (`feat/evidence-tracks-s121-s124-s127 @ 1ff79e95f9007b0f0cecd915cb82a11fd1b713bd` off `origin/main @ cbf31a69`, DCO `Signed-off-by` present; `31 files changed, 11549 insertions(+), 0 deletions(-)`, `0` edits to `aletheia/` core)
- **Timestamp (UTC):** `2026-11-26T10:00:00Z`
- **Verdict:** **`NEEDS_FIX`** (Unanimous `NEEDS_FIX` on public hygiene/attribution + host-conditional `17/17` vs `13/17` `mutate` documentation, while all `5` exact-$\mathbb{Q}$ scientific cores, SHA-256 bindings, S121 energy scoping, `204/204 ×3 -I`, `audit-check`, and `merge-tree` PASS)
- **External Review Provenance (`SOP-11` zero-model/harness-pollution prompts, read-only):**
  1. **Mistral Vibe CLI (`vibe 3.1.4`, `--model deepseek-v4-1-flash-1017`):** Session `9e5a499c-2baa-0518-503c-63cfae484a53` (`11,333 B`) -> **`NEEDS_FIX`**
  2. **Qwen Code CLI (`qwen 0.28.4`, `-m qwen4-max`):** Session `ab2f5b75-45f6-4baf-b63d-9046bd06105b` (`6,883 B`) -> **`NEEDS_FIX`**

---

## 1. Executive Verdict & Clean-Up Items Before Push (`B1`–`B3`)

All five pure-stdlib exact-$\mathbb{Q}$ track verifiers (`S121`, `S122`, `S123`, `S124`, `S127`), all five certificate/result SHA-256 bindings, Owner Energy Policy scoping (`S121` `README.md:18` explicitly disclaims raw `power_draw_w` telemetry `21.42` / `13.25` as uncontrolled laptop telemetry and scopes `mlos_zone_b_w11_loopcd_platosphere.json` `receipt_sha256 = 53b96705...` to determinism provenance only; `0` uncontrolled laptop `mJ/tok`/`W` claims elsewhere), `204/204 OK ×3 -I`, `audit-check PASS`, and `git merge-tree origin/main HEAD RC=0` **PASS** cleanly.

Three concrete hygiene/reproducibility fixes are needed before public PR submission:

### Finding `B1` — Collaborator Handle Leak (`@orda-aska`) in Added Report (`studies/tracks_s121_s124_s127/track_s123_sfast_state_transport/REPORT_S123_STATE_TRANSPORT.md:75`)
- **Finding:** Line 75 states `"(echoing @orda-aska's EXP-Q27b acute-basin finding)"`, violating the neutral public attribution rule (`0` collaborator handles).
- **Fix:** Replace with neutral attribution (`"a prior acute-basin finding"`), or explicitly document owner waiver if retaining.

### Finding `B2` — Internal Audit Codename Leak (`CS-08`) in Public Files (`track_s122_xpi_gegenbauer/bench_gegenbauer_vs_monomial_attn.py:12, 402`, `track_s122_xpi_gegenbauer/README.md:3`)
- **Finding:** Internal audit codename `CS-08` appears verbatim in `track_s122_xpi_gegenbauer/bench_gegenbauer_vs_monomial_attn.py:12`, `:402`, and `track_s122_xpi_gegenbauer/README.md:3`.
- **Fix:** Replace `CS-08` with plain technical wording (`"matched-budget"` / `"identically matched parameters, batches, step counts, and LR grid"`).

### Finding `B3` — Host-Conditional Mutation Kill Rate (`13/17 = 76.47%` Standard Python vs. `17/17 = 100.0%` With PyTorch) (`track_s122_xpi_gegenbauer/bench_gegenbauer_vs_monomial_attn.py:362, 365, 367`)
- **Reproduced Directly:**
  - Under standard torch-free `/usr/bin/python3` (`test_bench_gegenbauer_r5.py` `test_03` skipped via `@unittest.skipUnless(_HAS_TORCH)`): `bench_gegenbauer_vs_monomial_attn.py` scores **`13/17 = 76.47%`** (`M010`–`M013` on lines `362, 365, 367, 367` inside `_train_one` survive), lowering the 7-module aggregate from `279/279` to **`275/279 = 98.6%`**.
  - Under PyTorch-enabled `aletheia-gpu` venv Python (verified live): `bench_gegenbauer_vs_monomial_attn.py` scores **`17/17 = 100.0%`** (`0` survived, `279/279` aggregate).
- **Fix:** Explicitly qualify `17/17 = 100.0%` (`279/279`) in `track_s122_xpi_gegenbauer/README.md:3` as requiring PyTorch (`13/17` on torch-free hosts), or add pure-stdlib unit tests covering the `_train_one` validation guards so `/usr/bin/python3` kills `17/17`.

---

## 2. Non-Blocking Advisories (`A1`–`A4`)

- **`A1` (`tests/test_tracks_s121_s124_s127.py:43` — `-W error` Not Forwarded to Subprocesses):** `flags = ["-I", "-O", "-B"] if not __debug__ else ["-I", "-B"]` omits `-W error` when launching child track verifiers during `python3 -I -B -W error tests/run_all.py`.
- **`A2` (`aletheia mutate` Invocation Hygiene):** Running `aletheia mutate <module> --work-root . --add-cwd` without `--test-cmd` exits `RC=2` (`cli.py:150`); pairing each module explicitly with its `--test-cmd "<py> -I -B <track>/test_*_r5.py"` succeeds cleanly.
- **`A3` (Unshipped AST `BoolOp` Helper):** S123/S127 reports cite `10/10` AST `BoolOp` sweeps (`verify_state_transport_geometry.py` and `verify_ratncap_cone_gait.py` each contain `10` `BoolOp` nodes), without bundling the sweep helper in the commit.
- **`A4` (External Artifact Anchors & Committed Blobs Zeroed):** External `PREREG-W12/W14/W15` docs reside outside this repository (`WEIGHTS=0`, `ELF=0`, `0` model blobs committed; S123 references external checkpoint byte sizes strictly as read-only metadata).

---

## 3. Five-Track Verification & Gate Matrix (`PRE == POST` Zero-Drift Verified)

| Track / Gate | Verified Observed Evidence | Result |
|---|---|---|
| Git & Isolation | `31` additions (`+11,549/-0`), `0` `aletheia/` edits, DCO `Signed-off-by` present; `git merge-tree --write-tree origin/main HEAD` **`RC=0`** (`74598d30d709819e966f90abfa95bf3d729d3ab9`) | **PASS** |
| `S121` (`verify_loopcd_sphere_geometry.py`, `run_w11_live_loopcd_platosphere.py`) | `payload_sha256 = 373ff4d100e0ad7f...`, `mlos_zone_b_w11_loopcd_platosphere.json` (`receipt_sha256 = 53b96705...`, file `5b3c9602...`) scoped to determinism only (`README.md:18`), `W11-A1` `48.65–173.23`, `W11-A2` `-0.3365/-0.2005`, `W11-B3 = FALSIFIED (-6.69 pp)`, `81/625` floor | **PASS** |
| `S122` (`verify_xpi_gegenbauer_attention.py`, `bench_gegenbauer_vs_monomial_attn.py`) | `certificate_sha256 = 16d2d039358dcdee...`, `float_ops_used = 0`, `239/1` & `280/1` slack, unit-radius vs unit-volume Zador, `674c204d...` `PARTIAL` bench | **PASS** |
| `S123` (`verify_state_transport_geometry.py`, `bench_sfast_cross_seed_transport.py`) | `certificate_sha256 = 00022833acb4cdee...`, `|A_5|=60`, `64/200 = 32.00%` `rev(P)==P`, `100.0%` `SO(3)`, `ee7dedd0...` recomputed | **PASS** (`B1` doc handle) |
| `S124` (`verify_s124_aa_roofline_l3.py`) | `certificate_sha256 = 024edcdc7d153c9d...`, `1/3` (`m >= 3`), positive `min_rel_floor_q`, `8.80 MiB` (`9,225,188 B`) L3, Willow Cove `32 FP32/cycle`, `GDDR6 356.6 GB/s` | **PASS** |
| `S127` (`verify_ratncap_cone_gait.py`) | `certificate_sha256 = dd1aeb8309fa259f...`, `validate_certificate_payload` (`:593`) + 3 monkeypatch tests (`:229–268`), `T^4/S^1` & dual-pole `B^4` | **PASS** |
| Energy & Basic Hygiene | `0` bare `assert`s, `0` `/home/` or `/Users/`, `0` `mJ/tok`/`W`, `0` CRLF, `0` `__pycache__`, `0` unseeded RNG, `745/745 PRE == POST`, `DIRTY=0` | **PASS** |
| Full Suite (`tests/run_all.py` ×3 `-I`) | **`204/204 OK` ×3**, `0` skipped, identical `summary_sha256 = b0964f9c49953521cd1c10f41406431f44fda5cde4bf32a0caf23413d6a90f34`; `test_tracks_s121_s124_s127.py` **`6/6 OK` ×3** | **PASS** |
| Mutation (`aletheia mutate`, `7` modules) | `S121` `44/44`, `S122-v` `53/53`, `S123-v` `51/51`, `S123-b` `19/19`, `S124` `46/46`, `S127` `49/49` = `262/262` (100% stdlib); `S122-bench` `13/17` stdlib / **`17/17 = 100.0%` torch venv** | **CONDITIONAL (`B3`)** |
| `audit-check` Suite | `studies/tracks_s121_s124_s127`, `tests/test_tracks_s121_s124_s127.py`, `. --lean-audit --strict-ancestors` (`745`f, `51` Lean) | **PASS** (`0` findings) |
