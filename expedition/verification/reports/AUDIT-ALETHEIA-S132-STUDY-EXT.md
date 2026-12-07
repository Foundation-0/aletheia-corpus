# Cross-Architecture External Audit Report — `AUDIT-ALETHEIA-S132-STUDY-EXT` (`feat/study-so-d-geodesic-retraction @ 03159924`)

- **Audit ID / Queue Item:** `AUDIT-ALETHEIA-S132-STUDY-EXT` (`#3779`, `#3780`)
- **Repository / Commit:** `Foundation-0/aletheia` (`isPrivate == false`), local branch `feat/study-so-d-geodesic-retraction` @ `03159924cdec80c1a505daca9f699884395055cc` (`+1` DCO commit off `origin/main @ d380844c8728d25fc5e220061c2420b7fcbe2b7f`, `12` new files)
- **Timestamp (UTC):** `2026-11-26T13:38:00Z`
- **External Collaborator & Verification Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `claude 2.1.332` (`-p --model sonnet --permission-mode plan` read-only on `/dev/shm/cr_aletheia_s132`) -> **`NEEDS-FIX` (`not a clean PASS`, Findings 1–9)** (`commandcode` `kimi-k3.1-pro` timed out `RC=124`; `claude` findings directly verified against disk files).
  2. **Direct Router Verification:** Manifest SHA-256 verification, `verify_so_d_geodesic_retraction.py --check ...` (`PASS`), `tests/run_all.py` (`258/258 OK`, `13/13` self-check, `0` bare asserts), `aletheia mutate verify_so_d_geodesic_retraction.py --work-root . --add-cwd` (`100/100 = 100.0%` KILLED, `0` survived), `audit-check` (`passed: True`, `0` findings), and live `git merge-tree --write-tree` (`RC=0` against both `origin/main` `9af6b6ac...` and `origin/pr-120` `bcafb9cb...`).

---

## 1. Overall Verdict: **NEEDS-FIX** — Core hash chain, hygiene, and Phase 1/2 verdict honesty pass, but 3 Important methodology/disclosure/verification gaps must be fixed before push

### Verified Passing Controls
- `verify_certificate_file` re-hashes all `6` pinned files from disk on every `--check` via `build_study_certificate()`.
- Zero uncontrolled laptop energy claims (`energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED`), zero `/home/` paths, zero internal tags/`@` handles.
- `258/258` tests OK, `100/100` (`100.0%`) mutate, `0` audit-check findings, `2/2` merge-tree `RC=0`.

### Actionable Findings Requiring Repair

1. **IMPORTANT (`Finding 1`) — `preregistration_phase2_geodesic_retraction.md:12` contradicts `:17` and `verify_so_d_geodesic_retraction.py:598`:**
   - Directly verified on disk: line `12` claims `"while holding every statistical and geometric gate strictly intact"`, yet line `17` and `verify_so_d_geodesic_retraction.py:598` loosen the G1 holdout retention margin from `1.0 pp` (Phase 1) to `2.0 pp` (`hold_margin = 1.0 if phase == 1 else 2.0`), without disclosure in `README.md` or `REPORT.md`.
   - **Fix:** Remove the `"strictly intact"` misstatement in `preregistration_phase2_geodesic_retraction.md:12` and explicitly disclose the `1.0 pp -> 2.0 pp` G1 holdout margin change in both `README.md` and `REPORT.md`.

2. **IMPORTANT (`Finding 2`) — Phase 2 reuses Phase 1 seeds `0–2` & asymmetric `0.005`-nat KL gate disclosure:**
   - Seeds `0–2` in Phase 2 (`[0, 1, 2, 3, 4]`) share the exact initial holdouts seen in Phase 1 before the Phase 2 retraction schedule was designed, and the `KL <= 0.005` nat acceptance gate applies selectively to Arm D.
   - **Fix:** Add an explicit Limitations note in `REPORT.md` and `README.md` stating seed `0–2` reuse (partially dependent rather than fresh `n=5` held-out replication) and the Arm-D acceptance gate scope (alongside a note on `--check` proving on-disk bundle consistency relative to `PINNED_CERTIFICATE_SHA256`).

3. **IMPORTANT (`Finding 3`) — Preregistration thresholds & filenames hardcoded rather than checked against disk files:**
   - `verify_so_d_geodesic_retraction.py:598-607` hardcodes gate thresholds (`1.0`/`2.0`, `5.0`, `18`/`30`) instead of validating them against the hashed preregistration `.md` files, and ignores `determinism_receipt_file` / `preregistration_file` metadata fields in favor of fixed filenames (`:477-479`).
   - **Fix:** Assert the Markdown/metadata filename bindings and gate threshold consistency explicitly inside `verify_so_d_geodesic_retraction.py`.

4. **NIT / HARDENING (`Findings 5–9`) — Statistical tolerance, oracle richness, energy regex, & R5 tamper tests:**
   - Tighten `STAT_TOL = 1/1024` (currently larger than `p_holm = 8.1e-4` / `1.7e-5`) to `<= 1e-9`; reject zero-variance degenerate samples (`p_raw = 0.0`); test non-axis-aligned subspace & explicit Cayley contraction bound in the exact-`Q` oracle rather than a single small matrix; close `"fifty watts"` / `"5 Ws"` / `"W 45"` / `"wattage"` energy-guard regex gaps; add tamper tests for Phase 1 determinism receipt bindings, invalid spinors in `per_seed`, and `bound_artifacts_sha256` tampering.

---

## 2. Deterministic Gates & Verified Manifest

| Gate | Result |
|---|---|
| `verify_so_d_geodesic_retraction.py --check ...certificate.json` (`-I -B`) | **`PASS`** (`certificate_sha256 = d440a736...`, `phase1=FALSIFIED`, `phase2=CONFIRMED`) |
| `python3 -I -B tests/run_all.py` (`/dev/shm` clone) | **`258 / 258 OK`**, R5 self-check `13/13 (100.0%)`, `0` bare asserts |
| `aletheia mutate verify_so_d_geodesic_retraction.py --work-root . --add-cwd` | **`100 / 100 = 100.0%` KILLED** (`0` survived, `truncated: False`) |
| `aletheia audit-check studies/so_d_geodesic_retraction ...` | **`PASS`** (`0` safety/ancestor/path findings, `r4_scripts_passed: 1`) |
| Live `git merge-tree --write-tree` vs `origin/main` & `origin/pr-120` | **`2 / 2 RC=0`** (`9af6b6ac...`, `bcafb9cb...`) |

- **Verified Key File SHA-256s (`03159924`):**
  - `studies/so_d_geodesic_retraction/verify_so_d_geodesic_retraction.py`: `e6ce1bb2741bf064fce49a6c112b413518e797606ad814249ad9da6fc97c9f97`
  - `studies/so_d_geodesic_retraction/test_so_d_geodesic_retraction_r5.py`: `17ca3226812abca0deb0cf7276409c4399d044ac738143e6450e952ada2135dd`
  - `studies/so_d_geodesic_retraction/so_d_geodesic_retraction_certificate.json`: `f58bc1874d2f26cee0949eee4ed6257b9d3902c2fc4d041dc9b9ec2d1902830f`
  - `tests/test_so_d_geodesic_retraction.py`: `4dd0803bcf693682baa3e107839ea9fa63c530e44788538d27eca1985336b8c4`
