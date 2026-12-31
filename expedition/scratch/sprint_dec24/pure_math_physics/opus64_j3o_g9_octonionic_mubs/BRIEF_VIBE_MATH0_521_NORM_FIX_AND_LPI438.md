# VIBE-OPUS64-NORM-FIX-AND-LPI438

## Mission
Execute three clean, surgical follow-ups with strict verification & `apros` external-writing discipline:
1. **Push a surgical normalization clarification/fix commit + transparent comment onto open PR `Foundation-0/math0#521` (`study/j3o-g9-octonionic-mubs`)** resolving the verified `2x`/`4x` McCrimmon-vs-standard $G_8$ scale discrepancy (`NORM_AUDIT_CHECK.md` `4edccba39112`, `42/42` checks PASS).
2. **Amend `BRIEF_OPUS69_MATH0_523.md`** with the exact verified normalization block from `NORM_AUDIT_CHECK.md` §6b so `OPUS-69` is ready to fire immediately after `OPUS-68B`.
3. **Update `cartography/` ledgers & `verification/AUDIT_LOG.md`** cleanly for `LPI-438` (`evaccorp/spinorflow` + `ASTRA-79` preregistration), `ASTRA-78` (`n0sys` Phase 1 `134/134`), `SOP27_WHY_PEEL_SAVANT_SWEEP_12.md`, `math0#521` norm fix, and the `LPI-390`/`LPI-390b` alias note.

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST before writing ANY public GitHub text (commit message, manuscript edit, or PR comment)!

---

## Primary `T^0` Inputs
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus64_j3o_g9_octonionic_mubs/NORM_AUDIT_CHECK.md` (read §6 and §6b completely!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus69_j3o_f4_reduction_g8_vec/BRIEF_OPUS69_MATH0_523.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi438_evaccorp_spinorflow/PORTAL_SPINORFLOW_DIGEST.md` (§5 ready-to-append `LPI-438` block)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi438_evaccorp_spinorflow/audit_astra79/BRIEF_ASTRA79_SPINORFLOW_AUDIT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/n0sys_phase1_closure/N0SYS_PHASE1_CLOSURE_REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SOP27_SAVANT12_HYGIENE_REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/{PI_IDEAS_LEDGER.md,PI_INBOX.jsonl,frontier_portals.md,EXPERIMENTATION_QUEUE.md}`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`

---

## Part 1: Surgical Normalization Fix on `Foundation-0/math0#521` (`study/j3o-g9-octonionic-mubs`)
1. Clone `https://github.com/Foundation-0/math0.git` branch `study/j3o-g9-octonionic-mubs` into `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/math0_521_norm_fix` (NEVER modify the local sealed scratch folder `opus64_j3o_g9_octonionic_mubs/`!).
2. Inspect the files currently under `studies/` in that branch (`verify_j3o_g9_mubs.py`, `MANUSCRIPT.md`, `README.md`, `SHA256SUMS.txt`, mutation/R4 scripts if present).
3. Apply the surgical patch plan from `NORM_AUDIT_CHECK.md` §6 cleanly:
   - Rename `H8x64` / `G8x64` -> `H8x128` / `G8x128` (updating all call sites cleanly!) and explicitly state in docstrings and `MANUSCRIPT.md` / `README.md` that the raw integer vector equals `128 * G8_std` (standard `X∘Y` convention, matching `math0#519` and `math0#523` controls) = `64 * G8_McCrimmon` (McCrimmon `{x,y}=xy+yx = 2(X∘Y)` doubled convention).
   - Fix the check label mismatch (`ip(gc,C) == q*3` is exact `⟨G8_std, C⟩ = 3Q`, whereas McCrimmon-doubled `2*G8_std` gives `⟨G8_McCrimmon, C⟩ = 6Q`).
   - Report and verify **BOTH** scales side by side so every reader has 100% clarity:
     * Standard `X∘Y` scale (`G8_std = ∇_C Q_8`): `⟨G8_std, C⟩ = 3 Q_8`, `sup ||G8_std||^2 = 8/81` (attained at the canonical spin-1 triple; unnormalized `Q=-4, ||G8_std||^2=72`).
     * McCrimmon `{x,y}` scale (`G8_McCrimmon = 2 G8_std`): `⟨G8_McCrimmon, C⟩ = 6 Q_8`, `sup ||G8_McCrimmon||^2 = 32/81`.
   - Add the exact `canonical(1)` cross-check (`Q128=512`, `||G8_std||^2=72`, `⟨G8_std,C⟩=12=3Q`, `G8x128 == grad128`) and note explicitly that the proved `sup|Q_8| = 4/27`, the `13` octonionic MUBs, and the $G_9$ identities are completely unchanged!
   - Update any `EXPECTED_CHECKS` / `R4_RECEIPT.json` / `SHA256SUMS.txt` cleanly.
4. **Full Verification Before Push:**
   - Run `verify_j3o_g9_mubs.py`, any mutation script, and 3x R4 parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) — verify `0` failures, `100%` mutants killed, `0` bare `assert`s, `0` `__pycache__`, `sha256sum -c SHA256SUMS.txt` `100% OK`.
   - Leak scan across ALL modified/staged files: `0` `/home/` paths, `0` em/en dashes (`—`/`–`) in prose, `0` `@`-mentions, `0` model/vendor/CLI names, `0` internal IDs (`OPUS-*`, `LPI-*`, `EXP-*`, `SOP-*`, `AUDIT-*`, `KG-*`).
   - Run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on the updated `README.md` / PR comment text -> MUST be `0/0`!
5. **Push & Transparent Correction Comment:**
   - Commit cleanly on `study/j3o-g9-octonionic-mubs` and `git push origin study/j3o-g9-octonionic-mubs`.
   - Post a concise, crystal-clear correction comment on `Foundation-0/math0#521` (passing `verify_apros_gate.py --dupes --strict` `0/0`, British spelling, Raz's voice, zero em/en dashes, zero `@`-mentions, zero internal IDs, ending with `Posted via an automated research workflow on behalf of ahrazzle.`).
   - Re-verify the live comment via `gh api` + `verify_apros_gate.py --dupes --strict` `0/0`, AND verify fresh clone of `study/j3o-g9-octonionic-mubs` (`sha256sum -c SHA256SUMS.txt` `100% OK`).
   - **Delete `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/math0_521_norm_fix` completely (`rm -rf`) and confirm `STAGING_DELETED_OK`!**

---

## Part 2: Amend `BRIEF_OPUS69_MATH0_523.md`
Read `NORM_AUDIT_CHECK.md` §6b and cleanly insert the exact verified normalization amendment block into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus69_j3o_f4_reduction_g8_vec/BRIEF_OPUS69_MATH0_523.md` (recording that `Foundation-0/math0#521` has now been clarified/verified to prove standard `sup||G8_std||^2 = 8/81`, requiring `OPUS-69` to replay both `math0#523` controls and confirm `8/81`, and focusing full depth on Parts 2–4!). Do NOT remove existing requirements from `BRIEF_OPUS69_MATH0_523.md`.

---

## Part 3: Clean Disk-Backed Ledgering (`cartography/` & `verification/AUDIT_LOG.md`)
1. **`cartography/PI_IDEAS_LEDGER.md`:**
   - Append `LPI-438` (`evaccorp/spinorflow` @ `3cb46d2b`, `MITNC-1.0` clean-room boundary, Persistent-SMEM `99 KiB` `sm_89` equation + `loxo-rel` + zero-spill autotuner, code-vs-guide split, `ASTRA-79` clean-room audit live).
   - Add a 1-line annotation on `LPI-390` noting the `PI_INBOX.jsonl` disambiguation (`LPI-390` = `openevidence/meridian`, `LPI-390b` = `Cyphrme/factoring-trust`).
2. **`cartography/PI_INBOX.jsonl`:**
   - Append one valid JSON line for `LPI-438` (verify `0` duplicate IDs and `470/470` valid JSON lines!).
3. **`cartography/frontier_portals.md`:**
   - Append a concise portal entry for `evaccorp/spinorflow` (`3cb46d2b`, `MITNC-1.0` clean-room-only, `PORTAL_SPINORFLOW_DIGEST.md` `8c565a2d998e`).
4. **`cartography/EXPERIMENTATION_QUEUE.md`:**
   - Add `EXP-LPI438-SPINORFLOW-CLEANROOM-AUDIT` (`ASTRA-79`, `IN_PROGRESS`) and ensure total open WIP stays **`<= 25`** (mark any shipped/completed row cleanly if needed so open WIP stays `<= 25` and update the header count accurately!).
5. **`verification/AUDIT_LOG.md`:**
   - Append crisp receipts for:
     * `AUDIT-MATH0-521-NORM-FIX-20261231` (new commit SHA, comment URL, `apros 0/0`, fresh-clone SHA OK)
     * `AUDIT-SOP27-SAVANT12-20261231` (`SOP27_WHY_PEEL_SAVANT_SWEEP_12.md` `fb8476cac2f1`, `NORM_AUDIT_CHECK.md` `4edccba39112` `42/42` PASS)
     * `AUDIT-ASTRA78-N0SYS-PHASE1-20261231` (`N0SYS_PHASE1_CLOSURE_REPORT.md` `741cf272b9b4`, `134/134` vs `95/118/122`, `65/65` Ph0 + `2,539/2,539` Ph1 + `79+91` muts, `35/35` SHA)
     * `PREREG-ASTRA79-SPINORFLOW-20261231` (`BRIEF_ASTRA79_SPINORFLOW_AUDIT.md` SHA `47b4125dcee03b68b258ad16235eb64395b1c0de0908bd31c13004e149683a56`).

---

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus64_j3o_g9_octonionic_mubs/MATH0_521_NORM_FIX_RECEIPT.md` summarizing:
- New commit SHA on `Foundation-0/math0#521`, PR comment URL, `apros 0/0` staged+live proof, fresh-clone SHA & 3x R4 verdict, `STAGING_DELETED_OK`
- New SHA-256 of amended `BRIEF_OPUS69_MATH0_523.md`
- Updated `cartography/` & `AUDIT_LOG.md` counts (`PI_INBOX` `470/470` unique, `EXPERIMENTATION_QUEUE` exact open WIP `<= 25`).

Constraints: `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` `__pycache__`, zero edits to sealed scratch files in `opus64_j3o_g9_octonionic_mubs/` (other than writing this new receipt file).
