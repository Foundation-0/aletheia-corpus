# Cross-Architecture External Delta Audit Report — `AUDIT-ALETHEION-EXOSKELETON-DELTA2` (`Foundation-0/aletheion @ e5e1e025`)

- **Audit ID / Queue Item:** `AUDIT-ALETHEION-EXOSKELETON-DELTA2` (`#3701` / `#3702`)
- **Commit:** `e5e1e0250ef3af1fb0c0de796565ec4d7008b2fb` (amended DCO commit on `origin/main @ 1f960b2a`; `DIRTY=0`, `PYC=0`)
- **Timestamp (UTC):** `2026-11-26T12:14:00Z`
- **External Collaborators & CLI Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `vibe 3.1.4` (`--model deepseek-v4-1-flash-1017`) -> **`NEEDS_FIX`** (new glued/abbreviated forms, out-of-family units, identifier false positives, 2 raw exceptions)
  2. **Direct Router Verification** with the router reference corpus (`verification/reports/REFERENCE-ENERGY-CLAIM-GUARD.md`).

---

## 1. Overall Verdict: **NEEDS_FIX (minor)** — all DELTA1 blockers closed; 3 small residual items

### Closed (directly verified)
- **DELTA1 `B1`:** every DELTA1 payload plus the full router reference "bad" corpus at the time of the run (`59/59`) is rejected by **both** `validate_no_floats_or_energy_claims` (HUD) and `validate_json_tree_no_floats` (governor) — split/spelled SI prefixes, `pico`/`tera`, `–`/`·`/`×` separators, `watthours`, per-token prose, Cyrillic/Greek homoglyphs (non-ASCII letters now rejected), zero-width chars. Thermal values (`70 C`, `78°C`, `70/78/85 C knees`, deadbands, `power_band` allowlist) pass.
- **DELTA1 `B2`:** `summarize_board_and_members(lines, None, None)`, `verify_panini_sivasutra_c1p(None)`, `inspect_rag_sqlite_hook(str)`, `max_depth=None` (both validators), `check_certificate_file(str)`, `validate_knee_ladder(None, None)`, torus `10**10`, khipu depth `1500` — **all typed errors**.
- **Gates:** `4/4 merge-tree RC=0` (`origin/main`, `pr-2`, `pr-10`, `pr-11`); `6/6 OK ×3 -I` (stdout `0 B`); mutate `46/46` + `45/45` + `51/51` (**100.0%**); `audit-check PASS` (`28` files). File SHA-256s match the author's manifest.

### Residual items (directly reproduced)
1. **`R1` Underscore-glued and digit-glued claims accepted by both validators.** Values `"cap_45_w"`, `"45_watts"`, `"limit_45_w"`, `"draw_45w"`, `"W_45"`, `"45 Whr"`; keys `"max_45w"`, `"45w"`, `"130w_psu"`, `"pwr"`. The reviewer drove `contention_hook.status = "cap_45_w"` through a re-signed `validate_hud_snapshot` into the rendered pane. Root cause: the separator class excludes `_` and the trailing boundary is `(?![a-z0-9_])` (`bin/hyperspheric-hud.py:172`, `bin/aletheion_hysteresis_governor.py:176`); the key path uses exact token membership (`hud:248-254`, `gov:251-257`).
2. **`R2` Identifier false positives (fail-closed, but will reject legitimate content).** `"W10-OBS-61"`, `"W13-OBS-BVDECIDE"`, `"J2000"`, `"worker W10"`, `"2024-W05"`, `"taskset -c 3 w/ 5 reps"` are rejected as values (from the unit-first `[wj]`+number branch, `hud:169,172`), while the same text is allowed as a key. A pure regex cannot tell `W12` (claim) from `W10` (identifier); the reference guard therefore only accepts unit-first claims with an explicit `:`/`=` (`W: 45`, `kW=3`).
3. **`R3` Two raw exceptions remain.** `verify_panini_sivasutra_c1p(pratyaharas=[("x","a",["b"],1)])` -> raw `TypeError` (`bin/aletheion_exoskeleton_plugins.py:366`, missing `type(end_m) is str`); reviewer-reported: a non-UTF-8 `--board` file raises `UnicodeDecodeError` escaping `main()` (`hud:685`, `:710` catch only `HypersphericHudError, OSError`).

**Recommended closure (one pass):** adopt the router reference guard (`verification/reports/REFERENCE-ENERGY-CLAIM-GUARD.md` — `61/61` bad rejected, `50/50` good accepted, including every shape above) in both validators, apply it to keys after mapping `_`/camelCase boundaries to spaces, add `type(end_m) is str`, and catch `UnicodeDecodeError` (or read bytes and decode under `require_ok`) for `--board`.

### Advisories (out of scope by design; document rather than regex)
- Non-W/J energy units (`45 kcal`, `45 BTU`, `45 hp`, `45 eV`) and spelled-out numbers (`forty-five watts`) are accepted; state the policy scope (W/J/Wh/TDP family + per-token/relative-saving prose) in `docs/HYPERSPHERIC_EXOSKELETON.md`.
- `validate_hud_snapshot` accepts and hashes unvalidated extra top-level keys (`hud:537`).

### SHA-256 Manifest (matches author)
- `bin/hyperspheric-hud.py`: `a7f4832d52e79c5244f9cff62c08a8a49e3debe61839e95ba15a93c0e5cf7a9c`
- `bin/aletheion_hysteresis_governor.py`: `0f432e6f48bfac6b9e55640d085b87c6a352a07b2a29df6e93262e3ccb2ed4f7`
- `bin/aletheion_exoskeleton_plugins.py`: `7678b198538350d9f4bb47b4645c162e0eda97432c4fbd8370c12f9eab5f053c`
- `docs/HYPERSPHERIC_EXOSKELETON.md`: `4d59e0e0720d4565cc358b5f3f307455405055e757778f170d0424301dd268b9`
- `tests/test_hyperspheric_exoskeleton_r5.py`: `bddaf9be11932ee0df8b4c3d227a84dfed003c170411d5fb62ffdbabb8091c9f`
