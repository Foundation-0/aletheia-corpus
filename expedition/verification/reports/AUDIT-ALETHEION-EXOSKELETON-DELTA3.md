# Cross-Architecture External Delta Audit Report — `AUDIT-ALETHEION-EXOSKELETON-DELTA3` (`aletheion-hyperspheric-exoskeleton`, `c52fed20`)

- **Audit ID / Queue Item:** `AUDIT-ALETHEION-EXOSKELETON-DELTA3` (`#3723` / `#3724`; delta on `publish/aletheion-hyperspheric-exoskeleton`)
- **Repository / Commit:** `Foundation-0/aletheion-hyperspheric-exoskeleton` (`isPrivate == false` verified), `c52fed20e7b4c572a1281aa2bcdb5433fdc5f3bc` (`+1` amended DCO commit off live `origin/main @ 1f960b2a1c0c1738b2887d7517f39604da21cfe4`; `DIRTY=0`, `PYC=0`)
- **Timestamp (UTC):** `2026-11-26T12:46:00Z`
- **External Collaborators & CLI Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `grok 1.0.92` (`-m grok-4.7-build-fast`) -> **`PASS`** (verified guard parity across `bin/hyperspheric-hud.py` & `bin/aletheion_hysteresis_governor.py`, direct reject/accept validation, `verify_panini_sivasutra_c1p` type guards, `_load_text_lines` decode error mapping, strict top-level `EXTRA_KEY`, `docs/HYPERSPHERIC_EXOSKELETON.md:5`, and zero home-directory leaks)
  2. `vibe 3.1.4` (`--model deepseek-v4-1-flash-1017`, partial Sections 1–3a before deadline) -> corroborated exact line-for-line guard parity, `(?![a-z0-9])` / `(?!/\s)` allowlist boundaries, `verify_panini_sivasutra_c1p` guards, non-UTF-8 `--board` exit `2`, strict top-level `EXTRA_KEY`, and `docs:5` scope policy.
  3. **Direct Router Verification:** Live stress corpus (`61/61` bad / `50/50` good on both HUD and Governor, `R1_KEYS_MISSED=[]`), direct negative CLI/API fault-injection checks, 3-mode `-I` test suites, `aletheia v1.4.0 mutate` (`144/144 = 100.0%`), `aletheia v1.4.0 audit-check PASS`, `4/4` live `/dev/shm` `git merge-tree RC=0`, and 5-file SHA-256 verification.

---

## 1. Overall Verdict: **PASS** — `R1`, `R2`, `R3`, and both advisories verified closed

### Closed Items
1. **`R1` + `R2` (Guard Parity & Bypass Resistance Across `bin/hyperspheric-hud.py` & `bin/aletheion_hysteresis_governor.py`):**
   - Both validators enforce NFKC -> NFKD -> strip `Cf`/`Mn` -> non-ASCII letter rejection (allowing `μ`), camelCase/underscore splitting, and the 58-token + 7-branch regex guard (`cap_45_w`, `45_watts`, `draw_45w`, `W_45`, `45 Whr`, `130w_psu`, `pwr`, `totalEnergy` all rejected: `61/61` bad rejected, `R1_KEYS_MISSED=[]`).
   - All benign identifiers (`W10-OBS-61`, `J2000`, `worker W10`, `2024-W05`, `W12`, `kW12`, `taskset -c 3 w/ 5 reps`, `cpu_jiffies_total`, `70 C`, `78 C`) pass cleanly (`50/50` good accepted, `0` false positives).
2. **`R3` (Typed Error Handling):**
   - `verify_panini_sivasutra_c1p` (`bin/aletheion_exoskeleton_plugins.py:352-369`): guards `type(end_m) is str` and `type(start_p) is str` prior to `marker_end` dict lookup, raising typed `PluginError` (`BAD_MARKER` / `UNKNOWN_MARKER`) rather than `TypeError` on unhashable markers (`R3_PLUGIN` `[UNKNOWN_MARKER]` verified).
   - Non-UTF-8 `--board` under `--once --web-index`: `_load_text_lines` (`bin/hyperspheric-hud.py:596-601`) catches `(OSError, UnicodeDecodeError)` -> `HypersphericHudError("READ_OR_DECODE_ERR")`, returning exit `2` (`NONUTF8_ONCE_BOARD RC=2 [READ_OR_DECODE_ERR]` verified directly and at `tests/test_hyperspheric_exoskeleton_r5.py:467-476`).
3. **Advisories:**
   - Top-level key equality `set(obj.keys()) == set(req)` (`EXTRA_KEY`) enforced on both `validate_hud_snapshot` (`bin/hyperspheric-hud.py:486`, re-signed test at `tests:490-494`) and `validate_governor_certificate` (`bin/aletheion_hysteresis_governor.py:433`, `tests:710-714`).
   - `docs/HYPERSPHERIC_EXOSKELETON.md:5` clearly states the `TEMPERATURE_AND_CHATTER_ONLY` policy scope, normalization pipeline, delimiter constraint, and out-of-scope carve-outs (`kcal`, `BTU`, `hp`, `eV`, spelled-out numbers).

---

## 2. Re-Executed Gates & Verified Manifest

| Gate | Result |
|---|---|
| Live upstream `merge-tree` (`/dev/shm` scratch clone) | `live/main` (`a01c7069`), `pr2` (`51e0c57b`), `pr10` (`1d289c66`), `pr11` (`0483aa64`): **`4/4 RC=0`** |
| Test suites (`-I -B`, `-I -O -B`, `-I -B -W error`) | `test_hyperspheric_exoskeleton_r5.py`: **`6/6 OK` ×3**; `display_thermal_guard`: **`4/4 OK`**; `shell_r5`: **`7/7 OK`** |
| `aletheia v1.4.0 mutate` | **`47/47 + 46/46 + 51/51 = 144/144 = 100.0%`** (`0` survived) |
| `aletheia v1.4.0 audit-check` | **`PASS`** (`28` files, `4/4` R4, `0` leaks/errors) |
| Synthetic stress + fault-injection harness | HUD & Gov: **`61/61` bad / `50/50` good**, `EXTRA_KEY`, `UNKNOWN_MARKER`, `READ_OR_DECODE_ERR` |

### SHA-256 Manifest (matches author)
- `bin/aletheion_exoskeleton_plugins.py`: `85a849f6be48204272eed23a8d125c7f90998c732ca12567c2c5aea628cc7a47`
- `bin/aletheion_hysteresis_governor.py`: `312cda38ba9ac2fcd0eff5299695b0d3104b6c9b34d9f5cb1f59d5c75afa6da2`
- `bin/hyperspheric-hud.py`: `5a2c44ac20e6f565e6b9e56f0cf75b0f5043d6517cea0deb4fb74d13b35b927b`
- `docs/HYPERSPHERIC_EXOSKELETON.md`: `112ce18ac1402fccf0b7ac6b92e0ef2bcb88794877aa66f3d91a2c7f967b46fb`
- `tests/test_hyperspheric_exoskeleton_r5.py`: `cbd9c4f2a8dc047a5e634884637baf5b1e83636e5c29fe7ee2b2b998699d8518`
