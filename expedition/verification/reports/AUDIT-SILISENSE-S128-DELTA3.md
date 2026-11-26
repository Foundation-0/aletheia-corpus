# Cross-Architecture External Delta Audit Report — `AUDIT-SILISENSE-S128-DELTA3` (`Moissanite-Labs/silisense @ ec56e711`)

- **Audit ID / Queue Item:** `AUDIT-SILISENSE-S128-DELTA3` (`#3693` / `#3711`)
- **Commit:** `ec56e711cbb1adbd827d85e7b437504ac731d64e` (one DCO commit on `origin/main @ b1914770`; live `main` re-fetched in a scratch clone = `b1914770`, no drift; `DIRTY=0`, `PYC=0`)
- **Timestamp (UTC):** `2026-11-26T12:18:00Z`
- **External Collaborators & CLI Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `vibe 3.1.4` (`--model deepseek-v4-1-flash-1017`) -> **`NEEDS_FIX`** (receipt typing complete; residual value-regex gaps, one false positive, unpinned probe keys, doc nits)
  2. **Direct Router Verification** (below).

---

## 1. Overall Verdict: **NEEDS_FIX (minor)** — all DELTA2 blockers closed; residual energy-guard gaps of the same class as the sibling repos

### Closed (directly verified)
- **DELTA2 `B1`:** pair-list `metadata` (`[["mJ_per_tok",1.2],["avgPower",45.2]]`) with recomputed `result_sha256` -> `RECEIPT_METADATA_TYPE`; a good receipt still round-trips through `verify_bound_receipt`.
- **DELTA2 `B2`:** `metadata = [1,2] / "ab" / 45` -> `RECEIPT_METADATA_TYPE`; `repeat_values_q = None` -> `RECEIPT_VALUES_TYPE` (no raw exceptions).
- **DELTA2 `B3`:** `"45.2 W."`, `"45.2W!"`, `"W?"`, `"[W]"`, `"45.2×W"`, `"45.2-W"`, `"45.2 [W]"`, `"W: 45.2"`, `"45.2 kilowatts"`, `"45.2\u200bW"`, `"5 GW"`, `"15 watthours"` rejected; `0` false positives on `"5 ms"`, `"latency 12"`, `"ac"`, `"45 C"`.
- **DELTA2 `D1`:** reviewer confirmed the documented CLI runs, the `17/17` environment-key list matches `_ENV_REQUIRED_KEYS` exactly, and the thresholds `None`-vs-`null` wording is accurate.
- **Gates:** `2/2 merge-tree RC=0` (`origin/main`, `origin/pr-6`) and RC=0 vs live `main`; `7/7 OK ×3 -I` (stdout `0 B`); mutate `silisense/contention.py` **`145/145 = 100.0%`** (router default operator set; author reports `153/153`); `audit-check PASS` (`28` files); file SHA-256s match the author's manifest.

### Residual items
1. **`R1` Value-guard gaps (top-level `has_forbidden_energy_key({"note": v})`, directly reproduced):** `"5 kilo watts"`, `"5–W"` (en dash), `"12·W"` (middle dot), `"joules per token"` accepted. Reviewer additionally reports `"5 TW"`, `"5 PW"`, Greek/Cyrillic homoglyph units and keys (`"45.2 ω"`, `"ԝatt"`, `"еnergy"`) accepted, and notes that under `metadata` the token layer catches some of the R1 forms the regex misses (`contention.py:151-160`, `:240`).
2. **`R2` False positive (reviewer):** any `metadata` string containing a bare `w` token is rejected (`"bench w/ perf counters"`), because `"w"` is in `FORBIDDEN_ENERGY_KEYS` and is matched on values under `metadata` (`contention.py:45`, `:277`).
3. **`R3` Probe key set unpinned (reviewer):** `verify_live_probe` (`contention.py:1413-1445`) does not pin a probe key set (unlike `RECEIPT_KEYS`), so an extra top-level text field verifies once `probe_sha256` is recomputed — combined with `R1`, a claim can ride along.

**Recommended closure (one pass):** adopt `verification/reports/REFERENCE-ENERGY-CLAIM-GUARD.md` for string values (router-tested `61/61` bad / `50/50` good, incl. `w/` and identifier controls), drop bare `w`/`j` from value-side token matching, and pin the probe key set.

### Advisories
- `docs/HOST_CONTENTION_CONTROL.md:17` documents `COMPARE_BAND_MISMATCH` but not the default `COMPARE_THRESHOLD_MISMATCH` (`:1170`).
- `--verify-probe` prints `PASS` / rc 0 even when the probe's own `band_separation_verified` is `false` (`:1463`); `--repeats 2` raises an uncaught typed error (traceback) instead of a clean CLI failure.
- Bare unit-first tokens like `"W12"` are treated as identifiers by the reference guard (ambiguous with `W10`, `J2000`); not required.

### SHA-256 Manifest (matches author)
- `README.md`: `10ec9e96fae7d82cee05178673411400bedaf727f7030c607be8916539048f19`
- `docs/HOST_CONTENTION_CONTROL.md`: `483c4f8b6cc7ab72be85f3fbda7674944569388bcca3bc670a1153f163880c6f`
- `silisense/__init__.py`: `5e7677efe1b1a835ce98b258009895a602c4599f7c109f8c82e176852fead07e`
- `silisense/contention.py`: `5e5a378d0af88a7f0edb72dfcc46463bd860ce464c4a9fee2cc7a20d92f2572d`
- `tests/test_contention_sentinel_r5.py`: `5ecedcccfb6711b7a87343f11d6f19a2282adaa830403e6c8e112325006e77dc`
