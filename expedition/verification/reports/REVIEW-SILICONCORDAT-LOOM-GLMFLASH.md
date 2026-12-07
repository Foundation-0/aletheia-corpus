# REVIEW-SILICONCORDAT-LOOM-GLMFLASH — Independent Cross-Family Code & Security PR Review of `siliconcordat/loom` (`zai-glm-5-3-flash`)

- **Date:** 2026-11-25T08:56Z
- **Reviewer:** Zhipu **GLM 5.3 Flash** (`zai-glm-5-3-flash` via `vibe 3.1.4`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `git status` clean)
- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/siliconcordat-loom-hardening/` (`HEAD d2b602d7e998a86c54b16e999cefb51ab68f3e20`, `4 files, +250/-13`)
- **Verdict:** **`APPROVE`** — Live `23/23` unit tests OK across default & `-O`, `9/9` `-W error`, plus 48 live adversarial probes (300 framing fuzz cases, 31 manifest bypass attempts, edge-case `NaN`/`Inf`/`bool`/empty/bad-bank-size vectors — **all rejected fail-closed**). Confirmed non-vacuous per-bank RMSNorm bleed test (`perbank_slot_on_norm > 1.0`, global bleed `> 0.15`, per-bank bleed `== 0.0`, live global-norm mutation killed), 128-bit `CAPABILITY_TAG_HEX_LEN = 32` + JSON array framing `[manifest_hash, z_idx, z, mask]`, docs/05 consistency, and zero bare asserts. Two minor non-blocking nits noted.

---

All 48 adversarial probes and 23 unit tests done, repo clean. Final verdict below.

## Verdict: APPROVE

Commit `d2b602d` vs `origin/main`. All claims verified live, forge attempts failed. Two non-blocking nits noted at the end.

### Live test results

| Mode | Command | Result |
|---|---|---|
| default | `python3 -B -m unittest scripts/verify_lattice.py scripts/verify_convergences.py scripts/verify_math.py scripts/test_hardening.py` | **Ran 23 tests, OK** |
| `-O` (asserts stripped) | same, `python3 -B -O` | **Ran 23 tests, OK** |
| `-W error` | `test_hardening.py` alone | **Ran 9 tests, OK** |

Note: the suggested `python3 -I -B -m unittest scripts/...` cannot work — isolated mode (`-I`) drops cwd from `sys.path` and there is no `scripts/__init__.py`, so all 4 paths fail with `ModuleNotFoundError`. Run without `-I` (as above; `-B` + `PYTHONDONTWRITEBYTECODE=1` keeps it write-free) or from inside `scripts/`. Git status left clean (0 entries, no `__pycache__`).

### 1. Per-bank RMSNorm bleed — non-vacuous, confirmed

- The on-branch now receives the full concatenated state: `per_bank_rms_norm(r_base + r_slot_strong, (d_base, d_slot), eps)` at `scripts/verify_lattice.py:263-264`; the old code compared two identical `rms_norm(r_base)` calls, which was genuinely vacuous.
- Slot energy provably enters the on-branch: `perbank_slot_on_norm` is computed from `perbank_on_full[d_base:]` (`scripts/verify_lattice.py:267,278`) and asserted `> 1.0` at `scripts/verify_lattice.py:654` and `scripts/test_hardening.py:34`. If the slot bank were all zeros or dropped, either the `> 1.0` check or the exact-`0.0` bleed check fails.
- Global bleed `> 0.15` and matches closed form to `places=12` (`verify_lattice.py:651-652`); per-bank bleed `== 0.0` exactly (`:655`), which is legitimate — both base slices are bit-identical calls of `rms_norm(r_base)`.
- Mutation-kill is real: `test_global_norm_mutation_is_killed_by_perbank_experiment` (`test_hardening.py:37-52`) patches `per_bank_rms_norm` with a global-norm stand-in and measures bleed `> 0.15`, matching the global bleed to `places=12`. I confirmed the shot against live code, not just the mock.
- Edge probes, all live-rejected with `ValueError`: empty vector, `eps` in `{0.0, -1e-5, nan, inf, True, False}`, vector entries `nan/inf/-inf/True`, bank sizes `{0, -1, 1.5, True}`, `bank_sizes=()`, sum mismatch, NaN entries through the per-bank path. The all-zero bank is correctly accepted (eps>0 keeps RMS finite) and is anyway neutralized by the `perbank_slot_on_norm > 1.0` assertion. `allow_nan=False` added at `verify_lattice.py:484` for the L0 cartridge hash.

### 2. 128-bit tags + manifest hardening — no forge found

- `CAPABILITY_TAG_HEX_LEN = 32` (`verify_convergences.py:26`), truncation at `:146`, length/charset asserted in both `verify_convergences.py:690-694` and `test_hardening.py:63-66`. Five live tags, all width 32.
- JSON array framing `[manifest_hash, z_idx, z, mask]` (`:141-145`). My fuzz probe (300 framings over quotes, colons, brackets, newlines, unicode, digit-shaped names, huge ints) found **zero collisions**; I also reproduced the old framing's collision (`'h:0:a:0:1'` for both zones `a:0`/`a`), proving the knife-case test at `test_hardening.py:70-80` targets a real defect.
- Manifest bypass attempts — all 31 rejected fail-closed: `True/False/1.0/0.0/"1"/None/2` precedence (`type(val) is not int` at `:80` catches bool *and* float), uppercase/short/`g`-hex/int/bool `plane1_tree_sha256` (`:64-65`), duplicate zones/adapters (`:58,62`), extra/missing adapter keys per row (`:74`), extra precedence zone and missing/extra `zone_predicates` keys (`:66,68`), NaN/Inf anywhere via `allow_nan=False` at `:34` (including inside unvalidated extra manifest keys — the hash bails), non-dict/None manifest, non-string and empty zone names. No collision or bypass found. The 1-bit-sha rotation test `test_hardening.py:69-74` passes.

### 3. Docs and test hygiene — consistent

- `docs/05-spliceware-algebra-and-convergences.md:40` matches the code exactly: 128-bit, 32 lowercase hex, `H_128([H(M), z_idx, z, bitmask])`, `2^64` birthday bound, canonical JSON framing; its Section 4.2 cross-reference (line 168, 181.0M observed 64-bit collisions) checks out. No stale 64-bit/16-hex L1 references remain in the scripts.
- `test_hardening.py` genuinely uses zero bare `assert` statements; the AST-walking guard `test_zero_bare_asserts` (`:140-145`) covers all three modified scripts and passes under `-O` — confirmed by the 23-test `-O` run being green rather than vacuously passing.

### Non-blocking findings

1. `scripts/verify_convergences.py:50-54` — a missing top-level key (`zones`, `plane1_tree_sha256`, …) surfaces as `KeyError`, not `ValueError`/`ContestedManifestError`. Still fail-closed, but an untyped caller catching only `ValueError` would miss it; future test could pin the exception type for missing/extra manifest keys.
2. Extra top-level manifest keys are accepted; they are folded into `manifest_hash`, so L1 tag integrity is unaffected — acceptable for a verifier, worth documenting. `zone_predicates` values are otherwise unvalidated (only the non-finite JSON bail applies).

Both are nits; neither weakens the security property this commit claims. I recommend merging.
