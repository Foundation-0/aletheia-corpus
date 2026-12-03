# REVIEW-SILICONCORDAT-LOOM-HERMES — Independent Cross-Family PR Verification of `siliconcordat/loom` (`hermes v0.23.4`)

- **Date:** 2026-11-25T08:58Z
- **Reviewer:** Nous Research **Hermes Agent** (`hermes v0.23.4`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `git status` clean)
- **Target:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/siliconcordat-loom-hardening/` (`HEAD d2b602d7e998a86c54b16e999cefb51ab68f3e20`, `4 files, +250/-13`)
- **Verdict:** **`APPROVE`** — `23/23` live tests passing (`-I -B`, `-I -O -B`, `-I -B -W error`), `P0-7/T10` (non-vacuous per-bank RMSNorm bleed + global-norm mutation kill) and `P1-8/T11` (128-bit 32-hex JSON-framed capability tags + strict manifest validation) genuinely closed and live-probed. Three minor non-blocking nits noted (`docs/05:40` cross-ref Section 4.2 vs 4.3, extra top-level manifest keys accepted, colon-zone delimiter test width-vs-framing precision).

---

VERDICT: APPROVE (no blocking defects). P0-7/T10 and P1-8/T11 are genuinely closed and mutation-killed; three non-blocking nits remain.

READ-ONLY POSTURE
- PYTHONDONTWRITEBYTECODE=1 exported; all runs used python3 -I -B (and -O / -W error).
- HEAD verified d2b602d...; diff vs origin/main = 4 files, +250/-13, as stated.
- git status --porcelain clean after all runs; no repo files created/modified. (One final combined check command was blocked by the sandbox before execution, so `git diff --check` and the explicit `__pycache__` scan were not run; the clean-status check did complete.)

LIVE TEST COUNTS (all exit 0)
- scripts/verify_lattice.py  -I -B: 4 tests, OK (0.112s)
- scripts/verify_convergences.py -I -B: 3 tests, OK (1.695s)
- scripts/verify_math.py -I -B: 7 tests, OK
- scripts/test_hardening.py -I -B: 9 tests, OK; also 9 OK under -I -O -B and -I -B -W error
- Total: 23 tests passing. (Module-style `python3 -I -B -m unittest scripts/...` fails because -I drops CWD; direct script invocation is the supported path per each file's header.)

1. P0-7 / T10 — CLOSED, non-vacuous
- verify_lattice.py:247 defines r_slot_strong = [2.0,-1.5,1.0,-1.0]; :262-268 now feed the FULL concatenated state [r_base, r_slot] with explicit bank sizes (d_base,d_slot) into per_bank_rms_norm (:86-106), so the slot really enters the "on" branch. Live probe: slot_off_norm = 0.0, slot_on_norm = 1.999995..., base slice byte-identical off vs on.
- verify_lattice.py:651-655 assert global bleed > 0.15, predicted match, slot norm > 1.0, perbank bleed == 0.0. Live: global_bleed = 0.24774233127957745; predicted = 0.24774233127957757 (agrees to ~1e-16, well inside places=12); perbank_bleed = 0.0 exactly.
- Mutation kill exercised live: patching per_bank_rms_norm -> global rms_norm drives perbank_bleed to 0.24774233127957745, failing test_1; the kill test is committed at test_hardening.py:37-49.
- Fail-closed guards: rms_norm :73-83 (empty, bool/non-finite/non-positive eps, bool/non-finite entries); per_bank_rms_norm :92-100 (empty bank list, non-positive/non-int/bool bank size, size-sum mismatch); compile_deterministic_l0_cartridge :480-485 (allow_nan=False). Tested at test_hardening.py:51-68; zero bare asserts verified by test_hardening.py:147-154 and -O reruns.

2. P1-8 / T11 — CLOSED
- verify_convergences.py:26 CAPABILITY_TAG_HEX_LEN = 32; :133-146 uses canonical JSON array framing [manifest_hash, z_idx, z, mask] with separators and allow_nan=False, truncated to 32 hex (128-bit). Old code used f"{hash}:{z_idx}:{z}:{mask}"[:16]. Doc updated at docs/05:40.
- Width pinned in tests: verify_convergences.py:688-693 and test_hardening.py:74-88 (assert constant ==32, len(tag)==32, lowercase hex, 5 unique, all tags rotate on manifest mutation). Truncation mutation is therefore killed.
- Strict validation :38-81: _is_sha256_hex rejects malformed SHA; duplicate zone/adapter, key-set mismatches, and bool/float/2/-1/"1"/None precedence all rejected (type(val) is not int at :80 kills bool precedence, which `val not in (0,1)` previously allowed). NaN/Inf rejected via canonical_sha256 allow_nan=False (:33-35; verified by test_hardening.py:141-144 and live probe with NaN in zone_predicates -> ValueError).
- Manifest tests at test_hardening.py:103-144 cover the stated cases.

3. REMAINING NITS (non-blocking)
- docs/05-spliceware-algebra-and-convergences.md:40 says the 64-bit 2^32 collision floor is "noted in Section 4.2", but Section 4.2 (lines 158-161) is about wire dialects; the 64-bit collision evidence is in Section 4.3 (docs/05:163-169, especially :168). One-word cross-reference fix.
- verify_convergences.py:47-54 accepts extra TOP-LEVEL manifest keys silently (live probe: adding "evil":123 still compiles, only changing manifest_hash). Nested extra/missing keys are rejected, so the commit's stated scope is met, but "strict" allowlisting of top-level keys is not implemented. Missing top-level keys raise KeyError rather than ValueError — still fail-closed.
- test_hardening.py:90-101's colon-bearing-zone test does not actually kill a delimiter-framing mutation when width stays 32: with z_idx in the old f-string, the two tags stay distinct and 32 hex even under the reverted framing (live probe confirmed old f-string [:32] tags distinct). The JSON array framing is still a correctness/defense-in-depth improvement; the delimiter-mutation kill claim is stronger than the test demonstrates.

No regression found in verify_math.py (7/7 OK) or in the untouched parts of both verify scripts.
