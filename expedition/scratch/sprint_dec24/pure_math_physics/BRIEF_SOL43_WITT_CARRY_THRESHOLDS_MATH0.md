# Package Sealed Pure-Mathematics Study: Unrestricted Binary [16, 28] and Ternary [12, 32] Witt Carry Thresholds and All-Length Two-4D-Mode Vanishing

## Authoritative Inputs (Read In Full First!)
1. Primary verified report (binary `[16, 28]`, two-4D-mode all-length vanishing, ternary `[12, 32]`, order-5 min 36, ternary diagonal min 32):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra118_witt_carry_15_28_attack/ASTRA118_WITT_CARRY_15_28_REPORT.md`
2. Primary verified exact script (`440,893` lift tests, verified byte-identical 3-mode SHA `aa1d16b94f6d`):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra118_witt_carry_15_28_attack/verify_witt_carry_15_28.py`
3. Earlier verified lower-bound report (`[15, 28]` + `4×4×4` vanishing + `130,899` lifts; NOTE: OMIT the flawed order-7 claim flagged in the referee verdicts!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus113_witt_carry_frontier/OPUS113_WITT_CARRY_FRONTIER_REPORT.md`
4. Cross-family referee verdict (MUST close ALL 1 P1 + 3 P2s cleanly: fix stale verifier filename, explicitly document safe `iso(5)` under-reduction, add an explicit complete `L <= 15` shape-exhaustion table in `MANUSCRIPT.md`!):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/AUDIT_QWEN123_WITT_CARRY_16_28_VERDICT.md`
5. Mandatory external writing skill (`apros` — READ BEFORE writing `README.md` or `MANUSCRIPT.md`!):
   `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   Gate: `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md MANUSCRIPT.md`

## Mission
Build a completely self-contained, public, 9-file sealed pure-mathematics study bundle inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/binary_and_ternary_witt_carry_thresholds/`

Exact 9 files (NO extra files, NO `__pycache__`, NO `.pyc`):
1. `README.md`
2. `MANUSCRIPT.md`
3. `verify_witt_carry.py` (primary exact integer verifier)
4. `independent_oracle.py` (genuinely independent zero-shared-code exact oracle — NO typed lookup tables masquerading as derivations!)
5. `mutate_witt_carry.py` (strictly paired derivation-exercising semantic mutation + certificate-tamper + dynamic crash-accounting + live descendant-sleeper PID-death timeout-reaping suite!)
6. `verify_bundle.py` (self-contained verifier & resealer supporting `--root <dir> --check` and `--root <dir> --seal`)
7. `CERTIFICATES.json` (canonical exact integer certificates — zero JSON floats)
8. `BUNDLE_RECEIPT.json` (real measured timings & counts — zero hardcoded constant metrics)
9. `SHA256SUMS.txt` (LF-only SHA-256 manifest of the 8 other files)

## Mathematical Content (100% Sound, Honest Scope, Zero Unproved Claims!)
1. **Unrestricted Binary Witt Carry Lower Bound $16 \le L_2^* \le 28$:**
   - Explicit complete `L <= 15` shape-exhaustion table covering EVERY possible mode-dimension triple `(d_1, d_2, d_3)` and pair-rank configuration (closing `P2-3` from the referee report!), plus exact verification of pair ranks $\ge 11$ for `(4,5)` and `(5,5)` via the exhaustive `440,893` simultaneous mod-4 lift cover (and the earlier `(4,4)` / lower-length census), together with the explicit `28`-term binary witness!
   - Explicitly document why `iso(5)` under-reduction is sound (over-counting orbit representatives preserves exhaustiveness, closing `P2-2`).
   - Do NOT include the earlier flawed order-7 exclusion claim!
2. **All-Length Zero-Carry Theorem for Two 4D Binary Modes (`4 × 4 × k`):**
   - Full proof and exact finite orbit-cover certificate showing that every binary tensor cancellation with two modes of dimension $\le 4$ has zero Witt carry at EVERY length $L$ and arbitrary third dimension $k$.
3. **Simultaneous Order-5 Action on the Binary 5-Cube (Exact Minimum `36`):**
   - Exact averaging proof + complete invariant-form search + explicit `36`-term `5×5×5` nonzero-carry witness.
4. **Unrestricted Ternary Witt Carry Threshold $12 \le L_3^* \le 32$ & Exact Plane-Diagonal Minimum `32`:**
   - Exact mod-9 vs mod-3 prime-field Witt carry criterion, exhaustive unrestricted proof that $L_3^* \ge 12$, exact proof that diagonal ternary detectors with first dimension `3` have minimum **exactly `32`**, and explicit `32`-term witness. Clearly state that unrestricted ternary existence in `[12, 31]` remains open.

## Critical Engineering & Performance Requirements
- **Fast, Exhaustive, Independent Verification:**
  - Make sure `verify_witt_carry.py` executes the FULL exhaustive verification cleanly and fast (optimize pure-Python bitmask/integer loops so `--check` completes cleanly in reasonable wall time — target `< 240s` per full `--check` replay, or optimize bit-packing/BFS/orbit tables so it runs even faster!).
  - Make sure `independent_oracle.py` uses genuinely distinct exact algorithms (e.g., primal explicit mod-$p^2$ lifted cancellation / distinct solver ordering / direct tensor-sum carry verification + independent census arithmetic + independent explicit lift construction on sampled & boundary cases + independent brute-force orbit closure checks on small cases + full witness verification) — NEVER copy code or hardcode lookup answers!
  - Make sure `mutate_witt_carry.py` runs fast (`< 25s`) by targeting derivation-exercising paired semantic mutations (every mutant breaks a real mathematical derivation — carry formula, tangent span, pair-rank lift condition, averaging orbit sum, mod-9 carry criterion, witness cancellation — and is rejected with `crash_as_kill == 0`, verified alongside an intentionally wrong scorer control that counts crashes!).
- **Hardened Harness Standards (ZERO Gaps):**
  - 100% exact `int` / `from fractions import Fraction` arithmetic (zero floats, zero `ast.Pow`/`pow`, zero `import fractions`, strict `parse_float=reject_float` in JSON).
  - Live descendant-sleeper timeout-reaping control (`start_new_session=True`, `os.killpg`, spawn child -> grandchild sleeper, trigger timeout, confirm BOTH child AND grandchild PIDs are dead!).
  - Unresolved-component `os.lstat` path walk across all 4 entrypoints; pure-path `TMPDIR`/`TEMP`/`TMP` guard never writing inside `--root`; real `-O` parity inside `verify_bundle.py`; binary CRLF + digest-mismatch manifest controls.
  - Zero internal IDs (`ASTRA*`, `OPUS*`, `QWEN*`, `SOL*`, `LPI*`, `EXP-Q*`, `SOP-*`), zero vendor/model/CLI names, zero `/home/` paths, zero `math0#543` private cross-refs if not public URLs (if referencing prior work, describe mathematically cleanly without internal labels).
  - `apros --dupes --strict` MUST pass with `0 failure(s), 0 warning(s)` on BOTH `README.md` and `MANUSCRIPT.md`.
- **Final Seal & Replay:**
  - Run `--seal`, then 3-mode byte-identical stdout parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `--check` (`0B` stderr each), plus a `0444/0555` RO copy replay in `/dev/shm/ro_witt_check` (matching the exact same stdout SHA-256, then `chmod -R u+w` and remove `/dev/shm/ro_witt_check`), verify `sha256sum -c SHA256SUMS.txt` (`8/8 OK`), `PYCACHE=0`, and exact `9` files.
- Write a concise `<=26`-line receipt at:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/WITT_CARRY_16_28_PKG_RECEIPT.md`
  containing: exact theorems sealed, `apros 0/0`, `8/8 SHA`, 3-mode + RO copy shared stdout SHA-256 and wall times, mutation/crash-as-kill=0/sleeper-PID-death counts, and `PYCACHE=0`.
