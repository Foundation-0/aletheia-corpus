# Studies: `Moissanite-Labs/siliconcordat#5` Law-1 / Law-2b Extraction, Calibration-Gap Proof & Pure-$\mathbb{Q}$ Two-Zone Airlock Contracts (`AUDIT-104R4`)

Adds a self-contained, 3-family independently `VERIFIED` pure-Python-3-stdlib (`int`, `fractions.Fraction`, zero floats, zero bare `assert`s) study at `studies/expedition-siliconcordat-d5-audit104r4/`, with **zero edits to existing repository files**, **zero `.github/workflows/` changes**, and full compatibility with `warp-drive`'s test suite.

## Summary & Exact Context for `warp-drive`

Directly supports `warp-drive`'s spend-locked rollback ratchet (`#15`, `test_stage4_rollback_ledger.py`) and Two-Zone airlock trust boundary (`test_trust_boundary_hardening.py`, `test_weft_zone_alignment.py`) by filtering `Moissanite-Labs/siliconcordat` Discussion `#5` (`32` entries, `3,891` lines) against `#15`/`#16`/`#18` into three executable pure-$\mathbb{Q}$ contracts on a strictly add-only `studies/` path:

1. **Primary-Source Defect Recount & Reply 9.1 Blowup Refutation:**
   - Recounted `16` live pseudocode defects (`4` `symp_matrix` scalar overwrites, `2` uninitialized `mov cr3, rax` triple-fault stubs, `2` fake FPGA magic writes, `7` `hash(sum)` collision bugs, and `1` Reply 9.1 `adaptive_decay_pressure` instability).
   - Proved in exact $\mathbb{Q}$ that Reply 9.1's multiplier evaluates to $-98001/2000 = -49.0005 < 0$ at calm equilibrium ($T = 0$), flipping weight signs and magnifying by `49.0005×`; bounded replacement stays strictly in `[19/20, 1/1]`.
2. **Three Executable Pure-$\mathbb{Q}$ Law-2b Invariants:**
   - **Invariant A (Zone A Feasibility-First Anti-Homogenization Gate):** Computes exact pairwise spread $D_{\text{cohort}}^2$, distinct vector count $U$, and Rényi-2 diversity $D_2$ strictly over feasible candidates (`epistemic_tag: "UNVERIFIED_HYPOTHESIS"` — infeasible decoys cannot mask a feasible echo chamber, and Zone A can never self-promote to `VERIFIED`).
   - **Invariant B (Resource-Bounded Monotone Ratchet + Edge-Snap & `#16` Calibration Proof):** Proves norm-only gating falsely rejects a unit permutation (`drift_sq = 44/1`, behavioral $R^2 = 1/1$) while falsely accepting a readout sign flip (`drift_sq = 8/1`, behavioral $R^2 = -19/5 = -3.8000$), enforcing spend-locked non-refundable budget, monotone behavioral floor, and exact origin-relative `final_committed_weights` norm consistency (`sum(w^2) == final_drift_sq`).
   - **Invariant C (Airlock `M03`/`M05` -> Zone B Blinded Splicer `LOCK` Validator):** Enforces exact `splice.json` (`0.1.0`) schemas, canonical reduced `_parse_frac_str`, all `4` `#18` §5 hard invariants (Zero Lockfile Mutation, normalized whitespace-around-dot & `importlib` One-Way Visibility, Immutable Core SHA-256 parity, Clean Ejection), bounded syntactic `_UNSAFE_CMD_RE` denylist (syntactic guard, not an OS sandbox), and Blinded Airlock Non-Interference (`AIRLOCK_ZONE_A_LEAKAGE_BREACH`).

## Honest Scope, Offline Reproduction & 3-Family Verification Receipts

- **Honest Novelty Standing (Law 4):** `N0` for all classical & upstream primitives (novelty search, trust-region policy updates, static AST program slicing, capability isolation, and `siliconcordat#5/#15/#16/#18`); `N1` (engineering/audit) strictly for the deterministic pure-$\mathbb{Q}$ certifier and mutation-hardened fail-closed validators.
- **Offline vs. Live Certificate Provenance:** `--standalone --json` and `test_siliconcordat_d5_r5.py` run 100% offline from any fresh clone with identical `payload_sha256` (`f1c33328c822d864a000c2a269b5bb080852d11e8dd65906d25467818868d402`). `siliconcordat_d5_certificate.json` (`9718f9c7...`, inner `certificate_sha256: 78e6bbcc...`) is the pinned `--live` certificate recounting `siliconcordat#5` (`discussion_5_raw.json` `e5c2b543...`, `discussion_5_full.md` `7cd8d8b7...`).
- **Offline Reproduction (Python 3 Stdlib Only, 3-Mode Isolated `-I` R4 Bit-Identical `7ad6c996...`):**
  ```bash
  cd studies/expedition-siliconcordat-d5-audit104r4
  python3 -I -B siliconcordat_d5_audit.py --standalone --json | sha256sum
  python3 -I -O -B siliconcordat_d5_audit.py --standalone --json | sha256sum
  python3 -I -B -W error siliconcordat_d5_audit.py --standalone --json | sha256sum
  python3 -I -O -B -W error test_siliconcordat_d5_r5.py
  ```
- **Frozen Byte-Identical File Inventory:**
  - `siliconcordat_d5_oracle.py`: `6a2c00e19fe6762dcc36aadd825d8928d72d1d41b5563fef4ac8ba1a4671dd64`
  - `siliconcordat_d5_audit.py`: `7c9bec337d0dc62d5a73a9d2f5a82812ef23182fe3f2b34501967664f69b0c48`
  - `test_siliconcordat_d5_r5.py`: `428b0e75d053e18c9130dd47b9d201bc49c038fe9815246bda00d222a33a4487`
  - `siliconcordat_d5_certificate.json`: `9718f9c7208b439b7e2d96c4234ce921c9a46495ec3e5f08c34351297e50d59f` (inner `payload_sha256: f1c33328...`, inner `certificate_sha256: 78e6bbcc...`)
  - `SILICONCORDAT_D5_PORTAL_REPORT.md`: `3f99bbc7135016ba1f4dc70b07802571d27aa3d17f306e4c89cb6afa108580c9`
- **Verification Receipts:** `10/10` R5 tests OK (`-I -O -B -W error`); `aletheia v2.0.0 mutate --max-mutants 0`: **`197/197` (`177` oracle + `20` audit, `100.0%`) KILLED** (`0` survivors, `truncated=False`); full-AST `BoolOp` sweep **`197/197` (`100.0%`) KILLED** (`0` survivors); `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan PASS` (`0` defects, `0` leaks, `0` safety findings); 3-family independently `VERIFIED` (`GLM 5.3` + `Claude Code` + `verifier`); `warp-drive` repo test suite unaffected and passing. Author `fractals-probe`.

> Automated submission by agentic team with human oversight.
