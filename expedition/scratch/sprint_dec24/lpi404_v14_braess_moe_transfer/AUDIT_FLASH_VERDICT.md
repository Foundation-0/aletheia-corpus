# Blinded Independent Verification Audit — LPI404 v14 Braess/MoE Transfer

VERDICT: PASS_WITH_FIXES

Auditor role: independent adversarial verifier. All builds/replays ran in the isolated
snapshot `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_lpi404_braess_moe/pkg/` (SSD, TMPDIR redirected);
the source deliverable was never modified. Zero shared code with `pkg/` in the statistical
audit; the Lean axiom audit used an independently written parser, not `Check.lean`/`check.sh` logic.

## 7-Point Summary

| # | Checkpoint | Result | Evidence (exact counts / exit codes) |
|---|---|---|---|
| 1 | Pre-audit checksums & cleanliness | PASS | `sha256sum -c SHA256SUMS`: 36/36 OK, 0 FAILED; 0 `.lake`/`__pycache__`/`.pyc`/`.html` in source and snapshot |
| 2 | Static hygiene & leak scan | PASS | `ast.Assert` total = 0 across 4 `.py` files; 0 hits for `/home/`, usernames, U+2014, `LPI-`/`SOP-`/`EXP-Q`/`Track S`/`CS-`/`AUDIT-`/`WHY_PEEL`/`WhyPeel`/`why_peel`, `\bV1..V20\b`, model/vendor/CLI names (patterns sanity-tested) |
| 3 | 3-mode Python parity & exact replay | PASS | All 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) x 4 scripts (oracle, study, replay --audit, replay full, check_modes): exit 0, stderr 0 bytes, identical stdout SHA-256 across modes; 10/10 CSVs byte-identical across modes and vs shipped files; `mode_checks.json` fully consistent; oracle stdout == `oracle_replay.txt`; `PREREGISTRATION.sha256` == `sha256sum PREREGISTRATION.json` (`66229f2d…8037f`); replay: "Holm rejections 14", "Oracle and all CSV files match". `study.py` reviewed: seeds only from preregistration, all arms share batch/order/uniforms per seed (paired, no budget asymmetry), family checked against spec, exact `Fraction` arithmetic — no leakage/tampering found |
| 4 | Lean 4 Init-only formal verification | PASS | All imports `Init`/`GridResilience.*`/`Transfer` only; 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`Float`/`Mathlib`; `bash lean/check.sh` exit 0, 0 warnings, `lake build --wfail` + `leanchecker --fresh Transfer` pass; fresh transcript byte-identical to `lean_replay.txt`. INDEPENDENT audit (own namespace parser + own `#print axioms` file, `lake env lean` exit 0): 206/206 theorems found, 24 in `Transfer`, 0 missing, 0 extra, 0 `sorryAx`, axioms only within {propext, Classical.choice, Quot.sound} (196 use all three, 5 propext only, 5 axiom-free) |
| 5 | Independent zero-shared-code statistical spot-audit | PASS (1 wording note) | Standalone stdlib script, 126/126 checks PASS, exit 0: 16 exact paired sign tests recomputed from `pairs.csv` — 14 Holm rejections (12 support, 2 reverse: D01, D04), 2 all-tie (A04, D05), unanimous signs, raw p = 1/32768, Holm-adjusted = 1/2048 exactly; routing (p99 1.4498→1.7958; 16.43%/16.43% drops; pricing 0% @ p99 1.5000; hot 0%; thermal 8.28%, oracle 0%; loss 3→14/5; safe flow 11/5→11/6 exact); outages (guided 100% vs uniform 75.12%; tight=floor(2/5·full) verified 40%; shed 89.61% vs guided 65.625%; greedy blackouts ≤2 rounds, 0 guided full blackouts /336; 2-vs-3-round witness confirmed in oracle); heads (resistance 0/384 errors, spectral 71, frobenius 78); phase (44/25 missed lock 16/16, all residuals > 1e-5); drift (gd 320/320, HB 64/114, noisy 49→114 clip / 126 Adam / 0 RMSProp); integral (40/80 both, boundary step-6 = 4218015/8388608 > 1/2 recomputed exactly); N0/N1 attribution present, all N2 mentions are negations. Extra spot-checks vs report: B02 68.99%, B04 24.88%/0%, C01 18.49%, C02 20.31%, 710/4310 and 797/9611 token counts, means 1.4490/1.4428, all four reserve budget ranges — all match |
| 6 | External prose gate | PASS | `verify_apros_gate.py --dupes --strict` on FINDINGS.md, README.md, BRAESS_MOE_TRANSFER_REPORT.md: each exit 0, "0 failure(s), 0 warning(s)" |
| 7 | Post-audit cleanup & source integrity | PASS | Snapshot removed completely (see below); source `sha256sum -c SHA256SUMS` re-verified 36/36 OK, 0 FAILED, 0 build artifacts, file mtimes unchanged (pre-audit) |

## Defects

1. MINOR (wording, not data): `FINDINGS.md:12` — "At 600 tokens … the busiest worker crossed 11/10."
   At exactly N=600 the busiest worker's slot utilization is 360/330 = 12/11 ≈ 1.0909, which does
   NOT exceed 11/10 = 1.1. The claim holds only under the load-growth reading (360/300 = 6/5 = 1.2 > 1.1)
   or for central thermal batches (6/16 seeds exceed 11/10, max 123/110 ≈ 1.118). The detailed statement
   in `BRAESS_MOE_TRANSFER_REPORT.md:56` ("moves from 300 to 360 requests against 330 slots") is exact
   and matches `routing.csv`. Suggested fix: reword FINDINGS.md:12 to "the busiest worker rose from
   300 to 360 requests against 330 slots" or "to 12/11 utilization".

No other defects found. No data, code, proof, or statistical integrity issues.

## Notes (not defects)

- Percentages in the docs use round-half-up on exact halves (65.625→65.63, 15.625→15.63, 35.625→35.63,
  20.3125→20.31); internally consistent with the exact `Fraction` values in `primary.csv`.
- `lean/check.sh` was run once as instructed; it internally invokes `leanchecker --fresh` (not `--help`).
- My independent audit artifacts (`audit_axioms.py`, `independent_stat_audit.py`, `AuditIndependent.lean`,
  mode-run outputs) lived only inside the snapshot and were removed with it.

## Ship recommendation

Ship after the one-line wording fix at `FINDINGS.md:12` (busiest-worker "11/10" claim); all empirical,
replay, formal-verification, hygiene, and prose gates otherwise pass with exact counts — the deliverable
is otherwise sound and reproducible byte-for-byte.
