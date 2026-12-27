# Wave 10 silic0n Hardening: PR 14 + PR 12 Closure

## PR 14 (async-vlsi-interconnect-pareto): N1 and N2 wording fixes
- Commit: `a37681c09888f01cd91e98d50ab5c9fecb3d82b8` (pushed to `feat/async-vlsi-interconnect-pareto`)
- N1: `lambda > 0` and `D <= 1+2*lambda` hypotheses added at README.md:37, FINDINGS.md:13, THEOREMS.md:74; lambda=0 counterexample (5-of-27 wins, alpha=185991/32768) recorded in all three files.
- N2: clean consumer-rejection race (width-40 pulse, seed 1013, byte 0xe2, wire 3, t0=979: 9/19,968 runs) noted in verify_codec_faults.py U3, README.md Limits, THEOREMS.md section 8.
- ZERO RTL changes: `async_codec_ref.sv` (d631a516...) and `async_codec_netlist.json` (931426bc...) byte-identical.
- SHA256SUMS: 13/13 OK. 3x R4 stdout: `49b4596d21181a4cd4d8c55da7a3b05b1f3adf9a314001a33ce93b97536b169a` (byte-identical, unchanged). codec_faults.out re-sealed: `7d89bc478e1249b0350d2eca1367b383e9dbfd572c57961850830b44c914ae73`.
- Bare asserts: 0. apros gate: 0/0 pre-post and live read-back.
- Comment: https://github.com/Foundation-0/silic0n/pull/14#issuecomment-8109454464 (footer already on thread, not duplicated).

## PR 12 (tfp6-s8-weight-to-wire): input validation, negative control, README
- Commit: `2ce9006506cd2b31213b7fa15756cbe53020e10c` (pushed to `feat/tfp6-s8-weight-to-wire`)
- optimize_embedding: explicit TypeError/ValueError guards replace require() for all inputs. 13 malformed cases covered: lam_opt NaN/+inf/-inf/negative/float/bool; 64 words at width 8 with non-S8 0x05; 68 S8 words at width 9 or 64; dict histogram; histogram with NaN; histogram with bool; boundary="no". Width-8 enforces exact S8 membership; 68-word requires width 8.
- Negative control fixed: 68 words (was 65) with out-of-range 256, so range check fires.
- README.md:56 updated to Python 3.10+ (for int.bit_count).
- Regression tests: 13 malformed + 1 negative control (68-word) + 4 pre-existing = 18 total for optimize_embedding, all raising cleanly.
- Bare asserts: 0. Payload SHA256 unchanged: `e488f64979bffc11450eec12015db95c0f4411325e4aa583b571f026623bf91d`. 3x R4 stdout byte-identical: `a519d8759a22a1cdf3168183d2b625c9da4ec9e3a58dc320fdfb4ff2c13722aa`. SHA256SUMS: 3/3 OK. ./check.sh ALL_CHECKS_PASS=1.
- apros gate: 0/0 pre-post and live read-back.
- Comment: https://github.com/Foundation-0/silic0n/pull/12#issuecomment-8109506329 (footer added, none existed).
