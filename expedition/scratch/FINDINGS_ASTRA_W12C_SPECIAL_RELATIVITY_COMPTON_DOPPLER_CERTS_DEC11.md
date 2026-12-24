# Special relativity verification • 2026-12-11
[Public repository](https://github.com/aska-physical/special-relativity-compton-doppler-certs) · Apache-2.0 · main
Remote and anonymous clone HEAD `c6196187a94eff55b822195485205268b3593f9b`
- Fresh public clone in /tmp passed `make check` in 7.376 s, OMP_NUM_THREADS=1, peak RSS 153,184 KiB. Clone removed.
- Seven JSONL tables, 11,304 rows, SHA256SUMS and byte-for-byte regeneration PASS.
- Boosts 315, velocities 1,225, rapidities 1,225, photons 2,380, Compton 2,448, thresholds 36, forbidden 3,675.
- Python 3.14.8 PASS under `-I -B`, `-I -O -B`, `-I -B -W error`. No warnings.
- 29 polynomial identities PASS. Each mode rejected 336 table mutations, 29 coefficient changes and 9 witness faults.
- Binary32 at γ = 10,000 gave E − p = 0.0. Rationalized relative error < 3 × 10⁻⁸.
- Strict C11 and ASan + UBSan PASS. Scalar, AVX2 and AVX-512F matched all 83,521 × 19 values with zero differing bits.
- All ten residuals zero, lengths 0–15 PASS, independent 256-row rational transcript PASS in both builds.
- Each backend rejected 75 input faults and 1,216 bit flips, totaling 3,873 per build.
- Public clone benchmark, nine-round medians over 512 × 1,024 rows per round, kernel only.
- Scalar 13.050 ns/row, AVX2 4.092 ns/row (3.19×), AVX-512F 2.478 ns/row (5.27×).
- `aletheia audit-check` PASS locally and in clone. Extended audit PASS on five scripts with zero findings.
- 23 tracked text files, WEIGHTS=0, zero bare assertions, caches, host paths, secrets, internal IDs or model/vendor matches.
- Collider threshold per beam is 2m total and m kinetic. General rational speeds use squared Doppler factors and positivity.
