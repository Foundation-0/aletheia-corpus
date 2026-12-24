# Gradient checkpoint and AD certificates — 11 December 2026

[Public repository](https://github.com/Moissanite-Labs/gradient-checkpoint-ad-certs) · Apache-2.0 · main
Commit `0314979645654294d6960a575ce0e2becb9b66e9` verified against a fresh clone.

- All 1,331 records reproduced byte for byte. SHA256SUMS verified all 22 other tracked files.
- All 34 Python tests and 3,456 native cases passed. Address and undefined-behavior sanitizers passed.
- Killed 136/136 source mutations. Rejected 7,986/7,986 record corruptions and 9/9 malformed streams.
- All 80 JVP/VJP pairs matched exact Jacobians across five DAG families. Every adjoint residual was zero.
- All 64 contiguous partitions of seven examples preserved the gradient sum (56/3, −49/2) and mean (8/3, −7/2).
- All 1,024 Revolve plans matched both exhaustive DP optima, slot bounds and full-tape gradients.
- Counting the initial state as one slot, 128 steps cost 8,128 extras with one slot and 329 with eight.
- At 64 steps and eight slots, uniform spacing cost 150 extras versus 137 optimal.
- A stale square changed the pairing from 32 to 40. Equal weighting of groups of 1 and 6 gave (1057/72, −77/12).
- In 32 difference records, both slopes vanished at binary32 h=1e−8 and binary64 h=1e−15 despite distinct inputs. Exact slope 9/8.
- All 128 fixed-point reference vectors agreed bit for bit with scalar, AVX2 and AVX-512F full tape and replay.
- Four-slot C11 replay at length 128 and batch 1,024 measured 164.86, 527.00 and 466.06 million original lane-steps/s respectively (1×, 3.20×, 2.83×).
- Peak RSS was 153,740 KiB for the largest process in a clean make check, 27,824 KiB for tests and 17,884 KiB for verification.
- Single-threaded with OMP_NUM_THREADS=1 and WEIGHTS=0. Clean tree, no bytecode artifacts.
- aletheia audit-check PASS. All 12 Python files passed all three isolated modes. Safety and host-hygiene scans passed.
