# Tokenization and automata certificates

[Public repository](https://github.com/Moissanite-Labs/tokenization-automata-certs) · Apache-2.0 · clean main
Local and remote commit `c2a01f2d09174c3bd9777b5e3b1d0361067c81f5`

- Verified 398 records (1 rule table, 388 BPE, 3 DFA, 3 prefix, 3 obstruction).
- All 37 tests passed in each of three isolated Python modes. All 13 scripts passed parity.
- Killed 136/136 executable mutations and rejected 640/640 corruptions in each mode.
- BPE round-tripped 9,639 bytes into 7,658 canonical IDs with zero differences.
- Ranking bc before ab breaks the split at ab|c and prevents rule 258 from firing on bytes.
- Healing !a restores two one-byte suffixes. Cycles and duplicate rules were rejected.
- DFA proofs covered 23 live states of 26 and 660 enabled edges of 7,254. Forged bit 262 for 1e+- failed.
- Huffman Kraft sums were 1. Structured, pseudorandom and dyadic rates were 80/21, 8173/1024 and 7/4 bits/byte.
- Dyadic entropy equaled 7,168 bits. Witnesses include Kraft mass 5/4 and 010 decoded as 0|10 or 01|0.
- Scalar, AVX2 and AVX-512F agreed bit for bit. Scalar C won both BPE trials.
- Scalar BPE reached 122.67 and 327.84 MB/s, 283.67× and 94.30× the Python heap on mixed and binary inputs.
- AVX2 scan and AND reached 65.07× and 1.73× scalar speed. DFA lift reached 310.43 million state/token pairs/s.
- Peak RSS was 135,412 KiB for build/check and 45,204 KiB for the benchmark. OMP_NUM_THREADS=1, WEIGHTS=0.
- audit-check PASS, including the separate 13-script run. Zero leaks, bare assertions or bytecode caches.
- All 20 hashes passed. The manifest excludes itself.
