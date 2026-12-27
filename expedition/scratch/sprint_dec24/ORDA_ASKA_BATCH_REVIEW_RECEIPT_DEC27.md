# ORDA-ASKA Batch Review Receipt — 27 Dec 2026
Verifier: ahrazzle (x86_64 Linux, no GPU, no Lean builds). No prior ahrazzle review at any head SHA. All 4 PR bodies already carried the automated-posting footer; comments omit it (once-per-thread).

## 1. weft-loom#59 — PASS
URL: https://github.com/Moissanite-Labs/weft-loom/pull/59
SHA: 4e62955b1f5f2463522ee24984b696a6849748e8
Key: 3-mode parity 867b90b1…; 21,600 frames; 48/48 faults + 48/48 twins / 37 codes; zonotope 64 vs 7,624,512 at r=5; period 48 at r=6; harness 1.000000000000, 4/4 gates
CI: 8/8 pass | Comment: https://github.com/Moissanite-Labs/weft-loom/pull/59#issuecomment-8115126997 | apros live: 0/0 PASS

## 2. silic0n#19 — PASS
URL: https://github.com/Foundation-0/silic0n/pull/19
SHA: edff945609daa154bf811afbc2ed9b9c04148948
Key: 3-mode parity a83231f0…; fault receipt 85475b07…; FP16 radii exact (RNA 4,202,500 / RNE 2,105,353 / RNA-1bit 8,388,609); 77 frames, 4/4 gates
CI: 4/4 pass | Comment: https://github.com/Foundation-0/silic0n/pull/19#issuecomment-8115127021 | apros live: 0/0 PASS

## 3. verge#40 — PASS
URL: https://github.com/Foundation-0/verge/pull/40
SHA: cc3abc2e5f5a61a18ef3dd7403216559a8d17f4a
Key: 3-mode JSON parity bb646915…; 8/8 checks; 122 frames, 4/4 gates, 1.000000000000; faults 40/40 caught
CI: lean-and-exact-q pass | Comment: https://github.com/Foundation-0/verge/pull/40#issuecomment-8115127000 | apros live: 0/0 PASS

## 4. silic0n#20 — PASS
URL: https://github.com/Foundation-0/silic0n/pull/20
SHA: 32124e45e82f09b199549e40653be40eff3462f3
Key: 3-mode parity 29f0e8da…; fault receipt 12141997…; m7 bool=8, 2704/327; m9 58/3 (292/220); B=94 RNE 110 diffs; 70 frames, 4/4 gates
CI: 4/4 pass | Comment: https://github.com/Foundation-0/silic0n/pull/20#issuecomment-8115127033 | apros live: 0/0 PASS

Notes: All SHA256SUMS clean, manifest digests match PRs, zero __pycache__/host-leaks/bare-asserts/weights. Apple-Silicon-only (not run): Lean builds, .mm runners, live M1 Max replays. Zero float deltas; all verifiers pure Fraction/integer.
