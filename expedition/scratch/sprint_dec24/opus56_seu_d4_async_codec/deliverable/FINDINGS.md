# Distance-4 byte link on 14 or 15 wires: receipt

**Result.** Two delay-insensitive byte codes beat 16-wire dual-rail (w=8, d=2) on wires, transitions and distance. Both cost more gates.

| code | n | w | d | enc + dec = cells | silent / all 1-,2-,3-wire upsets |
|---|---|---|---|---|---|
| PSL14, fewest wires | 14 | 6 | 4 | 1391 + 1451 = 2842 | 0 / 120,064 |
| IQ15, reference design | 15 | 6 | 4 | 176 + 197 = 373 | 0 / 147,200 |
| IQ16, fewest gates at w=6 | 16 | 6 | 4 | 92 + 131 = 223 | 0 / 178,176 |
| dual-rail | 16 | 8 | 2 | 47 + 95 = 142 | 2,048 / 178,176 |
| S2x8 x2 (`silic0n#14`) | 16 | 4 | 2 | 77 + 177 = 254 | 3,200 / 178,176 |

- **Baseline correction:** the 254-cell `silic0n#14` codec has 16 wires, not 12. "LWC-12" is a separate strobed table (d=1, not constant weight, no gates).
- **No full dominance over `silic0n#14`:** the new codes win on n and d but lose on w (6 against 4) and gates. No constant-weight d>=4 code with w<=4 fits in under 20 wires.
- **Bounds:** n=14 is the minimum for constant-weight d>=4, and w=6 is the minimum at n=14. (15, w=5) is open.
- **SAT (Yosys 0.72, RTL and `proc -norom` gates):** 66 proofs pass, 24 false controls are refuted, and fresh synthesis is byte-identical.
- **Upsets:** all are detected and none corrected. The receiver only detects; correcting 1 would miscorrect 34,368 of 116,480 triples on IQ15.
- **One pulse on a link wire:** IQ15 had 0 corrupted, 0 dropped, 0 runts in 42,030 + 29,430 runs. The `silic0n#14` latch had 3 corrupted, 248 dropped in 19,872.
- **Mutants:** 3,438 / 3,438 gate swaps killed (IQ15 373/373, IQ16 223/223, PSL14 2842/2842), none excused.
- **Runs:** normal, `-O` and `-W error` give identical stdout with empty stderr, SHA-256 `3e641a5b0f3a54e2590526435c1b76048d9755a0645b9d334cf037d8f8748bcd`.
- **Package:** `sha256sum -c SHA256SUMS` passes for every file.

**Open limits**
1. **Pulses inside the receiver still corrupt data:** 307 of 20,094 runs on IQ15 (68 of 197 nets), against 54 of 9,558 for `silic0n#14`. Only link wires are protected.
2. **Words in flight:** two overlapping upsets on a word missing two transitions can form another word (8,592 of 403,200 patterns on IQ15). Overlap below 40 units is safe by proof; the first simulated failure is at 140, with T1 = 100.
3. A permanent wire flip stops the link. That is safe but needs a timeout outside this design.
4. PSL14 pulses were swept on a coarse grid only (1,176 runs). Its table logic makes it 20x dual-rail in cells.
5. The two delay macros count as one cell each. No layout, area, power or metastability analysis was done.

Reproduce: `python3 -I -B verify_seu_d4.py` and `python3 -I -B yosys_seu_d4_check.py --yosys PATH`. Details are in `THEOREMS.md`.
