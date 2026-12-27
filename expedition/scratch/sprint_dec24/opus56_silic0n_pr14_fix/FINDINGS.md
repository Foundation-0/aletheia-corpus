# Receipt: Foundation-0/silic0n#14, D1-D6 closure (R2)

- Commit: `89f70855c9f3b0b7ef1f97d252c2c0bc168c082b` (pushed; PR head matches; previous head `562df7fc`)
- Live reply: https://github.com/Foundation-0/silic0n/pull/14#issuecomment-8107962498 (footer omitted: PR body already has it)
- PR body also updated: it still quoted the old counts, hash and disproved claims.

**`$_DLATCH_N_open` root cause:** not a Yosys cell and not an RTL latch bug. It was the fault harness's own label for "latch stuck open", passed to the event simulator, which does not know it. `cap` and `prev` are intended latches (16 + 16); Yosys reports only the intended loops.

| ID | Closure |
|---|---|
| D1 | Claim corrected. S5: 1-of-16 x4 4 < 141869/32768; 6-of-27 6 < 417225/65536 |
| D2 | Constant weight required. E4a: {0111,1000} = 1/5; E4b/E4c exact condition; E4d all 256 words constant weight |
| D3 | Frontier B: 4-of-11 only at L=0; sparse-14 at no L (L=0 is beyond the audit). 1-of-16 x2 proven for L=0..4, open at L=5 |
| D4 | No code skipped by name. Sparse LWC-12 + edge strobe strictly dominates FPF-11, all L>=0 |
| D5 | One lane: undetected 32/128 -> 0, silent wrong 25 -> 0. All 16,776,960 (byte, flip set) cases: 0. All 65,536 wire patterns from reset OK. 8 SAT proofs on RTL and on gates |
| D6 | Gate swaps surviving 19/223 -> 0/254. All mutants 1348/1348 killed, none excused as equivalent. K4, N3, B5 can now fail |

- Yosys 0.72: 254 cells (encoder 77, decoder 177), was 223 (93 + 130). Netlist byte-identical to fresh synthesis.
- 3x R4, exit 0, empty stderr, no bare `assert`:
  - main (89 EXACT / 13 SYMPY / 11 NEGCTL): `49b4596d21181a4cd4d8c55da7a3b05b1f3adf9a314001a33ce93b97536b169a`
  - faults (23 EXACT / 2 NEGCTL): `e41cecea56f9b5c2c3bdaae9cc01dde29234debb2ef2a44490cce0749792560d`
- `SHA256SUMS` 13/13 OK, also in a fresh clone, where all three scripts reproduce their outputs.
- apros `--dupes --strict` 0/0 on README, FINDINGS, THEOREMS, live reply and live PR body.

**Still open (disclosed):** double flips arriving with the word can alias (3200/30720). Timed pulses, 19,872 runs: 0 wrong, 248 words lost at the accept latch, 3 damaged the next word. No SPICE. slang was not re-run on the new RTL, so that claim was removed. 3-of-14 is a DI code outside the table (F11).
