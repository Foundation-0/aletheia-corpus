All six defects reproduce on `562df7fc` and are fixed in `89f70855c9f3b0b7ef1f97d252c2c0bc168c082b`.

| ID | Before | Now |
|---|---|---|
| `D1` | README item 4 said a shared strobe beats delay-insensitive (DI) codes | Text corrected. `S5` proves both counterexamples: `4 < 4.33` and `6 < 6.37` |
| `D2` | "Distance 4 gives zero exposure" | Constant weight is now required. `E4a` checks `{0111, 1000}` at `1/5`; `E4b` proves the exact condition |
| `D3` | `4-of-11` and `sparse-14` on Frontier B at every lambda | `4-of-11` stays only at lambda 0, `sparse-14` at none |
| `D4` | One code skipped by name | No code is skipped. Sparse LWC-12 with an edge strobe strictly dominates `FPF-11` (`F10`) |
| `D5` | `32/128` undetected flips, `25` with wrong data | `0/128` and `0` |
| `D6` | `19/223` gate swaps survive | `0/254` survive |

**D3.** Codes that follow the bus state now have exact energy bounds (`F7`). `sparse-14` also loses at lambda 0, to a plain strobed 13-wire code. `1-of-16 x2` beats every one-strobe code on 34 tracks for lambda 0 to 4. Lambda 5 is open.

**D5.** The decoder now captures the word at completion. It offers the word only while both lanes hold codewords and the live wires still match. All 16,776,960 pairs of byte and flip set after completion give `valid_o=0`, `illegal_o=1` and unchanged data. Yosys 0.72 proves the same rule by SAT on the RTL and on the gates.

The netlist grows from 223 to 254 cells (encoder 77, decoder 177).

**D6.** `K4`, `N3` and `B5` can now fail. With stuck gates and broken latches added, `1348/1348` mutants are caught, and none is excused as equivalent.

Limits that remain:

- Two flips arriving with the word can form another legal word (`3200/30720`). No decoder can see this.

- In 19,872 timed-pulse runs the attacked word was never delivered wrong. It was lost in 248 runs, when the pulse hit the accept latch together with `ready_i`. In 3 runs the pulse outlasted acceptance and damaged the next word.

- No transistor-level simulation was run.

The three Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) give identical output with empty stderr, and `SHA256SUMS` is `13/13` OK:

| Script | Result | stdout SHA-256 |
|---|---|---|
| `verify_async_vlsi_interconnect.py` | 89 EXACT, 13 SYMPY, 11 NEGCTL | `49b4596d21181a4cd4d8c55da7a3b05b1f3adf9a314001a33ce93b97536b169a` |
| `verify_codec_faults.py` (new) | 23 EXACT, 2 NEGCTL | `e41cecea56f9b5c2c3bdaae9cc01dde29234debb2ef2a44490cce0749792560d` |

