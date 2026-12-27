You are performing an independent, blinded, read-only mathematical and hardware verification audit of a radiation-hardened delay-insensitive distance-4 asynchronous VLSI byte-codec package (protecting digital hardware interconnects against cosmic-ray single-event upsets).

Read-only snapshot directory (do NOT modify or write any files inside this directory — output your full structured audit report to stdout):
`$HOME/.cache/aletheia-snaps/seu_d4_audit/r1`

Execution hygiene:
- Read any file longer than 450 lines in slices `<= 450` lines so nothing truncates.
- Run Python checks with `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" python3 -I -B`.
- If running Yosys (`yosys_seu_d4_check.py`), pass any temporary directory under `/tmp/seu_d4_qwen_audit` and delete `/tmp/seu_d4_qwen_audit` before finishing. Never write to the snapshot directory.

Verification Checklist (independently check EVERY claim via zero-shared-code verification):
1. **Integrity & 3-Mode Determinism (`R4`):**
   - Run `sha256sum -c SHA256SUMS` inside `$HOME/.cache/aletheia-snaps/seu_d4_audit/r1`.
   - Run `verify_seu_d4.py` under `-I -B`, `-I -O -B`, and `-I -B -W error`; verify byte-identical stdout SHA-256 (`3e641a5b0f3a54e2590526435c1b76048d9755a0645b9d334cf037d8f8748bcd`), empty stderr, and zero bare `assert`s across all `.py` files.
   - Verify `yosys_seu_d4_check.py` (or check fresh Yosys 0.72 synthesis + all 66 SAT proofs + 24 false-control refutations against `yosys.out` and `seu_d4_netlist.json`).
2. **Independent Zero-Shared-Code Coding-Theory & Netlist Verification:**
   - Parse `seu_d4_netlist.json` and `s2x8_baseline_netlist.json` directly via a fresh independent Python simulator (not importing `seu_d4_model.py`!) and evaluate all 256 input bytes through the synthesized encoder & decoder gate netlists:
     * Verify exact bijection `|C| = 256`, constant weight `w = 6`, minimum pairwise Hamming distance `d_min = 4` for `PSL14` (`n=14`), `IQ15` (`n=15`), `IQ16` (`n=16`).
     * Verify exhaustive 1-, 2-, and 3-wire simultaneous upset detection on the synthesized decoder netlists (`0 / 120,064` for `PSL14`, `0 / 147,200` for `IQ15`, `0 / 178,176` for `IQ16`, and verify baselines dual-rail `2,048 / 178,176` and `S2x8 x2` `3,200 / 178,176`).
     * Independently verify the extremal coding bounds in `THEOREMS.md`: `n=14` minimum for constant-weight `d_min >= 4` with `|C| >= 256`, `w=6` minimum at `n=14`, and `w <= 4, d >= 4` requiring `n >= 20`. Check for ANY unproved lemma, gap, or misstated bound!
3. **Transient-Pulse Model, Gate-Substitution Verification, & Cell-Count Honesty:**
   - Audit `pulses.py`, `verify_seu_d4.py`, `seu_d4_codec_ref.sv`, `psl14_codec.sv`, and `baseline_codecs.sv` for any subtle modeling bugs, circular logic, hidden ROM/memory cells in `seu_d4_netlist.json` (inspect exact cell-type counts!), or overclaims in the transient-pulse results (`0 / 71,460` link-wire pulses on `IQ15`, `307 / 20,094` internal receiver pulses, `overlap < 40` proof) and `3,438 / 3,438` gate-substitution verification.
4. **Hygiene & Scope:**
   - Scan all files in the snapshot for `/home/` paths, internal workflow IDs, or ungrounded claims.

Output strictly at the end:
- `CRITICAL:` (blocking mathematical, RTL/SAT, or verification defects, or `0`)
- `MAJOR:` (substantive proof gaps, modeling flaws, or overclaims, or `0`)
- `MINOR:` (wording/polish items, or `0`)
- `VERDICT:` strictly `PASS` or `FAIL` (pass ONLY if `CRITICAL == 0` and `MAJOR == 0`).
