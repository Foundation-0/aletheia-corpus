You are performing an independent, blinded, adversarial, read-only mathematical and hardware verification audit of a delay-insensitive distance-4 asynchronous VLSI byte-codec package.

Read-only snapshot directory (do NOT modify or write any files anywhere — output your full structured audit report to stdout):
`$HOME/.cache/aletheia-snaps/seu_d4_audit/r1`

Run all Python checks with `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" python3 -I -B` (zero `__pycache__`, zero writes to snapshot). Run Yosys checks using `yosys` (verify version `0.72` or installed version; if `--yosys` needs a scratch dir for temp files, use `/tmp/seu_d4_audit_tmp` and remove it before exiting).

Adversarial Audit Checklist (verify EVERY claim independently with zero-shared-code checks!):
1. **Integrity & 3-mode R4:**
   - Verify `sha256sum -c SHA256SUMS` inside `$HOME/.cache/aletheia-snaps/seu_d4_audit/r1`.
   - Run `verify_seu_d4.py` in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and check byte-identical stdout SHA-256 (`3e641a5b0f3a54e2590526435c1b76048d9755a0645b9d334cf037d8f8748bcd`), empty stderr, and zero bare `assert`s across all `.py` files.
   - Run `yosys_seu_d4_check.py` (using a clean `/tmp` output/scratch dir if needed, never writing to the snapshot) and verify fresh synthesis matches the committed `seu_d4_netlist.json` and `s2x8_baseline_netlist.json` and all 66 SAT proofs pass + 24 false controls refute.
2. **Independent Zero-Shared-Code Coding-Theory Audit:**
   - Parse the actual RTL (`seu_d4_codec_ref.sv`, `psl14_codec.sv`, `baseline_codecs.sv`) AND synthesized gate netlists directly (NOT trusting `seu_d4_model.py`!), simulate all 256 input bytes through the actual gate-level netlist / RTL, and independently verify:
     * Exact codebook size `|C| = 256` (bijective!), exact constant weight `w = 6`, exact minimum pairwise Hamming distance `d_min = 4` for `PSL14` (`n=14`), `IQ15` (`n=15`), and `IQ16` (`n=16`).
     * Exact exhaustive 1-, 2-, and 3-wire simultaneous upset check on the actual decoder gate netlist (`0 / 120,064` for `PSL14`, `0 / 147,200` for `IQ15`, `0 / 178,176` for `IQ16`, and confirm dual-rail `2,048 / 178,176` and `S2x8 x2` `3,200 / 178,176`).
     * Check whether `n=14` is truly the information-theoretic minimum for constant-weight `d_min >= 4` with `|C| >= 256` and `w=6` is minimum at `n=14` (verify Johnson / Schoenheim / known `A(n,4,w)` bounds in `THEOREMS.md` for subtle gaps or unproved claims!).
     * Check `w<=4, d>=4` needs `n >= 20` claim independently via exact integer arithmetic!
3. **Pulse-Hardening, Mutant-Kill, & Netlist Honesty Audit:**
   - Audit `pulses.py` and `verify_seu_d4.py` for any subtle modeling flaws, circularity, unexercised branches, or misleading definitions in the `42,030 + 29,430` link-wire pulse tests, the `307 / 20,094` internal-receiver pulse tests, the `overlap < 40` proof, and the `3,438 / 3,438` mutant-killing claim!
   - Check cell counts (`PSL14 2842`, `IQ15 373`, `IQ16 223`, `dual-rail 142`, `S2x8 x2 254`), verify `proc -norom` truly didn't hide ROMs/blackboxes/memories (check every cell type in `seu_d4_netlist.json` — especially the two delay macros mentioned in Limit 5!).
4. **Hygiene & Scope Check:**
   - Scan all files in the snapshot for `/home/` paths, internal workflow IDs, vendor/model names, or ungrounded claims.

Output strictly at the end:
- `CRITICAL:` (blocking mathematical, RTL/SAT, or verification defects, or `0`)
- `MAJOR:` (substantive proof gaps, modeling flaws, or overclaims, or `0`)
- `MINOR:` (wording/polish items, or `0`)
- `VERDICT:` strictly `PASS` or `FAIL` (pass ONLY if `CRITICAL == 0` and `MAJOR == 0`).
