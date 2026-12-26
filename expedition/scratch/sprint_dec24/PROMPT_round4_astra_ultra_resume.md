**RESUME INSTRUCTIONS (clean host restart after `systemd-oomd` at 02:06 CST):**
You already wrote `$HOME/Projects/expedition/scratch/sprint_dec24/peer_pingpong/verify_round4_final.py` (`54,354 B`) before the host OOM restart interrupted the session. **DO NOT start from scratch!**

1. First read `$HOME/Projects/expedition/scratch/sprint_dec24/PROMPT_round4_astra_ultra_final.md` and inspect your existing `$HOME/Projects/expedition/scratch/sprint_dec24/peer_pingpong/verify_round4_final.py`.
2. **ZERO GPU** (`CUDA_VISIBLE_DEVICES=""`) and **keep memory low (`<= 2 GiB` RAM, single-threaded exact Python `int`/`Fraction`)**.
3. Finish verifying and executing `verify_round4_final.py` in all 3 R4 parity modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), confirming bit-exact output to `ROUND4_ORACLE_OUT.json` (`0` floats/asserts in exact checks).
4. Write the complete final adversarial synthesis, group-automata tightness verdict, sticking-floor contract, honest `N0/N1/N2` promotion lock, and Top-3 Next Builds to:
   - `$HOME/Projects/expedition/scratch/sprint_dec24/peer_pingpong/ROUND4_ASTRA_ULTRA_FINAL.md`
   - `$HOME/Projects/expedition/scratch/sprint_dec24/ROUND4_ASTRA_ULTRA_RECEIPT.md` (`<=35L`)
   - Update `ROUND4_SHA256SUMS` and verify `sha256sum -c ROUND4_SHA256SUMS`.
