Fast wrap-up strike for **`U-E6-P11`** in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_p11_faulhaber_walls/` (`verify_faulhaber_walls.py` is already written and ran `finished 229` in `<5s`!).

### Task (`<=180s` fast completion!)
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_p11_faulhaber_walls/verify_faulhaber_walls.py` (and check the final findings from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_codex_u_e6_p11.log` around `item_34` — specifically the exact limit found on the floor formula for the central-binomial case, the exact `p = 11` `K = 9 vs K = 10` (`62 vs 63`, `11r - 37`) verdict, the exact `p = 5` deficit staircase $\delta_5(3..10)$ and `p = 7` staircase $\delta_7(3..8)$, and `s = 3, 4, 6` / other-$a$ results!).
2. Upgrade `verify_faulhaber_walls.py` cleanly (stdlib-only, `0` floats, `0` bare asserts, `<20s` runtime) so it deterministically writes `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_p11_faulhaber_walls/U_E6_P11_CERT.json` (with exact witnesses for EVERY target: `p=11 K=9 vs K=10`, `p=13` if tested, `p=5 K=3..10` staircase, `p=7 K=3..8` staircase, the central-binomial floor-formula breakdown witness, `s=3,4,6`, and general-$a$ tests) and prints a concise summary.
3. Run `verify_faulhaber_walls.py` under `3× -I` parity (`PYTHONDONTWRITEBYTECODE=1 python3 -I -B`, `-I -O -B`, `-I -B -W error`) and confirm bit-identical `U_E6_P11_CERT.json` SHA-256 across all 3 runs.
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_p11_faulhaber_walls/FINDINGS.md` (`<=35` lines, verbatim formulas & witnesses, zero internal IDs / `/home/` paths / AI names).
5. Run `$HOME/.local/bin/aletheia audit-check --safety-scan` on `verify_faulhaber_walls.py`, `U_E6_P11_CERT.json`, and `FINDINGS.md` (1 path per call).
6. Write a compact `<=12`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_p11_receipt.txt` with:
   - `p = 11` (`K = 9` vs `K = 10`, `62 vs 63`) verdict + exact witness
   - Exact `p = 5` deficit staircase $\delta_5(3..10)$ and `p = 7` staircase $\delta_7(3..8)$
   - Exact limit / breakdown of the floor formula (central-binomial witness!)
   - `s = 3, 4, 6` & general-$a$ verdict
   - `3× -I` status + script SHA-256 + cert SHA-256 + `audit-check` status.
