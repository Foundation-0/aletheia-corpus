# Brief: Wave A R3 Final P1 Sweep (`P0=0 | P1=10 -> 0`) — `Foundation-0/wc-opti` & `wc-spec` (`isPrivate==true`)

## Mission
Close ALL `10` `P1` findings (`9` in `wc-opti`, `1` in `wc-spec`) from `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_A_R2_DEC04.md` cleanly so Wave A hits unanimous **`[BLINDED PASS]` (`0 P0 | 0 P1`)**!

## Hard Guardrails
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `shipper.md`.
- **LIVE `isPrivate` CHECK BEFORE EVERY PUSH:** Verify `Foundation-0/wc-opti` & `Foundation-0/wc-spec` are `isPrivate==true` live! NEVER touch `wc-showcase#1` or any public repo!
- **Stand-alone `git -C <dir> push ...` and `gh` commands** (zero `&&`/`;`/`$(...)` per `SOP-20`).
- **STRICT CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, ZERO secrets, ZERO host paths, ZERO bare `assert`s, `PYCACHE=0`, `.lake=0`.**

## Exact 10 P1s to Close (Read `AUDIT_WAVE_A_R2_DEC04.md` in `<=120L` slices first!)
1. **`P1-1` (`wc-opti` `cayley_bent4:555` `dk[t] -> W_K` gradient bug):** Fix the backprop bug where `W_K` gradient was `~1e-14` vs FD `0.396`, add a deterministic finite-difference gradcheck test proving `|analytic - FD| < 1e-6` on `W_K`, re-run the affected probe honestly, and update its JSON/MD numbers & `SHA256SUMS`!
2. **`P1-2` (`wc-opti` `verify_harmonic_gauge_e8:565` RO `PermissionError`):** Never write inside the read-only study directory during verification (use `tempfile.TemporaryDirectory()` when needed or keep strictly read-only!). Verify verifier passes cleanly even when the study directory is `chmod -R a-w`!
3. **`P1-3` (`wc-opti` `COMPENDIUM`):** Fix the `9` stale SHAs, stale `scratch/` references, and stale `19` Lean count (sync cleanly to `25` pub / `18` domain + `7` helpers and exact live repo paths/SHAs!).
4. **`P1-4` (`wc-opti` `FUSION`):** Fix `"4/4"` `2×2` wording where `M-+ = N/A`, and reconcile `4.3e-13` with exact verified JSON numbers!
5. **`P1-5` (`wc-opti` `kn_df0`):** Update `kn_df0 <= 5.1e-7` prose to exact measured bound (e.g. `<= 6.5e-7`, matching `5.5e-7..6.3e-7`!).
6. **`P1-6` (`wc-opti` `5/5` `rot` per-seed):** Persist per-seed `rot` values in the JSON/verifier so `5/5` is directly auditable from disk!
7. **`P1-7` (`wc-opti` `FLORA` param count):** Reconcile `4,296` vs `4,488` param count honestly with exact formula/code!
8. **`P1-8` & `P1-9` (`wc-opti` `WILD` `OpB` parity + JSON key):** Fix `WILD:110` `OpB` `0.1476` vs `0.0160` parity mismatch and persist the exact parity key in `wild` JSON!
9. **`P1-10` (`wc-spec` `psychophysics:1275-1286`):** Fix the stale `beta=0.60` docstring to `beta=0.55` (matching code & LANL/Color data!).

## Verification & Push Gate (`isPrivate==true`)
- Recompute & verify ALL `7/7` `SHA256SUMS` (`sha256sum -c OK`), `3x -I` bit-exact (`-I -B`, `-I -O -B`, `-I -B -W error`), `leanchecker --fresh RC=0` on all Lean suites, `audit-check --safety-scan --include-host-hygiene PASS`, and verify RO-directory execution of `verify_harmonic_gauge_e8.py`!
- Commit cleanly tagged `[PRE-AUDIT / R3-HARDENED]` and push standalone to `Foundation-0/wc-opti` and `Foundation-0/wc-spec` (`isPrivate==true` verified live!).
- Write receipt to `$HOME/Projects/expedition/scratch/WAVE_A_PRIV_R3_FIX_RECEIPT.md` with exact pushed SHAs, updated `cayley_bent4` gradcheck & probe results, and all gate receipts.
- In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with receipt path, SHA-256, and new pushed SHAs, then call `swarm_wait`.
