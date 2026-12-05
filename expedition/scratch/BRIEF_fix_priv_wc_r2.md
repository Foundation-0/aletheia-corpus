# Brief: Wave A R2 Hardening Fix & Push (`isPrivate==true`) — `wc-opti` & `wc-spec` (Fix ALL 2 P0 + 11 P1)

## Mission
Fix EVERY SINGLE `P0` (`2/2`) and `P1` (`11/11`) finding (plus easy `P2`s) from `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_A_DEC04.md` in `Foundation-0/wc-opti` (`main@3f64fa78`) and `Foundation-0/wc-spec` (`main@502ee6d4`), re-verify all gates, push cleanly to both private repos (`isPrivate==true` verified live!), and post a concise R2 update on their `SOP-15` Breakthrough Tracker issues so we can immediately re-audit to `[BLINDED PASS]`.

## Hard Guardrails
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `shipper.md`.
- **LIVE `isPrivate` CHECK BEFORE EVERY PUSH:** Verify `gh repo view Foundation-0/wc-opti --json isPrivate --jq .isPrivate` == `true` and `Foundation-0/wc-spec` == `true`! NEVER touch `wc-showcase#1` or any public repo!
- **Stand-alone `git -C <dir> push ...` and `gh` commands** (zero `&&`/`;`/`$(...)` per `SOP-20`).
- **STRICT CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, ZERO secrets, ZERO host paths, ZERO bare `assert`s, ZERO `license:null` code.**

## Exact Steps
1. **Read `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_A_DEC04.md`** (in `<=120L` slices) and extract the exact checklist for `P0-1`, `P0-2`, and all `11` `P1` findings with exact file+line targets.
2. **Fix BOTH `P0`s Ruthlessly & Honestly (`Law 3` + `Law 4`):**
   - **`P0-1 (wc-spec)`:** Fix `verify_sop12_formal.py` & `verify_law2b_formal.py` (and `README.md`) so passing `--live-lean --self-test` executes BOTH `--self-test` AND `--live-lean` (never short-circuiting live Lean verification!), and verify both pass live `leanchecker --fresh RC=0`!
   - **`P0-2 (wc-opti)`:** Fix the `S5` selection-bias leak in `probe_grand_convergence_fusion.py` (`L2411-2457`):
     - Enforce **strict zero-peeking primary-only selection** (select winning architecture/KN variant ONLY using primary seeds `0..4`, NEVER inspecting `blind_10_14`!).
     - Evaluate the locked primary-selected winner honestly on `blind_10_14` AND on a **fresh held-out truly blind seed block `20..24`** (never touched during design!).
     - Report BOTH `NoKN` and `PostTrain-KN` (`Arm3`/`Arm5`) honestly across `0..4`, `10..14`, and `20..24` in code, JSON, and READMEs — zero cherry-picking, zero inflated claims!
3. **Fix ALL `11` `P1`s Completely:**
   - Replace shallow verifiers (`E8`/`S5`/psych/Lean) with real mathematical/functional checks + R5 negative controls (no hardcoded `True` or vacuous passes).
   - Fix the tautological `batch_ab[0:1]` Gate-0 test in `DetReduce-Core` so it actually verifies non-trivial multi-batch / split-K / permutation / `MUFU.EX2` bit-exact `0`-ULP parity AND fails cleanly on naive FP32/unfixed baseline!
   - Fix `NaN`/`Inf`/`-60`/bigint edge cases and remove `expanduser` host-path dependency in `probe_l20`.
   - Fix Mod-5 `0.60` circularity, missing `(1,1)/(30,30)` points, `/tmp` references, and CLT `z_chi2` formula in Inverse Psychophysics scripts/reports.
   - Sync theorem counts (`25` pub / `19` domain in `QuasimetricHolonomy.lean`), update ALL `SHA256SUMS` (and fix stale `4/5` SHAs), add missing bio ablations / jerk v1 `0..4` / wild parity notes, and fix spec Airlock / `sm_120a` / `$HOME` links so all docs are 100% honest and internally consistent.
4. **Full Re-Verification Gate + Push (`isPrivate==true`):**
   - Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on ALL Python tests/verifiers in both repos (zero bare `assert`s).
   - Run `leanchecker --fresh` (`RC=0`) + `--live-lean --self-test` on ALL 4 Lean suites (`Sop12`, `Law2b`, `UniversalJerk`, `QuasimetricHolonomy`).
   - Run `audit-check --safety-scan --include-host-hygiene` (`PASS`, `0` leaks/host paths) + recompute & verify `sha256sum -c SHA256SUMS` (`100%` OK!).
   - Commit cleanly tagged `[PRE-AUDIT / R2-HARDENED]` and push standalone to `Foundation-0/wc-opti` & `Foundation-0/wc-spec` (after verifying `isPrivate==true` live!).
   - Post concise 4–6L R2 update comments on `wc-opti` & `wc-spec` tracker issues (`SOP-15`).
5. **Deliverable & Handoff:**
   - Write receipt to `$HOME/Projects/expedition/scratch/WAVE_A_PRIV_R2_FIX_RECEIPT.md` mapping every `P0`/`P1` to exact fix, new commit SHAs, fresh `20..24` blind `S5` numbers, and full gate receipts.
   - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with receipt path, SHA-256, new pushed SHAs, and headline `S5` honest numbers, then call `swarm_wait`.
