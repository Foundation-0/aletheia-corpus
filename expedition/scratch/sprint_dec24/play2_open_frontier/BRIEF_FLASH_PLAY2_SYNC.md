# Flash Ledger, Crystal, Audit Log & SOP-8 `aletheia-corpus` Sync (`Play 2` Wave 2 Closeout)

You are executing a clean, mechanical-plus-epistemic disk-backed ledger, crystal, and `Foundation-0/aletheia-corpus` sync covering all completed Play 2 breakthroughs, shipped PRs, 3rd-party contributions, and Dec-28 portal results.

**CRITICAL EXECUTION RULES:**
- NEVER call `self.wait`; run synchronous bash commands only.
- Do NOT touch any in-progress worker directories (`fmm_rigidity_lean/`, `fmm_tcore_lean/`, `lean_sft_mining/`, `oeis_a380592/`, `opus56_eim1_cert_math0/` — read-only inspection of finished reports ONLY!).
- Never delete existing ledger history; archive completed rows cleanly to enforce the `<= 25` open WIP cap in `cartography/EXPERIMENTATION_QUEUE.md`.

## Primary Finished Receipts to Sync (`T^0`, Read Directly)
1. `scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/NANO_SHIP_PLAY2_FMM_RECEIPT.md` (`Foundation-0/math0#438` LIVE)
2. `scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures/NANO_SHIP_PLAY2_LUBELL_RECEIPT.md` (`Foundation-0/math0#439` LIVE + `google-deepmind/formal-conjectures#12705` comment LIVE)
3. `scratch/sprint_dec24/play2_open_frontier/fmm_tcore_attack/NANO_SHIP_PLAY2_TCORE_RECEIPT.md` (`Foundation-0/math0#440` LIVE)
4. `scratch/sprint_dec24/play2_open_frontier/qldpc_break150/NANO_SHIP_PLAY2_QLDPC_RECEIPT.md` (`Foundation-0/math0#441` or live PR URL from receipt!)
5. `scratch/sprint_dec24/portals_dec28/third_party_staged/NANO_SHIP_3P_WAVE1_RECEIPT.md` (`heht24-cyber/fmm-oblique-records#1`, `dronperminov/FastMatrixMultiplication#46`, `Cyphrme/factoring-trust#2`, `jschmied/slrn#135`)
6. `scratch/sprint_dec24/portals_dec28/oeis_a380592/ASTRA_A380592_REPORT.md` (`a(9)/a(10)` VERIFIED, `a(11)/a(12)` computed, prime congruence theorem + 2 Lean theorems — blinded audit running)
7. `scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/OPUS56_PLAY2_EIM1_REPORT.md` (`Eim1Cert` 29 modules, 661 `Init`-only Lean 4.37.1 theorems, general `period_law` for all `m >= 1, q` — blinded audit running)
8. `scratch/sprint_dec24/portals_dec28/aurel_ozaki_sm86/ASTRA_AUREL_OZAKI_REPORT.md` (honest negative kill-gate verdict on SM 86 `Ozaki-2/3`, `LUT-4` residual, wave-PDE + 3 verified MIT upstream discoveries in `WissiW/aurel`: check read-only via `gh api repos/WissiW/aurel/issues` whether any open issues cover them!)
9. `scratch/sprint_dec24/savant_sweep_dec28_wave2/SAVANT_4M_SWEEP_DEC28_WAVE2_RECEIPT.md` (Wave 2 `10/10` Savant 1.5 sweep, counter reset `0/10`)

## Required Updates (Disk-Backed, Verified!)
1. **`cartography/PI_IDEAS_LEDGER.md` & `cartography/PI_INBOX.jsonl`:**
   - Update statuses for `LPI-412`, `LPI-413`, `LPI-414`, `LPI-415`, `LPI-416` with exact live PR URLs, SHAs, and honest negative/partial verdicts (NEVER mark broad living PI threads `CLOSED` if follow-ons remain active — use `PARTIAL`/`ALIVE` with exact pointers!).
2. **`cartography/EXPERIMENTATION_QUEUE.md` (`<= 25` Open WIP Cap!):**
   - Close/archive completed rows (`Play 1`, `Play 3`, `FMM 32-term`, `T_core`, `Sharp Lubell`, `QLDPC P=127`, `WissiW/aurel` SM 86, `3P Wave 1 & 2`) and confirm total open/active rows is strictly `<= 25`!
3. **`verification/AUDIT_LOG.md`:**
   - Append concise, structured entries (SHA-256 receipts, verdicts, honest `FALSIFIED`/`NO_RELEASE` entry for `WissiW/aurel` SM 86 kill gates `K-A1..K-A3` & `B`, `PASS` for `Lubell` & `T_core`, `PASS_WITH_CAVEATS` for `QLDPC P=127`, live PR URLs `#438..#441` and 3P Wave 1+2!).
4. **`cartography/UPSTREAM_PR_QUEUE.md`:**
   - Ensure all 5 live 3rd-party contributions (`fmm-oblique-records#1`, `FastMatrixMultiplication#46`, `factoring-trust#2`, `slrn#135`, `formal-conjectures#12705`) are recorded LIVE, AND add `WissiW/aurel` (3 verified MIT findings: README/q8 rank-8/2-set mismatch, host FP16 splitter `>= 65536` `inf/-inf` guard, device `half2` strict-aliasing UB — plus `gh api` open-issue check) as a clean staged candidate!
5. **`cartography/crystals/coordinator_crystal.md`:**
   - Patch ONLY the concise living threads / verbatim formulae slots (`T_core` `R_{ℤ[1/2]} ≤ 16 < 17 = R_{𝔽_2} = R_ℤ`, `A380592` `a(9)..a(12)` + congruence $a(pk) \equiv a(k) \pmod p$ unless $(-2)^k \equiv 1 \pmod p$, `Eim1Cert` `period_law` `q | gcd(U_n, U_{n-1}-1)` for all $m \ge 1, q$, `Lubell` `lubell_gt_one_iff` + `second_value = 1 + 1/C(n,3)`), keep total crystal compact (`~4-6K` tok), and verify `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/crystal_formula_check.py"` returns `RC=0`!
6. **SOP-8 `Foundation-0/aletheia-corpus` Secret-Scrubbed Sync:**
   - Check how `publish/aletheia-corpus` compiler is invoked in `scripts/` (e.g. `find [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts "$HOME/.gemini/config/plugins/aletheia-research/scripts" -maxdepth 2 -iname "*corpus*" 2>/dev/null`), run the secret-scrubbed compiler + `3x -I --verify-only` + `sha256sum -c SHA256SUMS` + verify `SECRET_SCRUB_RECEIPT.json` has `0` secrets, and push/PR or sync to `Foundation-0/aletheia-corpus` cleanly (author `shahid arifuddin <shahid@askaconsult.com>`, ZERO `Co-Authored-By`, 0 conflicts)!
7. **Health Check & Receipt:**
   - Run `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py"` (confirm `HEALTHY` / `<= 25` WIP!) and write a concise receipt (`<= 35` lines) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/FLASH_PLAY2_SYNC_RECEIPT.md`
