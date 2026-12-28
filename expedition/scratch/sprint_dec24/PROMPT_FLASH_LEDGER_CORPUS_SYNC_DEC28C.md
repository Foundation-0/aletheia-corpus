You are executing a clean ledger reconciliation and SOP-8 `Foundation-0/aletheia-corpus` sync (`DEC28C`) for the autonomous frontier wave.

EXECUTION RULE (CRITICAL):
- NEVER call `self.wait` or sleep/poll! Run synchronous bash commands only.
- ALWAYS keep `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`.
- NEVER use internal IDs or host paths in any external repo, and NEVER push secrets (`SECRET_SCRUB_RECEIPT.json` MUST show `0` secrets!).

WORKING DIRECTORY: `[REDACTED_SECRET:unix_home_path]/Projects/expedition`

TASKS:
1. **Reconcile the 4 Living Disk-Backed Ledgers (`SOP-7`, `SOP-12`, `SOP-21`):**
   Update cleanly (preserving formatting, existing history, and `<= 25` open WIP cap in `EXPERIMENTATION_QUEUE.md` — archive/close finished rows 1-for-1!):
   - `cartography/EXPERIMENTATION_QUEUE.md`: mark completed & shipped PRs as `DONE/SHIPPED` and keep open WIP strictly `<= 25`!
   - `cartography/PI_IDEAS_LEDGER.md`: record the newly shipped PRs and active pure-math / GPU threads cleanly (`ALIVE` / `VERIFIED` / `PARTIAL` — never drop living threads!).
   - `cartography/frontier_portals.md`: record any newly shipped org PR links cleanly if absent.
   - `verification/AUDIT_LOG.md`: append concise, factual audit & shipping entries for the completed wave:
     * **PR #31:** `[REDACTED_SECRET:private_org_ref]#63` (`CodingHomology`, `928` Lean 4.37.1 theorems, `1,200/1,200` parity, commit `4c5e170c93a77303727566f2764f3a80c25686b6`, CI PASS).
     * **PR #32:** `Moissanite-Labs/kernels#74` (`GPU_STRIKE8` `ssclv_b1_equilibrium_and_v5_native`, commit `0566f939abc47c8863d25b001df39f3000ee96e5`, 25/25 CI+CodeQL PASS).
     * **PR #33:** `Foundation-0/math0#433` (`LaverTablesTower`, `373` Lean 4.37.1 theorems, commit `4d68fbfc86ccb2c427eeaf10ac261ed85b4f8cab`, CI+CodeQL PASS).
     * **PR #34:** `Foundation-0/math0#434` (`DiophantineReciprocity`, `352` Lean 4.37.1 theorems, `1,343/1,343` parity, commit `52905467e299cbe3817f4a46c7a13993a3d12c31`, CI+CodeQL PASS).
     * **PR #35:** `[REDACTED_SECRET:private_org_ref]#64` (`CombinatorialGames`, `422` Lean 4.37.1 theorems, `824/824` parity, commit `ebc3a458bd0dd904174d5bd47a30df0e53e92251`, CI PASS).
     * **PR #36:** `Foundation-0/math0#435` (`WittCarryDualSieve`, `93` Lean 4.37.1 theorems + `2,064,755` duals + `verify.py` Part B exact lookup repair + exotic witnesses, commit `58f8f2c5d42353ad6a135e837b80c8cbabe339d3`, CI+CodeQL PASS).
     * **PR #37:** `[REDACTED_SECRET:private_org_ref]#65` (Ready, `OrderLatticeCombinatorics`, `329` Lean 4.37.1 theorems, `1,170/1,170` parity across `41` fault codes, `33/33 SHA256SUMS`, blinded audit `PASS` `0` R1/R2/R3 + `SOP-27` Why-Peel, commit `138690725e3385e35209d122731e450b7d27e407`, `apros 0/0` live read-back, `verify` CI PASS 6s).
     * **PR #38:** `Foundation-0/math0#436` (Draft, `SimplicialTopology`, `624` Lean 4.37.1 theorems, `1,338/1,338` parity, `46/46 SHA256SUMS`, blinded audit `PASS` `0` R1/R2 + `SOP-27` Why-Peel, commit `01785d87c9b68912524b9ff4fa33749f4d071244`, `apros 0/0` live read-back, Analyze actions/python + CodeQL PASS).
     * **PR #39:** `Moissanite-Labs/kernels#75` (Draft, `delta_ssclv_bf16_v51_and_lang_eq`, `chunk_gemv_bf16.cu` `0 / 37.3M` mismatches `2.24–2.89×` PASS; `SSCLV` bit-exact `13,824/13,824` speed FAIL `0.516×`; `SphereMap v5.1` honest NO-GO keep `v4`; Adaptive 128-tok WikiText-2 LM `1.54–1.55×` vs 4-pass `B`, trailed 2-pass `A`; `112/112 SHA256SUMS`, `10.91 MiB`, `WEIGHTS=0`, blinded audit `PASS` `0` R1/R2 + `SOP-27` Why-Peel, commit `d8555a38c3118fff22318841107cf8db90d8db54`, `apros 0/0` live read-back, 25/25 CI+CodeQL PASS).
     * **Active in flight:** `OPUS56_V42` (Finite Groups, Sylow I–III, $A_5$ Simplicity, `< 60` Solvability, Burnside), `OPUS56_V43` (Extremal Graph Theory, Turán, KST, Ramsey $R(4,4)=18$ via Paley $P_{17}$, Schur, EKR), `GPU_STRIKE10` (`v4-Turbo` vs `NF4`, `chunk_lut4_gemv.cu` + Suffix-PLD, depth-essential damped-residual LM).

2. **Run Epistemic & Crystal Health Checks:**
   - Run `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py"` and `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/crystal_formula_check.py"`. Verify `HEALTHY`, `<= 25` open WIP, and `4/4` crystals OK!

3. **Run `SOP-8` Secret-Scrubbed `Foundation-0/aletheia-corpus` Sync:**
   - Inspect how the corpus compiler & sync script runs in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (e.g., `scripts/compile_aletheia_corpus.py` or `kaizen_mechanical_sync.py` / existing `publish/aletheia-corpus/` sync workflow).
   - Run the secret-scrubbed compiler, verify **`3x -I --verify-only`** (3-mode byte-identical!), verify `sha256sum -c SHA256SUMS`, verify `SECRET_SCRUB_RECEIPT.json` has **`0` secrets**, commit & push cleanly to `corpus/sync-2026-12-24-clean` (zero conflicts, author `shahid arifuddin <shahid@askaconsult.com>`, zero `Co-Authored-By`).

4. **Write Receipt:**
   Write a concise receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/FLASH_LEDGER_CORPUS_SYNC_DEC28C_RECEIPT.md`
   listing: open WIP count (`<= 25`), `epistemic_health_check` & `crystal_formula_check` status, exact `aletheia-corpus` commit SHA + `3x --verify-only` + `SHA256SUMS` + `0` secrets receipt, and push confirmation.
