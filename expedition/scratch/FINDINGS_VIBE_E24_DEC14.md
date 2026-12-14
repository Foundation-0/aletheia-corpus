# FINDINGS — Blinded RO Audit `VIBE-E24` (`Moissanite-Labs/siliquant#175` / `ahrazzle/SiliNanbeige-4.3-3B-v2`)

- **Verdict:** `PASS_WITH_NITS` (**`0` blockers**, `0` majors, `5` minors, `3` info) — ready to merge.
- **Target PR:** `Moissanite-Labs/siliquant#175` @ `e838859ef6a834ac8c5568c9e8bb205244057b98` (add-only `14` files, `0` deletions, **12/12 CI GREEN**).
- **Live HF Artifact:** `ahrazzle/SiliNanbeige-4.3-3B-v2` @ `1cd45561ba6253f949e1565aa9c7ca723fa6244e` (`private=false`, `apache-2.0`, `15/15` `SHA256SUMS` verified without downloading weights, `4/4` overlapping files byte-identical to PR, member of `ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768`, parent `v1@71b4ecaa68` SHA `1e374e3d...003e` confirmed).
- **Blinded Reviewer:** `vibe/mistral-large-4-0` (`VIBE_RC=0`, `125.2s`, `steps=6`, `30` `read_file` calls across `21/21` files, `0` bash/write calls, `0` prompt leaks) -> `PASS_WITH_NITS` (`0` blockers).
- **Offline Mechanical Verification:** `check.sh` `RC=0` (`12/12` `SHA256SUMS`, 3-mode R4 parity `-I -B` / `-I -O -B` / `-I -B -W error` byte-identical, `9/9` mutants killed, `WEIGHTS=0`, `0` bare `assert`s across `7` Python files, `0` `__pycache__`, `0` internal-ID/host-path/secret/`WC_PRIV` leaks, `4/4` `10 Hz` NVML blocks + verbatim PUE disclaimer verified).
- **Exact Headline Parity:** Bit-frozen `154/154` `v1` INT4 + `88` FP16 `REMInputProjector(0.30,k=64)` (`+64.88 MB` -> `3.7304 GB`), WT2 PPL `31.8153->31.1992`, WT2 KLD `0.193105->0.190704` (`-0.002401`), C4 KLD `+0.000476`, DreamAmp `-9.53%` vs `+2.22%` null (`11.75 pp`), AdvPost `-5.34%` vs `+1.82%` null (`7.17 pp`), AdvGain `-17.17%`, Schmitt v2 `0/76` FPR / `0.0` drift / `93.75%` chatter / `12/16` latch / `0/12` in-manifold disclosed, Triton `10.59 tok/s`, cold reload `0.00000000` diff, NVML `59.380 W` / `5.598 J/tok`, `0` `WT-NREM` disclosed.
- **Top Minor Nits (Non-Blocking):**
  - `F1`: `verify_silinanbeige_v2_receipts.py` lacks mutants for `schmitt_zero_drift` & `load_and_infer_smoke_pass`, and 4/9 mutants co-fail `cold_parity_pass` alongside their genuinely failing target gate.
  - `F2`: `verify_silinanbeige_v2_receipts.py:293-302` checks NVML disclaimer on `3/4` blocks (omits `decode_benchmark_pytorch_sanity_1x32`, which mechanically DOES carry the verbatim disclaimer).
  - `F3`: `hf_live/README.md:81,201` labels WT2 train calibration (`c7e619174d02...`) `128 x 512` vs actual `32 x 512` in `export_and_verify_silinanbeige_v2.py:1245` (`2,048` blocks).
  - `F4`: `hf_live/README.md:204` says `"all 14 fail-closed release gates true"` vs `12` individual gates + `all_pass` (`13` bools) in `evaluation_receipt.json`.
  - `F5`: Three comparator `AdvPre` percentages in tables differ `0.01–0.02 pp` from 6-dec raw values due to rounding inputs to 4 decimals.
- **Teardown:** `$HOME/.cache/aletheia-snaps/sq175_audit` deleted (`chmod -R u+w && rm -rf`) and verified absent.
- **Full Report:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/VIBE_E24_SILIQUANT_175_DEC14.md`
