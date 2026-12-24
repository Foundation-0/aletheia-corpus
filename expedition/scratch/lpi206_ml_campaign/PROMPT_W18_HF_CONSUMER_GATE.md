# W18-HF-GATE — Implement & `3× R4` Verify 10-Rule Fail-Closed HF Consumer-Value Pre-Upload Gate (`opencode/subq-savant-1.4-free`)

## Context (`LPI-224` + `SOP-26` Systemic Fix)
`W18-HF-ROADMAP` (`REPORT_W18_HF_CONSUMER_ROADMAP.md` §4) specified 10 fail-closed release-gate rules (`R1` effective-bpw truth … `R10` manifest consistency) preventing future uploads like `Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw-mlabs` (custom BF16-expanding loader blowing past 60–80 GB) or `Gemma-3-27B-it-...-4.5bpw-GGUF-mlabs` (52.74 GB F16 file labeled 4.5bpw-GGUF).

## Task (Local Tooling Only — DO NOT Mutate HF Hub!)
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W18_HF_CONSUMER_ROADMAP.md` §4 and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_hf_cards_clean.py`.
2. Implement `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_hf_consumer_gate.py` (pure Python stdlib, ZERO bare `assert`s, clean CLI `--stage-dir <path>` for pre-upload `SOP-13` staging checks AND `--audit-json <path>` for auditing repo metadata JSON + `--self-test`!).
   - Enforce ALL 10 rules (`R1..R10`) cleanly, fail-closed (`rc != 0` on any violation unless explicitly opted into `[RESEARCH-ONLY]` where allowed by the spec!).
3. Write unit tests `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/test_verify_hf_consumer_gate.py` (`0` bare `assert`s, covering every rule `R1..R10`, positive PASS cases matching `DROP_IN_STANDARD`, and negative FAIL cases reproducing BOTH `Muse-Glimmer-1.5-30B` BF16-expansion AND `Gemma-3-27B` 52.74 GB F16-labeled-4.5bpw!).
4. Run **`3× R4`** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on BOTH `verify_hf_consumer_gate.py --self-test` AND `test_verify_hf_consumer_gate.py` — ALL MUST PASS byte-identically!
5. Also run `verify_hf_consumer_gate.py` in read-only audit mode against our local `W18-R2` / `W18-R3` metadata snapshot (`RENAME_EXECUTION_LOG_W18R2.json` / `w18r3_work/`) to verify it cleanly flags the 2 `POINTLESS_CUSTOM_OR_OVERSIZED` models and passes the 14 `DROP_IN_STANDARD` models!

## Output Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18_HF_GATE.md` in strictly **`<= 16 lines`**: script paths + SHA-256, all 10 rules implemented, `3× R4` self-test & unit-test pass counts, snapshot audit catch verification (`2/2` flagged caught, `14/14` drop-in pass), and `0` bare asserts / `0` hygiene issues.
