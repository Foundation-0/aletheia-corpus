# W18-HF-GATE-V2 — Fast Implementation & `3× R4` Verification of 10-Rule Fail-Closed HF Consumer Gate + `LPI-225` 3-Tier Policy (`vibe/mistral-5-0-nano`)

## Fast Direct Scope (Finish in < 5 Minutes! Do NOT scan 67 local card files!)
1. Read ONLY §4 of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W18_HF_CONSUMER_ROADMAP.md` (search for `## 4` or `R1`..`R10` — DO NOT read all 40KB!) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_hf_cards_clean.py` (first 80 lines for CLI conventions).
2. Implement `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_hf_consumer_gate.py` (pure Python stdlib, ZERO bare `assert`s):
   - Enforces all **10 fail-closed rules (`R1..R10`)** from `§4` for flagship drop-in uploads (`effective-bpw` truth, no F16 labeled as 4.5bpw GGUF, no BF16-expanding custom loader exceeding consumer VRAM tier, stock runtime declaration, manifest/size consistency, card/tag hygiene).
   - **Also enforces Raz's 3-tier `LPI-225` HF policy:**
     - `flagship` (default): must pass ALL `R1..R10` consumer drop-in checks.
     - `research-iteration`: requires YAML tag `research-iteration` + factual non-flagship note; exempt from flagship drop-in-only gate while still enforcing `R1` (no false bpw/format label) and card hygiene.
     - `archived-research`: requires YAML tag `archived-research` + archived banner + **MUST NOT appear in any HF collection** (fails closed if `collections` list is non-empty!).
   - Clean CLI: `--stage-dir <path>`, `--audit-json <path>`, `--self-test`.
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/test_verify_hf_consumer_gate.py` (`0` bare `assert`s) testing ALL 10 rules + all 3 tiers, including explicit regression tests reproducing BOTH `Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw` (custom BF16-expanding loader) AND `Gemma-3-27B-...-4.5bpw-GGUF` (52.74 GB F16 file) — confirming both FAIL as `flagship`, PASS as `archived-research` ONLY when `collections == []`, and FAIL as `archived-research` if still in a collection!
4. Run **`3× R4`** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on BOTH `verify_hf_consumer_gate.py --self-test` AND `test_verify_hf_consumer_gate.py` — ALL MUST PASS byte-identically!

## Output Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18_HF_GATE.md` in strictly **`<= 16 lines`**: script paths + SHA-256, rules `R1..R10` + 3-tier `flagship`/`research-iteration`/`archived-research` check summary, `3× R4` pass counts, and `0` bare asserts.
