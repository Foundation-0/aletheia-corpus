# SOP-26 Systemic Fix (`LPI-346`): Lossless Provenance & Conservation Gate + Retire Outdated `hy4-flash` (`hy4.1-flash` Only)

CPU-only (`CUDA_VISIBLE_DEVICES=""`, ZERO GPU, ZERO Lean, ZERO `rm -rf`, ZERO touching `chabi/`).

## Context (PI Oversight Directive `LPI-346`)
Our PI flagged two systemic defects:
1. **Recurring summary-of-summary compression loss:** Deep mathematical patterns, closed-form equations, Lean theorems, and raw image/portal mechanisms keep getting flattened or silently dropped between raw `T^0` excavation and downstream writeups / sprint PRs (just caught on the `math0` EIM-1 writeup and Peer `12-24` leads).
2. **`hy4-flash` is outdated:** Going forward ONLY use `hy4.1-flash` (never recommend or default to outdated `hy4-flash`).

## Deliverable 1 — Retire `hy4-flash` & Enforce `hy4.1-flash` Only
1. Inspect `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/data/model_pareto_db.json`, `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py`, `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`, and `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/rules/AGENTS.md` (check `AGENTS.md` byte size — MUST stay `< 24,000 B`!).
2. Mark outdated `hy4-flash` entries (`opencode/hy4-flash-free`, `opencode-go/hy4-flash`, `tencent/hy4-flash:free`) as `retired`/`deprecated` in `model_pareto_db.json` (and ensure `select_pareto_model.py` never returns `hy4-flash`, preferring `commandcode/tencent-hy4.1-flash` -> `hermes/tencent-hy4.1-flash` instead!).
3. If `AGENTS.md` mentions `hy4-flash`, update those references cleanly to `hy4.1-flash` while keeping `AGENTS.md` strictly `< 24,000 B` (`wc -c`).
4. Verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/select_pareto_model.py --help` (and sample selection runs) + `agy plugin validate --strict [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research` (if `agy` CLI is available) pass cleanly!

## Deliverable 2 — Systemic Anti-Compression Gate: `lossless_coverage_gate.py`
Build `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/lossless_coverage_gate.py` (and symlink or mirror cleanly in `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/lossless_coverage_gate.py` if appropriate — check how `host_resource_guard.py` / `kaizen_mechanical_sync.py` are laid out!) plus comprehensive unit & real-regression tests `[REDACTED_SECRET:unix_home_path]/Projects/expedition/tests/test_lossless_coverage_gate.py` (ZERO bare `assert`s in production script, `3x -I` byte-identical, deterministic!).

### Exact Design (`Conservation of Verified Claims`):
1. **`harvest` subcommand:**
   - Given `--sources <files/dirs...>` and `--out <T0_CLAIMS_LEDGER.jsonl>`, deterministically scans `T^0` primary files with ZERO LLM paraphrasing:
     - `.lean` files: extracts every `theorem`/`lemma` declaration name + signature (`file:line`, `source_sha256`).
     - `.md` files (excluding `*_RECEIPT.md` unless explicitly allowed!): extracts explicit math blocks (`$$...$$`, numbered/labeled equations, `CLAIM:`/`THEOREM:`/`FORMULA:`/`MECHANISM:` lines, and markdown table rows containing explicit numeric metrics/identities) with `file:line` & `source_sha256`.
     - `.json` (`*VERDICT*.json`, `*RESULTS*.json`, `*INVENTORY*.json`): extracts top-level verified claim/formula/metric keys with `source_sha256`.
   - Assigns each item a stable deterministic `claim_id` (`sha256` prefix of canonical key + source path) and emits append-friendly JSONL with `t0_provenance: true`.
2. **`check` subcommand (Fail-Closed Conservation Law):**
   - Inputs: `--ledger <T0_CLAIMS_LEDGER.jsonl>`, `--downstream <md/py/lean/html files...>`, optional `--accounting <ACCOUNTING.json>` (explicit dispositions `{claim_id: {"status": "PUBLISHED|PROTOTYPED|QUEUED|FALSIFIED|DEFERRED|OUT_OF_SCOPE", "reason": "..."}}`).
   - Checks EVERY `claim_id` in the ledger:
     - Matches verbatim symbol / theorem name / normalized equation token sequence in `--downstream`, OR has a valid explicit disposition in `--accounting` (rejects empty `reason` on `DEFERRED`/`OUT_OF_SCOPE`!).
     - Counts `PUBLISHED_MATCHED`, `EXPLICITLY_ACCOUNTED`, and **`SILENTLY_DROPPED`**.
   - **Fail-closed (`exit 1`)** if `SILENTLY_DROPPED > 0` OR if `--require-t0-provenance` detects a ledger built solely from `*_RECEIPT.md` / summary files (zero raw `T^0` files!). Prints exact missing `claim_id`, `name`, `source_file:line`, and snippet!
   - `--json` emits deterministic sorted JSON report (`3x -I` byte-identical!).
3. **`check-brief` subcommand (`No Summary-of-Summary Briefs`):**
   - Scans a downstream packaging/blog/PR brief `.md` file: warns/fails if it references `*_RECEIPT.md` WITHOUT citing at least one raw `T^0` primary source (`.lean`, `.py`, `.json`, raw image, or `T0_CLAIMS_LEDGER.jsonl`).
4. **Wire Non-Breaking Read-Only Telemetry into `kaizen_mechanical_sync.py`:**
   - Add a lightweight (`<0.5s`) scan in `kaizen_mechanical_sync.py` that checks any `T0_CLAIMS_LEDGER.jsonl` + paired `CONSERVATION_SPEC.json` under `scratch/sprint_dec24/` and prints `conservation=OK` or `conservation=DROPPED:<N>` in the mechanical sync receipt (fail-open if none exist yet!).
5. **Real Regression Proof on EIM-1 (`T^0` -> `math0` blog):**
   - Run `lossless_coverage_gate.py harvest` on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_opus56_analysis/{Eim1DeepSynthesis.lean,Eim1Opus56Candidates.lean}` -> `/tmp/eim1_t0_test.jsonl`, and run `check` against the current blog post in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/math0_eim1_blog_wt/`:
     - Confirm it **CATCHES** the silently dropped Lean theorems/formulae (`rc=1`, listing the exact missing theorem names!), and confirm passing an explicit `--accounting` file flips it to `rc=0`!
   - Run `test_lossless_coverage_gate.py` across **3x `-I`** (`-I -B`, `-I -O -B`, `-I -B -W error`), verify byte-identical output and `100%` pass!

## Deliverable 3 — Log in `PI_IDEAS_LEDGER.md` & `KAIZEN_CHANGELOG.md` (SOP-26 Step 4)
- Append concise, verified entries for `LPI-346` (`SOP-26` systemic anti-compression fix + `hy4.1-flash`-only rule) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/KAIZEN_CHANGELOG.md`.
- Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py --skip-corpus --dry-run` to confirm exit 0 and zero regressions.

## Final Receipt
Write concise (`<=35L`) receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SOP26_LOSSLESS_GATE_RECEIPT.md` with:
- Exact files edited/created + SHA-256s,
- `AGENTS.md` byte size (`<24,000 B`),
- `hy4-flash` retirement proof (`select_pareto_model.py` output),
- `lossless_coverage_gate.py` `3x -I` test pass count & stdout SHA-256,
- Real EIM-1 regression result (`SILENTLY_DROPPED` count caught `rc=1` vs accounted `rc=0`),
- `kaizen_mechanical_sync.py --skip-corpus --dry-run` exit 0 confirmation.
