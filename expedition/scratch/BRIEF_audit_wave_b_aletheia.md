# Brief: Blinded Multi-Architecture External Audit (`SOP-11`) — Wave B P0 `Foundation-0/aletheia` (`feat/cs33-cs34-cite-audit@304de16e`)

## Mission
Run a strict **blinded multi-architecture external audit (`SOP-11`)** on the staged local public-repo branch `feat/cs33-cs34-cite-audit @ 304de16ea6bfb1f185fe36a378d90d1cc8960161` in `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit` (see `$HOME/Projects/expedition/scratch/WAVE_B_ALETHEIA_STAGE_RECEIPT.md`), BEFORE any push or PR to public `Foundation-0/aletheia`.

## Hard Guardrails (`SOP-11` + `SOP-20`)
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`!
- **STRICTLY READ-ONLY ON REPO (`0` edits, `0` pushes, `0` PRs).**
- **External CLI Routing (2+ independent non-Gemini architectures, flat-rate `$0`, fail-closed `rc=2` `scripts/ext_worker_run.py`, avoid depleted `commandcode`/`opencode-go`):**
  1. `qwen` CLI (`qwen4-max`, `<=500L` slices, `--max-session-turns 36..48 --max-wall-time 600..1200s`)
  2. `vibe` CLI (`$HOME/.local/bin/vibe`, `mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
  3. Optional 3rd reviewer (`hermes` CLI `tencent/hy4` or `grok` CLI `grok-4.7`) if any disagreement or extra depth needed.
- **CLEAN-PROMPT & SNAPSHOT DISCIPLINE:**
  - Create ONE isolated read-only snapshot at `$HOME/.cache/aletheia-snaps/wave_b_aletheia_audit/` containing the exact `27` changed/added files (`git diff --name-only main..HEAD`) + `README`/relevant context (`chmod -R a-w` during audit; `chmod -R u+w` + delete + `rmdir` cleanly AFTER verdict!).
  - **ZERO model/vendor/tier/CLI names inside audit prompts!** (Record auditor provenance ONLY in the final report `verification/reports/AUDIT_WAVE_B_ALETHEIA_DEC04.md`.)
- **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0`, `PYTHONDONTWRITEBYTECODE=1`, ZERO secrets, keep `@council-router` context `<300K`.**

## Adversarial Audit Scope
1. **`aletheia/cite_witness.py` (`aletheia cite-audit`) Security & Correctness:**
   - Test PDF `/EmbeddedFiles` parsing (compressed object streams, incremental updates, malformed PDFs, ReDoS / quadratic parsing traps, DoS file-size bounds, `O_RDONLY|O_NOFOLLOW` TOCTOU safety).
   - Test Zone-B PDF prompt-injection airlock against hidden Unicode (`Cf`/`Mn`/`Mc`/`Me`/`U+034F`/`U+2800`/RTL/bidi/NFKC/homoglyphs/split-line payloads/false-negative bypasses).
   - Test Lean `import all` / `sorry` / `axiom` / `native_decide` lexical bypasses (block comments `/- ... -/`, string literals `r#"..."#`, nested comments, `set_option`).
2. **`CS-33` (`Sop12ZeroDrop.lean` + `sop12_guard.py`) & `CS-34` (`Law2bTransformRescue.lean` + `law2b_rescue_guard.py`):**
   - Check Lean `4.36.0` proofs for vacuity, tautologies, hidden axioms (`[]` literal), `leanchecker --fresh RC=0`.
   - Check Python guards for edge cases, regex bypasses, strict JSON/type validation, bare `assert`s, and `TOCTOU` `_step_dir_nofollow` correctness across symlinks/relative paths/special files.
3. **Public-Repo Leak & Hygiene Gate:**
   - Check for ANY internal IDs, host paths (`[REDACTED_SECRET:unix_home_path]`), secrets, or `license:null` contamination.
4. **Deliverable & Handoff:**
   - Write full blinded multi-arch audit report to `$HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_ALETHEIA_DEC04.md` with exact verdict (`PASS` / `CONDITIONAL_PASS` / `FAIL`), per-auditor findings (`P0`/`P1`/`P2`), SHA-256 of branch commit & report, and snapshot cleanup receipt.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/verification/reports/AUDIT_WAVE_B_ALETHEIA_DEC04.md --safety-scan --include-host-hygiene` (`PASS`).
   - In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with report path, SHA-256, auditor count, and exact verdict (`PASS` or exact `P0`/`P1` items), then call `swarm_wait`.
