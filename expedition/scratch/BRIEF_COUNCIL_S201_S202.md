# 2-CLI Non-Claude Adversarial Audit (`council-s201-s202`) — `Track S201` & `Track S202`

## Mission (`SOP-11` Mandatory External-CLI Verification — ZERO Claude!)
Run independent blinded adversarial verification via TWO distinct non-Claude external CLIs (**Muse Code `muse-wonder-full-1.0`** AND **Mistral Vibe `mistral-large-4-0`**) over:
1. **`Track S201` (`EXP-Q102a` + `BACKFILL-L3`):** `$HOME/Projects/expedition/track-s201-research-dag/` (`research_dag.py`, `test_research_dag.py`, `run_s201_check.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `PATCH_READINESS_REPORT.md`) — pre-PR audit for `Foundation-0/aletheia`.
2. **`Track S202` (`EXP-Q101a`):** `$HOME/Projects/expedition/track-s202-exact16-secded/` (`run_s202_exact16_secded.py`, `exact16_probe.c`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`) — pre-PR audit for `Moissanite-Labs/{silikernels, silqing, siliquant}`.

## Strict Audit & Snapshot Discipline (`SOP-11` / `SOP-20`)
- **HARD NO-CLAUDE RULE:** ZERO `claude` CLI calls (`S202` is inference/kernel stack!). Use strictly **Muse Code** (`muse exec --model muse-wonder-full-1.0 --prompt-file <PATH> --workspace <SNAP> --reasoning-effort low --max-model-steps 24 --parallel-tool-calls --disable-write --disable-shell --disable-web-tools --disable-reminders --disable-request-user-input --no-foreign-personal-context --no-session-log --approval-mode never --disable-approval --json`) AND **Mistral Vibe** (`$HOME/.local/bin/vibe --model mistral-large-4-0 --thinking low --enabled-tools read_file --max-turns 35 --time-limit 360` with parallel `read_file`-only instructions, forbidding bash/shell).
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names or internal `Track S*`/`EXP-Q*`/`SOP-*` jargon inside the audit prompts! Prepend `"Work strictly as a SINGLE agent; NEVER invoke workflow/subagent delegation tools"` + concise file/section guide to Muse prompts.
- **Snapshot Discipline:** Stage ONE clean read-only snapshot directory `$HOME/.cache/aletheia-snaps/s201_s202_audit/` (`PYTHONDONTWRITEBYTECODE=1`). After collecting BOTH external verdicts, `chmod -R u+w` and delete `$HOME/.cache/aletheia-snaps/s201_s202_audit/` + `rmdir` cleanly!
- **Adversarial Focus (Check Every Edge Case):**
  - `S201`: Can an adversary bypass `CitationSpan` reverse-offset UTF-8/char indexing, `ConflictNode` `Unresolved` gates, `SubTrackBudget` bounds (`bool == int`!), BiDi/RTL Trojan-Source detector (`U+202A..U+202E`, `U+2066..U+2069`, `U+061C`, `U+200E/F`), `runner-strips`, `rejudge-from-main`, or `outside-guard` (`O_NOFOLLOW`/symlink/TOCTOU/normalization)? Any bare `assert`, silent `if key in d:` skip, or `--check` verdict mismatch?
  - `S202`: Are the `U8U8` (`n <= 33,025`) vs `VPMADDUBSW` saturation proofs, exhaustive `2^32` pair count (`153,563,371`), C11 AVX2/AVX-512BW/VNNI probes (any UB, signed overflow, memory bounds?), `GF(2^61-1)` Freivalds + 2-spare-row formulas, and `SECDED(72,64)` Hsiao `<= 120` LUT6 constructive DAG (`34+36+80`) mathematically exact and free of subtle bugs? Are the 3 flagged fallback sites in `SiliKernels`/`Silqing` accurately characterized?

## Deliverables & Handoff
- Write two canonical reports (keeping provenance logged cleanly in the reports, `0` `unix_home_path` leaks):
  - `$HOME/Projects/expedition/verification/reports/AUDIT-S201-RESEARCH-DAG-R1.md`
  - `$HOME/Projects/expedition/verification/reports/AUDIT-S202-EXACT16-SECDED-R1.md`
- Append concise permanent entries to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (preserving existing prefix verbatim; verify `aletheia audit-check <SINGLE_PATH> --safety-scan --include-host-hygiene` PASS on both reports and `AUDIT_LOG.md` tail!).
- Keep worker context `< 300K`. Finish by posting a **`<= 8`-line AND `<= 1,500 B`** `@coordinator [done]` summary (`S201` verdict + `H/M/L`, `S202` verdict + `H/M/L`, report SHA-256s, snap cleanup verified) AND calling `swarm_wait` in the same final turn!
