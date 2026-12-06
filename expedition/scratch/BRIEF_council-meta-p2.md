# Brief: council-meta-p2

Role: Blinded multi-arch external-CLI council router (`SOP-11`) running pre-spend adversarial audit on **Meta Wave-2 Phase-2** (`run_meta_wave2.py @ 2910390a`, `test_meta_wave2.py @ 559968dc`, `staged_phase2/` 16 shards, `$0.00` live spend!).

## Mandatory Profiles & Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
- Enforce **H4 (0 Claude)** — run 2 independent non-Claude external CLI architectures via `scripts/ext_worker_run.py` (Tier-P1: `hermes` + `vibe`).
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside the blinded prompt sent to external auditors!
- Snapshot `run_meta_wave2.py`, `test_meta_wave2.py`, `staged_phase2/SHA256SUMS` + manifests + representative shard slices + `$HOME/Projects/expedition/scratch/META_WAVE2_PHASE2_PREP_RECEIPT.md` into `$HOME/.cache/aletheia-snaps/meta_p2_audit/` (remove snapshot cleanly after verdict; NEVER read or copy `chabi/meta.txt`!).

## Audit Scope (Adversarial Pre-Spend Financial & Correctness Gate)
Have 2 independent external CLI auditors verify:
1. **Hard Budget Ceiling & Pricing Arithmetic (`CRITICAL`):** Verify worst-case pricing across all `16` shards (`80` wonder + `720` spark + `8,000` ember @ `low` / `6144` tok) cannot exceed `$58.00` hard fail-closed ceiling (`<= $62.852681` remaining credits!), and verify real-time cumulative spend tracking actually aborts BEFORE overspending (check concurrent/retry/resume double-spend bugs & Phase-1 spend accounting!).
2. **Canary Quality Gate (`--phase2-canary`):** Verify fail-closed `ERR_CANARY_QUALITY_GATE` (`>=80%` valid JSON, `<=20%` `finish_reason="length"`, `0` HTTP 4xx/5xx) and exact canary spend cap (`$0.10` ember/spark, `$1.00` 3-family hard ceiling). Verify whether all 3 model families (`wonder`, `spark`, `ember`) accept `reasoning_effort="low"` & `max_completion_tokens=6144` cleanly without HTTP 400!
3. **Zero Overlap & Prompt Quality:** Verify `0` prompt-hash duplicates vs all `5,604` Phase-1 prompts & outputs, and sample Phase-2 prompts to verify they ask for genuine non-trivial Lean `4.36.0` proofs cleanly compatible with our offline `leanchecker --fresh` verifier (including Unicode/«...» handling & per-row namespace isolation!).
4. **Resume / Atomicity / Strict JSON / Hygiene:** Verify atomic checkpointing, crash-safe resume (never re-bill completed rows!), strict JSON (`object_pairs_hook`, finite floats), `0` secrets leaked in logs, `0` Phase-1 data overwritten (`staged/` `14/14` untouched!).
5. **Independent Test Execution:** Run `python3 -I -B test_meta_wave2.py` (`$0.00` live spend!) inside snapshot/repo confirming `35/35 PASS` + `sha256sum -c staged_phase2/SHA256SUMS` `17/17 OK`.
6. **Verdict:** Emit exact `P0 | P1 | P2` counts and explicit verdict: `CLEAR_FOR_LIVE_SPEND` or `FIX_REQUIRED`.

## Deliverable
- Write report to `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_P2_R1_DEC05.md`
- Append verdict record to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Clean up `$HOME/.cache/aletheia-snaps/meta_p2_audit/` post-verdict.
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with report path, SHA-256, `P0|P1|P2`, exact verdict, top issues if any) + `swarm_wait`.
