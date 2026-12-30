# Task: Ship Audited Hagihara Conjecture 3.3 Case (II-2) Proof (`N1_provisional`) to `Foundation-0/math0` + Update `Foundation-0/math0#54`

Execute autonomously, apply ALL fixes from the cross-family blinded audit (`B1–B4`, `N1–N2`), fresh-clone verify `SHA256SUMS` + `3x R4` + `apros 0/0`, and write a concise receipt to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/HAGIHARA_CONJ33_II2_SHIP_RECEIPT.md`.

## Mandatory Rules & Skills (Read First)
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting or editing any markdown/PR/issue prose.
- Every markdown file in the study (`README.md`, `CONJECTURE_3_3_CASE_II2_REPORT.md`, `PRIOR_ART_WAVE2.md`), the PR body (staged & re-fetched live), and the `math0#54` comment (staged & re-fetched live) MUST pass:
  `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict <file>`
  with `0` failures and `0` warnings!
- Zero leaks across EVERY committed file, PR body, and issue comment:
  - NO `/home/<user>` or `/Users/` host paths.
  - NO em dashes (U+2014) or en dashes (U+2013) — use ASCII hyphens `-`.
  - NO `@`-mentions.
  - NO internal IDs (`OPUS-*`, `OPUS52`, `ASTRA-*`, `ASTRA52`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-Q*`, `Track S*`, `AUDIT-*`, `WAVE2` internal tag if flagged — prefer clean domain filenames/titles!).
  - NO model/vendor/CLI/harness names (Claude, Opus, Anthropic, Codex, Astra, OpenAI, Gemini, Neon, Carbon, Helium, Vibe, Mistral, Hermes, OpenCode, Qwen, DeepSeek, Devin). Preserve legitimate mathematical names (Hagihara, Kneser, Casorati/Casoratian, Poincare, Perron, etc.).
  - NO `BRIEF_*`, NO `*.log`, NO `__pycache__`, NO `.pyc`, `WEIGHTS=0`.
  - End the PR body and the `math0#54` comment with the exact footer line:
    `Posted via an automated research workflow on behalf of ahrazzle.`
- Stage git clones ONLY under `$HOME/.cache/pr_stage/<slug>/` (never `/tmp`), and delete all staging clones after fresh-clone verification.
- Use `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B`.

---

## Source Artifacts
- Candidate directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus52_conjectures_wave2/`
- Blinded audit verdict & hardening patch (`PASS_WITH_FIXES`, `N1_provisional` retained):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hagihara_conj33_blinded_audit_r1/BLINDED_AUDIT_VERDICT.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hagihara_conj33_blinded_audit_r1/candidate_hardening.patch`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hagihara_conj33_blinded_audit_r1/adversarial_probe_conj33.py` (for local pre-ship verification ONLY — do NOT commit host-pinned audit files into the PR!).

---

## Step-by-Step Execution

1. **Inspect `candidate_hardening.patch` & `BLINDED_AUDIT_VERDICT.md` carefully!**
   - Notice `candidate_hardening.patch` was built against the scrubbed snapshot filenames (e.g., `CONJECTURES_WAVE2_REPORT.md` vs `OPUS52_CONJECTURES_WAVE2_REPORT.md`, schema `candidate-wave2-cert-v1` vs `opus52-wave2-cert-v1`).
   - Check every file in `opus52_conjectures_wave2/` and every hunk of `candidate_hardening.patch` so ALL fixes (`B1` real-algebraic input convention for Corollary 4, `B2` corrected renewal prefix & n-th-root growth rate, `B3` pinned statement/experiment inputs & external manifest verification, `B4` input size bounds / clean error handling / reduced rationals, `N1` boundary qualifications, `N2` honest scope of finite checks vs analytic proof, `N3` `N1_provisional` retained for Theorem 1 + full Case (II-2) necessity!) are applied 100% cleanly with ZERO rejected hunks!
2. **Clone `Foundation-0/math0` (`main`)** into `$HOME/.cache/pr_stage/math0_hagihara_conj33_ii2/`, create branch `feat/hagihara-conjecture-3-3-case-ii2` from `origin/main`, and create study directory `studies/hagihara-conjecture-3-3-case-ii2/`.
   - Match the exact style of `Foundation-0/math0#511` (`studies/hagihara-example-3-7-sign-changes/`): clean `README.md`, proof report, prior-art doc, primary verifier, independent rechecker, mutation suite, exact certificate JSON, `run_r4.sh` / `R4.json`, and `SHA256SUMS`.
   - Scrub any `OPUS52` / `opus52` string in filenames, JSON schema strings (`candidate-conj33-cert-v1` or `candidate-wave2-cert-v1` matching the patched verifiers!), comments, and markdowns. Keep all verifiers and manifest pins 100% synchronized after any filename/markdown hygiene reflow!
3. **Run FULL Verification on the Patched Release Tree:**
   - Run 3-mode `R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`) on primary verifier, independent rechecker, and mutation suite (`9/9` exit `0`, `0` stderr bytes, byte-identical stdout per script, `681/681` or updated total mutations killed with `0` survived / `0` crashed!).
   - Run `hagihara_conj33_blinded_audit_r1/adversarial_probe_conj33.py` against a temporary scratch copy of your release tree (outside the repo, adapting only the target dir path if needed) to confirm **`120/120` adversarial probes pass cleanly**! Delete the temporary scratch copy afterwards.
   - Regenerate `SHA256SUMS` cleanly inside `studies/hagihara-conjecture-3-3-case-ii2/` and confirm `sha256sum -c SHA256SUMS` exits `0`.
   - Run `verify_apros_gate.py --dupes --strict` on ALL markdown files (`README.md`, report, prior-art doc): MUST be `0` failures, `0` warnings!
   - Run full zero-leak regex scan across EVERY file in `studies/hagihara-conjecture-3-3-case-ii2/`: MUST be `0` hits!
4. **Commit, Push, Open PR on `Foundation-0/math0`, and Fresh-Clone Verify:**
   - Commit cleanly on `feat/hagihara-conjecture-3-3-case-ii2` (single-line message matching repo style, zero vendor/model co-author trailers), push to `origin`, and open PR on `Foundation-0/math0` with an `apros 0/0`-gated body (explicitly summarizing Theorem 1 Kneser-Casoratian criterion, Corollary 2 settling necessity in Hagihara's full Case (II-2) reported open on p. 18 of `arXiv:2611.10920v2`, Corollary 3 partial Case (II-3), Corollary 4 real-algebraic decision criterion, `N1_provisional`, and ending with `Posted via an automated research workflow on behalf of ahrazzle.`).
   - Re-fetch the live PR body via `gh pr view` and verify `apros 0/0` + `0` leaks.
   - Clone `Foundation-0/math0` fresh at branch `feat/hagihara-conjecture-3-3-case-ii2` into `$HOME/.cache/pr_stage/math0_hagihara_conj33_ii2_fresh/`: verify `sha256sum -c SHA256SUMS` (`0` errors), `3x R4` (`9/9` exit `0`, `0` stderr, byte-identical stdout), `0` leaks, `apros 0/0`.
   - Delete BOTH `$HOME/.cache/pr_stage/math0_hagihara_conj33_ii2/` and `$HOME/.cache/pr_stage/math0_hagihara_conj33_ii2_fresh/`.
5. **Update `Foundation-0/math0#54` SOP-15 Breakthrough Tracker:**
   - Post ONE crisp, `apros 0/0`-gated comment on `Foundation-0/math0#54` recording the live PR URL, commit SHA, Theorem 1 + Corollary 2 (`N1_provisional`, Hagihara `arXiv:2611.10920v2` Conjecture 3.3 Case (II-2)), verification counts (`681/681` mutations, `120/120` adversarial probes, `9/9` R4), ending with `Posted via an automated research workflow on behalf of ahrazzle.`. Verify live re-fetched comment passes `apros 0/0` + `0` leaks.
   - Do NOT post to `1337isnot1337/solved-conjectures` in this task (there is no open `#3904`-style issue for Conjecture 3.3; `math0` PR + `math0#54` is the clean canonical home!).

---

## Receipt Requirements
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/HAGIHARA_CONJ33_II2_SHIP_RECEIPT.md` with:
- Live `Foundation-0/math0` PR URL, branch, HEAD SHA, file count, fresh-clone `SHA256SUMS` & `9/9` `R4` parity counts, mutation kill counts, `120/120` adversarial probe summary, and `B1–B4` / `N1–N2` fix confirmation.
- Live `Foundation-0/math0#54` comment URL.
- Staged & live `apros` gate counts (`0/0`) and leak-scan counts (`0`).
- Cleanup confirmation for `$HOME/.cache/pr_stage/math0_hagihara_conj33_ii2*`.
