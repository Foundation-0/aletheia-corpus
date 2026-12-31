# Ship Verified Study PR to `Foundation-0/math0` — Hodge Theory & Grothendieck's Motives Corpus Bridge

## Mission (STRICTLY 1 PR ONLY!)
Ship the zero-defect, triple-zero-audited (`PASS | P0: 0 | P1: 0 | P2: 0`, `140/140` checks, `200/200` mutants killed, `0/0/0` survivors/misattributed/exception-only, `6/6 SHA OK`) pure-mathematics study bundle into **`Foundation-0/math0`** under **`studies/hodge-motives-corpus-bridge/`**.

## Mandatory Pre-Writing Gate (`apros` / SOP-24)
BEFORE drafting ANY external prose (`README.md`, PR title/body, issue comment), you MUST read:
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`

Every external text file (including `studies/hodge-motives-corpus-bridge/README.md`, the PR body, and the `#54` breakthrough tracker comment) MUST obey ALL `apros` rules:
- Raz's voice, British spelling (`polarised`, `realise`, `normalised`, `generalises`), dense causal movement of thought, honest uncertainty, zero stock hype/filler.
- **ZERO** em dashes (`—`), **ZERO** en dashes (`–`), **ZERO** `@`-mentions, **ZERO** `/home/<user>` paths, **ZERO** internal tracking IDs (`LPI-*`, `SOP-*`, `EXP-*`, `Track S*`, `AUDIT-*`, `PREREG-*`, `OPUS-*`, `ASTRA-*`), **ZERO** model/vendor/CLI names (`claude`, `codex`, `gpt`, `gemini`, `mistral`, `vibe`, `opus`, `astra`, `openai`, `anthropic`, `aletheia`).
- **Verify with `verify_apros_gate.py --dupes --strict` -> `0/0` findings** on BOTH staged files AND live fetched GitHub PR body & comment body!
- End EVERY GitHub PR body and issue comment with the exact line:
  `Posted via an automated research workflow on behalf of ahrazzle.`

## Source Bundle & Byte-Identical Custody Rules
Source directory:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus70_hodge_motives_convergence`

Stage directory (isolated, NOT inside `expedition/`):
`[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/opus70_ship`

Steps:
1. Remove any stale `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/opus70_ship`, clone `Foundation-0/math0` (`gh repo clone Foundation-0/math0 [REDACTED_SECRET:unix_home_path]/.cache/pr_stage/opus70_ship/math0 -- --depth=1`), create branch `study/hodge-motives-corpus-bridge` off `main`.
2. Create `studies/hodge-motives-corpus-bridge/` and copy the 5 source files **BYTE-IDENTICALLY**:
   - `MANUSCRIPT.md` -> `MANUSCRIPT.md`
   - `OPUS70_HODGE_MOTIVES_REPORT.md` -> `STUDY_REPORT.md` (rename file ONLY so no internal filename leaks; keep bytes 100% identical!)
   - `verify_hodge_motives_bridge.py` -> `verify_hodge_motives_bridge.py`
   - `mutate_hodge_motives_bridge.py` -> `mutate_hodge_motives_bridge.py`
   - `run_r4.py` -> `run_r4.py`
   Confirm `cmp` passes on all 5 files against the source directory!
3. Run inside `studies/hodge-motives-corpus-bridge/` (CPU-only):
   ```bash
   CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --write --jobs 2
   CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --check --jobs 2
   sha256sum -c SHA256SUMS.txt
   ```
   Confirm `R4 PASS: 140 checks, 200 mutants killed, 3 modes, 24 usage tests`, `6/6 OK`, and `PYCACHE=0`!
4. Write a crisp, honest, `apros`-compliant `studies/hodge-motives-corpus-bridge/README.md` (do NOT touch the 6 `SHA256SUMS.txt` files!) summarizing:
   - Scope & honest novelty tags (`N1_prov` for Theorem 3 nef canonical class on Jordan-cubic threefolds & Theorem 4 full-cone Albert $J_3(\mathbb{O})$ Calabi-Yau threefold obstruction; Theorem 5 Glennie identity & polarisation bound conditional on `math0#530` Theorem 4; Theorem 6 three-point SDP optimum = Hodge index on $E^d$ with self-contained all-degree polynomial certificates and 27-entry Appendix A table at $a=7, d=14..40$ proving $\lfloor R \rfloor$ exceeds the true maximum in at least 16 dimensions including $d=30$: $74 < 75$; Theorems 7-8 `pos(F, W)` & `pos(F, \bar F)` signature-blindness; honest dropped/open items: scissors congruence dropped, Frobenius shortness open, smaller-nef-cone Albert CY3 open).
   - Exact reproduction command (`python3 -I -B run_r4.py --check --jobs 2`).
   - Cross-references to `#527`, `#530`, and `#54`.
5. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, staged PR body (`/tmp/pr_opus70_body.md`), and staged `#54` comment (`/tmp/comment_opus70_54.md`) -> confirm `0/0` findings! Also grep the staged folder for any `/home/`, model/vendor/CLI names, or internal tracking IDs -> confirm `0` hits!
6. Check `git status` & `git diff --stat` — verify ZERO `__pycache__`/`.pyc`, ZERO stray files. Commit and push `study/hodge-motives-corpus-bridge`, open **1 PR** on `Foundation-0/math0` (`gh pr create ...`).
7. Wait for ALL GitHub CI checks on the PR to finish GREEN (`gh pr checks --watch` or bounded poll). If any CI check fails, diagnose and fix cleanly (NEVER modify the 5 verified core math/code bytes without re-running R4!).
8. Post ONE concise summary comment on **`Foundation-0/math0#54`** (breakthrough tracker) linking the new PR, `#527`, and `#530` (ending with `Posted via an automated research workflow on behalf of ahrazzle.`).
9. **Live Verification & Fresh Shallow Clone Gate:**
   - Fetch the LIVE PR body and LIVE `#54` comment via `gh pr view` / `gh api`, run `verify_apros_gate.py --dupes --strict` on BOTH live texts -> confirm **`0/0` LIVE**!
   - Clone a fresh shallow copy of the pushed branch into `/tmp/verify_opus70_clone`, confirm `cmp` byte-identity of the 5 core files against source, run `sha256sum -c SHA256SUMS.txt` (`6/6 OK`) and `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --check --jobs 2` (`140/140 | 200/200`, `PYCACHE=0`), then delete `/tmp/verify_opus70_clone`, `/tmp/pr_opus70_body.md`, `/tmp/comment_opus70_54.md`.
10. **Mandatory Staging Cleanup:** Delete `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/opus70_ship` completely and confirm `test ! -e [REDACTED_SECRET:unix_home_path]/.cache/pr_stage/opus70_ship && echo STAGING_OPUS70_DELETED_OK`!
11. Write concise shipping receipt to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus70_hodge_motives_convergence/SHIP_OPUS70_RECEIPT.md`
    recording PR URL, commit SHA, CI status, `#54` comment URL, live `apros 0/0` confirmation, fresh-clone `6/6 SHA OK` + `140/140 | 200/200` confirmation, and `STAGING_OPUS70_DELETED_OK`.
