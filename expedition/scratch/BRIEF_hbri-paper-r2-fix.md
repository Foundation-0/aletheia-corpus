# Brief: hbri-paper-r2-fix

Role: Surgical R2 closure engineer fixing all `3 P1 + 15 P2` findings from `AUDIT_HBRI_PAPER_R1_DEC05.md` on `$HOME/Projects/expedition/publish/hbri-platos-key/` (`commit 8d4fd93d`, local ONLY — DO NOT push yet!).

## Context & Required Skills
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.
- Read `$HOME/.agents/skills/apros/SKILL.md` (`SOP-24` for all prose edits).
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_HBRI_PAPER_R1_DEC05.md` (`sha256:ecc3140b...`) carefully for every exact line number and P1/P2 requirement.

## Tasks
1. **Close All 3 P1s Cleanly:**
   - `P1-1`: Fix `README.md:22` (and verify `PAPER.md`/`paper/main.tex` consistency) so the `6/6` transfer scope explicitly reports both the `90.6%–100.0%` pairs AND the `28.1%–32.3%` on `2/6` Qwen-recipient pairs with zero omission.
   - `P1-2`: Fix `references.bib` (`:29,:30,:200,:201` and any related entries) + `PAPER.md:180-181` malformed `{Garcia/Gekhman, et al.}` author syntax, correct `arXiv:2607.10034` title (`Constructing Efficient Fact-Storing MLPs for Transformers`), and `insideout2025` (`LLMs`).
   - `P1-3`: Fix `verify_hbri_exact_q.py:2159-2163` latent `else:` PCA-3 fallback in `T2` mKNN baseline -> make fail-closed with explicit `GATE_3` shallow check + unit/negative-control test!
2. **Close All 15 P2 Polishes:** Address every P2 listed in `AUDIT_HBRI_PAPER_R1_DEC05.md` cleanly across `README.md`, `PAPER.md`, `paper/main.tex`, `paper/references.bib`, and `python/`.
3. **Full Re-Verification (`0` regressions):**
   - Lean `4.36.0`: `check_axioms_strict.py RC=0`, `353/353 []`, `leanchecker --fresh PASS`, `DOT_LAKE=0`.
   - Python `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`): `verify_hbri_exact_q.py --check` `3/3` bit-exact + `test_hbri_exact_q.py` `100%` PASS, `PYCACHE=0`.
   - LaTeX static syntax + BibTeX key balance check PASS.
   - Regenerate sorted `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` `100% OK`.
   - Run `aletheia audit-check --safety-scan --include-host-hygiene --lean-audit` across all files (`0` leaks/paths/internal IDs/secrets/bare asserts, `WEIGHTS=0`, `ELF=0`).
   - Amend/commit cleanly in `$HOME/Projects/expedition/publish/hbri-platos-key/` (keep `1` clean commit or clean R2 commit, `dirty=0`, `remotes=0`, DO NOT push!).
4. Save receipt to `$HOME/Projects/expedition/scratch/HBRI_PAPER_R2_CLOSURE_RECEIPT.md`.

## Constraints
- `$0.00` spend, local ONLY (0 GitHub/HF pushes). Keep `lake build -j2` max if needed, clean `.lake` before commit.
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with new commit SHA, `3/3 P1 + 15/15 P2` status, `SHA256SUMS` hash, receipt path + SHA-256) + `swarm_wait`.
