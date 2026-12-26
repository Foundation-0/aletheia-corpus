# Brief: `corpus-public-shipper` — `Foundation-0/aletheia-corpus` Option A Clean Compile, PR & Public Flip (`SOP-8`, `SOP-11b`, `SOP-24`, Raz Approved `#69`)

You are an ephemeral execution shipper (`Gemini Helium (XHigh)`). Follow `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing ANY GitHub PR title/body or commit/README text.

## Context
- PI (Raz) explicitly approved in turn `#69`: **Option A (fresh PR)** AND flipping `Foundation-0/aletheia-corpus` to **public** (it was private only during the competition).
- Full git history across ALL remotes has been audited with **0 secrets**:
  - `79,185` blobs `<= 5 MB`: `0` secrets.
  - `2,688` blobs `> 5 MB` (`68,104.3 MB`, `binary_skipped=20`): `0` secrets (`exit 0`, completed `2026-12-24T21:20:27Z`).

## Exact Steps
1. Locate the corpus compiler and `Foundation-0/aletheia-corpus` local checkout (`$HOME/Projects/expedition/publish/aletheia-corpus` or `git -C ... remote -v`). Verify git status, branch, and open PR `#5` via `gh pr list -R Foundation-0/aletheia-corpus`.
2. Run the 0-LLM secret-scrubbed corpus compiler so the latest verified work (including `LPI-334`, `LPI-335` / `math0` PR #325, `LPI-335b` / `KG-335E`) is cleanly compiled.
3. Verify ALL SOP-8 / SOP-11b invariants:
   - `3x` `python3 -I -B ... --verify-only` (deterministic, identical outputs)
   - `sha256sum -c SHA256SUMS` (`RC=0`)
   - `SECRET_SCRUB_RECEIPT.json` confirms `0` secrets, `0` `/home/<user>` paths, `0` `chabi/*`, `0` Meta `HOLD_PRIVATE_TOS` raw data, `WEIGHTS=0`, `0` merge conflicts.
4. Create a clean fresh branch (Option A), commit, push (`git push` standalone), and open a fresh PR on `Foundation-0/aletheia-corpus` whose title & body pass `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` (`exit 0`, Raz's voice per `apros/SKILL.md`).
5. Close old superseded PR `#5` on `Foundation-0/aletheia-corpus` with a brief `apros`-clean comment pointing to the new PR (or merge the new PR first if branch protection allows / check `gh pr view` mergeability; do NOT force-bypass branch protection).
6. Flip repo visibility to public as explicitly authorized by Raz:
   `gh repo edit Foundation-0/aletheia-corpus --visibility public --accept-visibility-change-consequences`
   Verify with `gh api repos/Foundation-0/aletheia-corpus --jq '{full_name, private, visibility}'` that `private == false` and `visibility == "public"`.
7. Write a compact `<=25L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/CORPUS_PUBLIC_SHIP_RECEIPT.md` with exact commit SHA, PR URL, closed `#5` URL, `SECRET_SCRUB_RECEIPT` summary, `apros` RC, and `visibility == "public"` proof.
8. In your final turn, post a `<=8L` / `<=1500 B` `[done]` message to the swarm board mentioning `@coordinator` with the receipt path, PR URL, SHA, and visibility confirmation, and call `swarm_wait` in the same turn (0 `tool_calls=[]`).
