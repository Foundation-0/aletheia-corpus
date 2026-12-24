# Receipt: Ankhdjet Share + Dec 24 Ledger Sync (`2026-12-24T17:18Z`)

- Comment URL: https://github.com/mpai17/ankhdjet/issues/1#issuecomment-8040790100
- Draft: `scratch/sprint_dec24/ankhdjet_comment_draft.md`; live body fetched via `gh api repos/mpai17/ankhdjet/issues/comments/8040790100 --jq .body`.
- Gate (draft, `--dupes`): exit `0`, `0 failure(s), 0 warning(s)`.
- Gate (fetched live text, `--dupes`): exit `0`, `0 failure(s), 0 warning(s)`; live body matches draft plus trailing newline.
- Gate script: `scripts/verify_apros_gate.py` (the `~/.gemini/config/plugins/aletheia-research/scripts/verify_apros_gate.py` path does not exist on this host).
- No automated-posting footer added: issue #1 body already carries it once per thread.

Claim ledger (`cartography/claim_ledger.sqlite`, `claim_ledger.py summary`):
- `[claim-ledger] mode=quick verified=6 ungated=8 failed=3` (`17` total; `verify` exit `1` from `3` honest `DECOY_FAILED`: pre-existing V1/V2 + new `LPI-325c`).
- `LPI-325c` run `rerun-lpi325c-v3-dec24`: `4` artifacts, `--decoy fail --perturbation pass`, `DECOY_FAILED` (`0/100` real Qwen anti-null inversion).
- `LPI-325d` run `rerun-lpi325d-v4-dec24`: `4` artifacts, `--decoy pass --perturbation pass`, `VERIFIED`; statement records overall locked-gate `FAIL`.
- `LPI-327` run `rerun-lpi327-dec24`: `4` artifacts, `--decoy pass --perturbation pass`, `VERIFIED`; statement records `PARTIAL / SHARP SEPARATION`.

Living ledgers:
- `PI_IDEAS_LEDGER.md`: `LPI-325c`, `LPI-325d`, `LPI-327` set `DONE` with honest results.
- `PI_INBOX.jsonl`: `3` concise single-line events appended; `321` valid JSON lines.
- `EXPERIMENTATION_QUEUE.md`: `3` rows closed `IN_PROGRESS` -> `DONE`; open WIP `22 / 25`.
- Untouched: `AGENTS.md`, `SKILL.md`, `publish/aletheia-corpus`.
