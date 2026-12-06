# Kaizen #65 Receipt: Coordinator Context-Hygiene Hook Redesign

- **Date (UTC):** 2026-12-05
- **Scope:** `$HOME/.gemini/config/plugins/aletheia-research/`
- **PI Directive:** Gate coordinator context hygiene strictly on **incoming text/context bytes**, removing restrictive tool-call count caps and non-bloat orchestration restrictions.

## Before vs After Behavior

| Surface | Before | After (Kaizen #65) |
|---|---|---|
| Per-turn inspection budget (`H3`) | Hard block at `calls=2/2` (`max_turn_inspections=2`) OR `4,096 B` (`max_turn_bytes=4096`) | **Zero tool-call count cap**; gates strictly on cumulative incoming `turn_bytes <= 24,576 B` (`24 KiB`) with predictive pre-check + stale turn-ping cleanup on turn reset |
| `read_file` (`H1`) | Blocked unbounded `> 4,096 B`, spans `> 40L` (`> 20L` wide globs/`*.json`), receipts `> 2,500 B`; missed mega-line `1L` dumps | Measures actual slice bytes (`ByteOffset`-aware); blocks only unbounded `> 16,384 B` or slices `> 16,384 B` (`16 KiB`) |
| `read_board` (`RB`) | Blocked missing `limit`, `limit > 2`, or `seqs > 2` (even `status=True` or tiny 1 KiB msgs) | Measures incoming JSON bytes from `<sysgen>/swarm/board.jsonl` tail (`1,536 B/msg` fallback); allows `status=True` and short reads `<= 16,384 B`; blocks `> 16,384 B` or turn-budget overflow |
| Commands (`H2`) | Glob-banned `cat`/`sed`/`grep`/`head`/`tail` on reports/logs (`> 8L` or `> 4,096 B`) while leaving `.py`/`.json` `grep` unguarded | Measures `cat`/`head`/`tail`/`sed -n 'A,Bp'` bytes (`cut -c` width-aware); blocks raw dumps `> 16,384 B`, unbounded scans of `> 16,384 B` files/dirs, network/search excavation, unredirected worker CLIs, and multi-line `python3 -c`; allows quick metadata (`stat`, `file`, `wc`, `sha256sum`, `pgrep`, `pkill`, `ps`, `hyprctl`) |
| Orchestration tools | `read_board` / multi-call inspection sequences choked `@coordinator` | `swarm`, `write_file`, `edit_file`, `update_steps`, `send_message`, `post_message`, `swarm_wait`, `manage_task`, `schedule`, `reanchor_receipt.py`, `ext_worker_run.py`, `host_resource_guard.py --status` never blocked or call-capped |
| Unchanged safety guards | `H4` (No-Claude-on-ML) + Python preflight (`SyntaxError`, `PYTHONPATH+-I`, system Python venv) | Preserved identically across all roles |

## Pre-Edit Backups

- Location: `$HOME/.gemini/config/plugins/aletheia-research/backups/kaizen-hygiene-hook/`
- Manifest: `manifest.json` (`sha256:c3794ca69c7373a35caedded19006011504e897a60b0911581b9125c496d0fdd`, `9` backed-up files)

## Modified Files & Digests

- `hooks/hygiene_policy.json` — `3,683 B` (`sha256:ce9a3efdd96760a2458052f1fbc4260d106e581dccf5afb162ec5a0f82c4b4c2`)
- `hooks/hygiene_core.py` — `84,074 B` (`sha256:959efee66ac4043762e59977f6d6578c549b6e8741627923224b4731493d29aa`)
- `hooks/context_hygiene_pre.py` — `5,260 B` (`sha256:a7c952671c852fcefc235f58c5b6311618de67c8f71852bf5b8a3428aad99777`)
- `hooks/context_hygiene_post.py` — `8,500 B` (`sha256:5da6342592975d2ec4dbfc53e1439b421eb6ce5b457963914c97bf7d5d64521d`)
- `hooks/context_hygiene_reset.py` — `3,519 B` (`sha256:3995fbffd897acddeeb9cfd820f5c8c317c72ff62cc3131024f92fb5bcaa3213`)
- `hooks/HYGIENE.md` — `5,840 B` (`sha256:c0aaf15ed127335c8efa36ba3c66ac5af17929d0f7ad033d1a8b8a4e3068340c`)
- `scripts/reanchor_receipt.py` — `22,472 B` (`sha256:1b72ffc3168b20934b53a512ac52a9d499e48ad9fb414ec9fe79f6c289f063f9`)
- `skills/aletheia-research/references/QUICK_REFERENCE.md` — `26,158 B` (`sha256:882718de0bc41638f2d294285d9f7ca6f088836f0b414ba5baf40c01194b243b`)
- `tests/test_context_hygiene.py` — `55,372 B` (`sha256:bffcb17c38f72d63ffd9b0491d3686860e3cec60db0775b8497352032e019ee1`)
- `rules/AGENTS.md` — `23,942 B` untouched (`< 24,000 B`, `sha256:c0679ed0c0778f8a2a720676742685f879ddbc795dec5d9fde1eaf93f4f03e89`)
- `$HOME/Projects/expedition/cartography/KAIZEN_CHANGELOG.md` — appended `Kaizen #65`

## Verification Evidence

- `python3 -I -B -m unittest discover -s tests -p 'test_context_hygiene.py'`: `62/62 OK` (`11.626s`)
- `python3 -I -O -B -m unittest discover -s tests -p 'test_context_hygiene.py'`: `62/62 OK` (`13.371s`)
- `python3 -I -B -W error -m unittest discover -s tests -p 'test_context_hygiene.py'`: `62/62 OK` (`12.531s`)
- Companion checks: `test_sop12_guard.py` (`4/4 OK`), `post_compaction_reanchor.py --self-test` (`passed: true`), `worker_profile_loader.py --self-test` (`passed: true`, `10` roles, `9` negative controls), `reanchor_receipt.py --no-net` (`RC=0`)
- `agy plugin validate --strict $HOME/.gemini/config/plugins/aletheia-research`: `RC=0` (`0` errors, `0` warnings)
- `aletheia audit-check <SINGLE_PATH> --safety-scan --include-host-hygiene --json`: `PASS` (`0` findings, `0` leaks, `0` CRLF) on all `9` modified plugin files, backup `manifest.json`, `KAIZEN_CHANGELOG.md`, and this receipt
- `pycache_count=0`
