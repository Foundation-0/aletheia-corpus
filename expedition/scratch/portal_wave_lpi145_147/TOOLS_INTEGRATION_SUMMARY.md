# Tools Integration Summary — LPI-145/146 (portal_wave_lpi145_147)
Clean-room only: zero code from quarantined `1337isnot1337/cops` (license: null); `AGENTS.md`/`SKILL.md` untouched.
Both scripts: zero bare `assert`, zero hardcoded `[REDACTED_SECRET:unix_home_path]` paths (grep-verified); R4 explicit `raise RuntimeError`.

## 1. tools/lean_outline.py (promoted+hardened from scratch prototype)
Subcommands `outline`/`read`/`slice`/`lake-summary`; flags `--json`, `--self-test`.
Real-file tests (all OK), e.g. `python3 -I -B tools/lean_outline.py outline scratch/portal_lsernau_abc_lean/astra_unlocks/PQ07TightMoves.lean`
-> 2 decls (withTight 7-11, finite_power_tight_moves 12-46); same on `Erdos936FromAbc.lean` -> 19 decls (erdos_936_* 140-155);
plus `read finite_power_tight_moves`, `slice Erdos936FromAbc.lean:24-29`, `--json` variants.
R4 parity, all rc=0 "self-test: all checks passed":
`python3 -I -B tools/lean_outline.py --self-test` | `python3 -I -O -B tools/lean_outline.py --self-test` | `python3 -I -B -W error tools/lean_outline.py --self-test`
SHA-256: 7b86d532f5e7f3a098f03084e626b270f61c7e2fc383c0924ddaebc8b9b69df4

## 2. tools/dead_end_ledger.py + cartography/dead_end_ledger.jsonl (4 seeded entries)
Subcommands `add`/`query` (<=20L)/`check` (dedup, rc=1 on collision)/`stats`; default DB `<repo>/cartography/dead_end_ledger.jsonl` (script-relative), `--db` override.
Seeded via the tool: DE-001 (WittVanishing ABC), DE-002 (Erdos #977 variants), DE-003 (Diff-Blueprint LoRA NULL), VF-001 (finite_power_tight_moves verified).
`stats` -> 4 total (3 dead_end, 1 verified_fragment); `check` flags DE-001 collision correctly.
R4 parity, all rc=0; self-test runs in tempdir, real ledger untouched (verified):
`python3 -I -B tools/dead_end_ledger.py --self-test` | `python3 -I -O -B tools/dead_end_ledger.py --self-test` | `python3 -I -B -W error tools/dead_end_ledger.py --self-test`
SHA-256 script: ff7bab9bf39b54d47e38cd5937b30a186d5bc4c80a26c55728a68560ce01c4a5
SHA-256 ledger: 850a415ac00a0a393f77458eac8fc5f792a97adf9cbd9de7562687e19a04695e

## 3. roam-code (Cranot/roam-code, Apache-2.0 per upstream repo) — FEASIBLE
`which`: uv/uvx 0.13.9 present (mise); pipx, roam absent. `uvx --from roam-code roam --version` installs cleanly into uv's isolated
ephemeral venv (system Python untouched, nothing global) -> `roam, version 14.4.0`. PyPI license metadata unset; Apache-2.0 per GitHub repo.
1-command activation: `uvx --from roam-code roam`
