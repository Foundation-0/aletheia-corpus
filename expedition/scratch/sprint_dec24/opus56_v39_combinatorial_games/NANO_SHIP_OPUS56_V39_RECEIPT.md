# NANO SHIP RECEIPT: opus56_v39 combinatorial games study

## PR

- PR: [REDACTED_SECRET:private_org_ref]#64
- URL: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/64
- State: OPEN, Ready (non-draft)
- Base: `main`
- Head branch: `studies/combinatorial-games-nimbers-dyadics`
- Commit: `ebc3a458bd0dd904174d5bd47a30df0e53e92251`
- Commit title: `Add exact Lean 4.37.1 combinatorial games, nimbers and dyadics study`
- Author: shahid arifuddin <shahid@askaconsult.com>, zero Co-Authored-By trailers

## Files and hashes

- 23 files committed under `studies/combinatorial-games-nimbers-dyadics/` (22 hashed + `SHA256SUMS`, dotfile `.gitignore` included)
- `sha256sum -c SHA256SUMS`: exit 0, 22/22 OK
- `git status`: all 23 files staged, none silently gitignored

## Hygiene zeros

- Zero `.lake/`, zero `__pycache__/`, zero `.pyc`, zero `.log`
- Zero forbidden patterns: `/home/`, `/Users/`, em dashes (U+2014), `OPUS56`, `V39`, `Track S`, `EXP-Q`, `LPI-`, `SOP-`, `CS-`, `AUDIT-`
- Zero model/vendor/CLI/agent names

## Apros gate

- Staged: `verify_apros_gate.py README.md FINDINGS.md --dupes --strict` -> 0 failures, 0 warnings, exit 0
- Staged PR body `/tmp/pr_body_cgt.md` --dupes --strict -> 0/0, exit 0
- Live read-back `/tmp/pr_live_cgt.md` --dupes --strict -> 0/0, exit 0; body byte-identical to staged except GitHub-added trailing newline

## CI

- `verify` check: PASS (6s), run 52238892221. 100% green, `gh pr checks --watch` exit 0.

## Content summary

- 422 public `Init`-only Lean 4.37.1 theorems, 30 axiom-free, 0 forbidden axioms
- `lake build --wfail` 0 warnings, `leanchecker --fresh` exit 0
- Five pillars: Sprague-Grundy + Bouton; full Conway nim-product field laws with exact closure (`m = 0` or `m = 2^k`) and field (`n = 2^(2^k)`) classifications; subtraction-game periodicity + zero-float Wythoff Beatty with explicit reply move; Conway partizan order/group laws + dyadics + simplicity + number avoidance + every all-small game `< 1/2^n`; certificate kernel with 824/824 Lean==Python fault-code parity (3-mode byte-identical stdlib Python, negative controls, tamper resistance)

## Cleanup

- Removed `/tmp/ship_cgt_definition_pr`, `/tmp/pr_body_cgt.md`, `/tmp/pr_live_cgt.md` (verified absent)
- Source deliverable directory untouched (read-only throughout)
- `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1` maintained on every command
