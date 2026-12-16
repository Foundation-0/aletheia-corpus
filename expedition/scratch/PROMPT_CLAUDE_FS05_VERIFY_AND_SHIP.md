ALETHEIA-SCOPE: systems

Your sibling solver (`qwen4-max`, `task-58994`) already completed the mathematical derivation, exact `10^7` sieve extension, `verify_fs05_affine_prime_triple.py`, `FS05_AFFINE_PRIME_TRIPLE_CERT.json`, `SOP27_WHY_PEEL_FS05_AFFINE_PRIME_TRIPLE.md`, and `FUTURE_BACK_UNLOCKS.md` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_fs05_affine_prime_triple/`, and hit its session-turn cap (`rc=53`) right before final audit, `Foundation-0/math0` PR shipping, and receipt generation!

Execute a fast, rigorous cross-architecture audit + PR shipment (< 10 minutes):

STRICT GUARDRAILS:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md` before drafting the `Foundation-0/math0` README, public treatise, PR body, and tracker note. Author+committer: `Ahraz Arifuddin <shahid@askaconsult.com>`, ZERO `Co-Authored-By` trailers, ZERO internal IDs (`LPI-*`, `SOP-*`, `EXP-*`, `FS-05`, `Track S*`, `KG-*`, `CS-*`, `K-15`, `AUDIT-*`), ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO AI/model/vendor names, ZERO bare `assert`s.
2. Clone `https://github.com/Foundation-0/math0.git` into `$HOME/.cache/aletheia-work/math0_fs05_prime_triple` and delete the clone cleanly after pushing & fresh-clone verifying (`CLEANUP_OK`). `PYTHONDONTWRITEBYTECODE=1`, `python3 -I -B`, `LAKE_BUILDS=0`, `THIRD_PARTY_PRS=0`.

STEP 1 — INDEPENDENT ADVERSARIAL AUDIT OF `qwen4-max`'s ARTIFACTS
- Read all files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_fs05_affine_prime_triple/`:
  - `SOP27_WHY_PEEL_FS05_AFFINE_PRIME_TRIPLE.md`
  - `FUTURE_BACK_UNLOCKS.md`
  - `verify_fs05_affine_prime_triple.py`
  - `FS05_AFFINE_PRIME_TRIPLE_CERT.json`
  - `FS05_RESEARCH_EXTENSION_1E7.json` (and `research_sieve_extension.py`)
- Independently verify every mathematical claim, formula, congruence obstruction, unconditional vs conditional boundary, and exact sieve count (check for any off-by-one, missing divisor case, overclaimed unconditional statement, bare `assert`, or host path leak; fix any flaw cleanly and re-run!).
- Confirm `verify_fs05_affine_prime_triple.py` is **stdlib-only**, runs in `< 15s`, has `0` bare `assert`s, passes byte-identical 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`), and rejects `>= 3` negative mutations.
- Confirm `BEDROCK_MARKER` in `SOP27_WHY_PEEL_FS05_AFFINE_PRIME_TRIPLE.md` (add `BEDROCK_MARKER: YES` if peel reaches true bedrock with no unpeeled new N1 surprises, else `NO` and note why).
- Run `$HOME/.local/bin/aletheia audit-check` & `--safety-scan --safety-max-file-bytes 33554432` on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_fs05_affine_prime_triple` (fix any finding cleanly!).

STEP 2 — SHIP TO `Foundation-0/math0` (FIRST-TRY MERGE-READY PR)
- Clone `https://github.com/Foundation-0/math0.git` to `$HOME/.cache/aletheia-work/math0_fs05_prime_triple`, branch `feat/polycube-excess-affine-prime-triple` from `origin/main`.
- Stage a clean public package directory (e.g., `polycube_excess_prime_triples/`) containing:
  - `README.md` (`apros` prose, clear UNCONDITIONAL vs CONDITIONAL scope table, honest `N0`/`N1` accounting, reproduction commands),
  - `THEOREMS_AND_PEEL.md` (clean public mathematical exposition — ZERO internal IDs or model names),
  - `FUTURE_BACK_UNLOCKS.md` (clean public open directions),
  - `verify_fs05_affine_prime_triple.py` (stdlib-only, renamed cleanly if helpful e.g. `verify_polycube_prime_triples.py` or keep matching name consistently across workflow & SHA256SUMS),
  - `FS05_AFFINE_PRIME_TRIPLE_CERT.json` (or matching clean public cert name e.g. `POLYCUBE_PRIME_TRIPLES_CERT.json` — ZERO `FS05` internal IDs in public filenames or contents!),
  - `SHA256SUMS` (`sha256sum -c SHA256SUMS` PASS from inside the directory).
- Add path-scoped GitHub Actions workflow `.github/workflows/verify-polycube-excess-prime-triples.yml` running 3-mode verification (`-I -B`, `-I -O -B`, `-I -B -W error`) and `sha256sum -c SHA256SUMS`.
- Verify locally + fresh-clone: `3x -I PASS`, `sha256sum -c SHA256SUMS PASS`, `$HOME/.local/bin/aletheia audit-check` & `--safety-scan` PASS (`0` findings, `0` pycache, `0` bare asserts, `0` host paths, `0` internal IDs).
- Commit (`Ahraz Arifuddin <shahid@askaconsult.com>`, `0` trailers), push, open PR on `Foundation-0/math0` via `gh pr create --body-file - <<'EOF'` (`apros`), and post a concise update on `Foundation-0/math0#54`.
- Clean up `$HOME/.cache/aletheia-work/math0_fs05_prime_triple` (`CLEANUP_OK`).

STEP 3 — CLEAR AUTO-PEEL HOOK, AUDIT LOG & RECEIPT
- Check `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/breakthrough_autopeel_check.py --scan`; if `frontier_fs05_affine_prime_triple` or `frontier_fs05_affine_prime_triple__emergence` is listed, mark it peeled cleanly if `BEDROCK_MARKER: YES` (`--mark-peeled <cluster_id> --treatise [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_fs05_affine_prime_triple/SOP27_WHY_PEEL_FS05_AFFINE_PRIME_TRIPLE.md`).
- Append concise SHA-256 verification entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
- Write `<= 25`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/fs05_affine_prime_triple_receipt.txt` summarizing:
  - Exact proved theorems (`UNCONDITIONAL` vs `CONDITIONAL`), exact `10^7` sieve / Hardy-Littlewood ratio, any adversarial fixes applied to `qwen4-max`'s draft
  - `N0`/`N1`, `BEDROCK_MARKER`, `K15_STATUS`
  - `PR_URL`, `COMMIT_SHA`, `TRACKER_URL`, `VERIFY_3X_I`, `CERT_SHA256`, `SHA256SUMS`, `AUDIT_CHECK`, `SAFETY_SCAN`
  - `BARE_ASSERTS=0 PATH_LEAKS=0 INTERNAL_IDS_PUBLIC=0 LAKE_BUILDS=0 THIRD_PARTY_PRS=0 CLEANUP_OK`
