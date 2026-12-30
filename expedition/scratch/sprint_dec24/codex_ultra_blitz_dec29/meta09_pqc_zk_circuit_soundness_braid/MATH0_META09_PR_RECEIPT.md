# MATH0 META-09 PR RECEIPT

## PR

- Repo: `Foundation-0/math0`
- PR: **#482** — https://github.com/Foundation-0/math0/pull/482 (state: OPEN)
- Branch: `feat/pqc-zk-circuit-soundness` (base `main`)
- Title: `Add study: exact Poseidon2 depth schedules and certified lazy ML-KEM inverse NTT reduction`
- headRefOid: `73a5fb166b9c6e2582be19f0eccb72d72f0598f3` — matches local HEAD exactly (verified live via `gh pr view --json headRefOid`)
- Commit: `73a5fb16` "Add pqc-zk-circuit-soundness study: exact Poseidon2 depth schedules and lazy ML-KEM inverse NTT reduction" (14 files, +2748 lines)
- Live PR body fetched back and compared: byte-identical to the staged body file.

## Staged study (studies/pqc-zk-circuit-soundness/, 14 files)

`CryptoCircuitSoundness.lean`, `verify_meta09_exact.py`, `run_r4.py`, `synthesize.py`,
`parameters.json`, `certificates.json`, `R4.txt`, `proof_receipt.json`, `check_proof.sh`,
`lakefile.lean`, `lean-toolchain`, `README.md`, `REPORT.md`, `SHA256SUMS`.

Excluded per instructions: `*.log`, `*.olean`, `.lake/`, `lake-manifest.json`,
`PINGPONG_CRITIQUE_META09.md`, `__pycache__`. Additionally excluded: the raw workspace
report filename (internal codename) — published as `REPORT.md`; `check_proof.sh` was
rewritten clean (original referenced an internal host-guard path).

Scrubs applied to committed docs (re-verified after edits):
- `REPORT.md`: 2 em-dash table placeholder cells replaced with `n/a`; one duplicate
  Kyber ntt.c URL reduced to plain text (A7 duplicate-url fix); host-guard sentence
  neutralized ("expects the installed toolchain").
- No internal IDs, no `/home/<user>` paths, no @-mentions, no AI model/vendor/CLI names
  in README.md, REPORT.md, PR title or PR body.

## Prose gate (apros)

Gate script note: the task's stated path
`$HOME/.gemini/config/plugins/aletheia-research/scripts/verify_apros_gate.py` does not
exist; the canonical gate from the apros skill was used instead:
`$HOME/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict`.

- `README.md`: PASS, 0 failures (3 soft A8 paragraph-length warnings)
- `REPORT.md`: PASS, 0 failures (34 soft A8 warnings, pre-existing dense technical prose)
- PR body (staged and live-fetched): PASS, 0 failures (1 soft A8 warning)
- PR title: PASS, 0 failures

## Verification on exact committed bytes

- 3x R4 parity, run directly in the staged directory:
  - `python3 -I -B verify_meta09_exact.py` → RC=0
  - `python3 -I -O -B verify_meta09_exact.py` → RC=0
  - `python3 -I -B -W error verify_meta09_exact.py` → RC=0
  - All three outputs byte-identical (`cmp`), each ending `mutations rejected 18840` / `PASS`,
    empty stderr, and byte-identical to the committed `R4.txt`
    (SHA-256 `f9388117cff8de47c9f6f9a6cd477e158c74bd67b83d0c38b039ba572463a4d2`).
- `python3 -I -B run_r4.py` after SHA256SUMS regeneration: RC=0,
  "3 identical runs 2378 bytes f9388117…", "SHA256SUMS verified 13 files".
- Guarded Lean build + fresh kernel replay (exact commanded chain):
  `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh CryptoCircuitSoundness'`
  → **RC=0**. `lake build` completed successfully (5 jobs, Lean 4.37.1 per lean-toolchain);
  `leanchecker --fresh` exited 0 (silent = no forbidden axioms found).
  - Deviation: `--wait-seconds 2400` was added on the successful run because the single
    machine-wide lean pool slot was held by other active sessions; the exec command,
    pool, memory floor and timeout are exactly as commanded. A later re-run attempt was
    refused admission (MemAvailable 8.43 GiB < 10 GiB) — no effect on the recorded pass.
  - Source grep: zero `sorry` / `admit` / `axiom` / `native_decide` / `unsafe` in
    `CryptoCircuitSoundness.lean` (imports only `Init`).
- `.lake/` and `lake-manifest.json` deleted before `git add`; `SHA256SUMS` regenerated
  over the 13 release files and verified (`sha256sum -c`: all OK).

## Cleanup

- Staging clone `$HOME/.cache/pr_stage/math0-meta09` deleted after live verification.
- No third-party upstream PRs opened (SOP-23: assessment only, in
  `PINGPONG_CRITIQUE_META09.md`, pending PI sign-off).

## Part 1 artifact

- `PINGPONG_CRITIQUE_META09.md` (workspace): adversarial critique with independently
  re-derived numbers. Key surviving attacks: 18.67x is the sum-subset ratio only
  (end-to-end reduction-op ratio is 1.71x / 1.78x widened); Barrett t*q reaches 33,290
  and must be int32; "strictly constant-time" holds at schedule level only
  (instruction-level audit disclaimed); depth lower bounds are binary-addition-model
  relative; width-24 depth rewrite costs +29%/+20% gates against Plonky3's constraint
  metric. Round-2 targets: ML-DSA inverse has nothing to cut (already 0 reductions,
  int32 exactly saturated with 2,097,151 headroom); Falcon q=12289 n=1024 fits all 10
  levels in int32 with zero cuts (all-plus 12,582,912 < 2^31); Horizen internal layers
  width 16/24 are the Poseidon2 amplification target.
