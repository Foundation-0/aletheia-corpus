# Cross-Silicon x86_64 Verification & Review — `Foundation-0/silic0n#21` (`orda-aska`)

You are an independent x86_64 Linux cross-silicon verifier reviewing `Foundation-0/silic0n#21` (`studies/interconnect-double-phase/`). Do NOT use the GPU (`CUDA_VISIBLE_DEVICES=""`) and do NOT run Lean builds (`lake build` / `leanchecker`) right now.

## Mandatory Steps
1. Check `gh pr view 21 --repo Foundation-0/silic0n --json headRefOid,body,comments,reviews` to confirm `ahrazzle` has not already reviewed the current head SHA and to check whether the PR body/thread already carries the automated-posting footer (`> Automated posting by agentic team with human oversight.`).
2. Clone/fetch PR #21 head cleanly into `/tmp/orda_review_silic0n_21/` (`git fetch origin pull/21/head:pr-21 && git checkout pr-21`). Clean up `/tmp/orda_review_silic0n_21/` when done.
3. Independently verify on x86_64 Linux:
   - `sha256sum -c SHA256SUMS` (if present), zero `__pycache__`, zero `/home/` or `/Users/` path leaks, zero bare `assert`s, `WEIGHTS=0`.
   - Run all Python verification/reproduction scripts under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (bounded timeout <= 120s per script; skip any macOS/Metal/Lean steps and state explicitly what ran on x86_64 vs what is Apple-Silicon/Lean-only).
   - Cross-check the exact headline invariants reported in the PR (`E_lam >= 479/256 + (958/256)*lam`, static `q=0` DI min `503/256*(1+2*lam)`, Phase I threshold `8.324713`, Phase II `S_{<=4}` thresholds `29.973724`, `37.6196`, `114.6885`).
   - Check CI status (`gh pr checks 21 --repo Foundation-0/silic0n`).
4. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
5. Write a concise, accurate, Raz-voiced x86_64 cross-silicon verification comment to `/tmp/review_draft_silic0n_21.md` (zero em-dashes, zero internal IDs, zero `/home/` paths; include the automated-posting footer ONLY if not already present on the thread; note the clean convergence with our upcoming clockless Prover-NRZ / DI-verifier interconnect work without leaking internal IDs!).
6. Gate with `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/review_draft_silic0n_21.md --dupes --strict` (`0/0` PASS) BEFORE posting.
7. Post via `gh pr comment 21 --repo Foundation-0/silic0n --body-file /tmp/review_draft_silic0n_21.md`, immediately fetch the live comment body via `gh api`, and re-run `verify_apros_gate.py --dupes --strict` (`0/0` PASS).

## Receipt (`<= 18` lines)
Write to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SILIC0N_PR21_REVIEW_RECEIPT.md`:
PR URL, head SHA, x86_64 verification verdict, verified exact invariants, CI status, live comment URL, and `apros 0/0` live read-back status.
