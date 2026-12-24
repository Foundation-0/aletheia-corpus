You are an independent mathematical and systems verification researcher auditing the public repository `https://github.com/dcherrera/Pantheon` (and checking top sibling ML/systems repos of `dcherrera` if needed) as part of a clean-room scientific collaboration.

STRICT LEGAL & HYGIENE RULES:
1. NEVER copy source code from any AGPL/copyleft repository into our output artifacts. Write ONLY clean-room mathematical descriptions, independent Python verification oracles built from first principles, and concise analytical findings.
2. NEVER run `git push`, `gh pr create`, or `gh issue create`. Read-only clone + local analysis ONLY.
3. NEVER use bare `assert` in any Python script you write (use explicit `if not cond: raise RuntimeError(...)` or count failures).
4. NEVER include absolute host home paths (`[REDACTED_SECRET:unix_home_path]`) in output JSON/MD/receipt files. Use relative paths or repo names only.
5. Before exiting, clean any hidden dotfiles/caches (`.agents .aws .claude .cursor .eden .envrc .gemini .hg .husky .mcp.json .muse .sl __pycache__`) from your working directory.

MISSION:
Working inside your CWD (`$HOME/.cache/aletheia-work/dcherrera_pantheon_audit`), do the following:
1. Shallow-clone `https://github.com/dcherrera/Pantheon.git` into `./repo` (skip if already present).
2. Inspect license, CLA, CONTRIBUTING, README, open issues/PRs (via `gh issue list --repo dcherrera/Pantheon` and `gh pr list --repo dcherrera/Pantheon`), and core source files of `Pantheon`:
   - Identify the exact license (`LICENSE*`), whether `.cla/signatures.md` / `CLA.md` / DCO exists (compare with `Foundry` and `tensorswarm` which have AGPL-3.0-or-later + CLA!).
   - Locate and dissect the two core mathematical / systems claims:
     (a) The `QWEN35_FUSE` / deterministic GPU-vs-CPU logit equivalence mechanism (what exact invariant is claimed? What bitmasks/flags/precision modes are involved? Are there rounding/non-associativity/overflow edge cases?).
     (b) The memory admission / scheduling controller (`admitted + r <= MemAvailable - reserve` or equivalent): extract the exact mathematical inequalities, integer/unit conversions (KiB vs MiB vs bytes), concurrency/TOCTOU or negative-available edge cases, and queue/eviction invariants.
   - Check if there are any other subtle bugs, off-by-ones, integer overflows, or clean-room theorem opportunities in `Pantheon`.
3. Write an independent, 0-shared-code exact Python oracle `verify_pantheon_invariants.py` (using `fractions.Fraction`, exact `int`, explicit checks, 0 bare `assert`s) that mathematically tests:
   - Exact admission-control inequalities, boundary cases (`MemAvailable < reserve`, zero/negative request, concurrent reservation races, fragmentation/eviction monotonicity, integer division truncation errors).
   - Exact floating-point / fused-op associativity & deterministic-reduction bounds (e.g., exact `Fraction` vs IEEE-754 float32/bf16 fused vs unfused error envelopes and bit-identity conditions).
4. Run `verify_pantheon_invariants.py` under all three R4 flags:
   - `python3 -I -B verify_pantheon_invariants.py`
   - `python3 -I -O -B verify_pantheon_invariants.py`
   - `python3 -I -B -W error verify_pantheon_invariants.py`
5. Save `PANTHEON_AUDIT_CERT.json` and a crisp `PANTHEON_AUDIT_SUMMARY.md` (`<= 60` lines) in your CWD (NOT inside `./repo`), remove `./repo` (or keep `./repo` cleanly separated — actually REMOVE `./repo` after reading so our audit dir is 100% clean-room with ZERO AGPL files!), clean hidden dotfiles, and write a compact receipt (`<= 25` lines) to BOTH `./dcherrera_pantheon_audit_receipt.txt` AND `$HOME/Projects/expedition/scratch/dcherrera_pantheon_audit_receipt.txt` containing:
   - `LICENSE=...`
   - `CLA_REQUIRED=...` (YES/NO + exact details)
   - `OPEN_ISSUES=... OPEN_PRS=...`
   - `CHECKS_PASSED=.../...`
   - `CERT_SHA256=...`
   - `KEY_FINDINGS` (concise numbered list of concrete verified bugs, boundary anomalies, and clean-room theorem seams)
   - `VERDICT=PASS`
