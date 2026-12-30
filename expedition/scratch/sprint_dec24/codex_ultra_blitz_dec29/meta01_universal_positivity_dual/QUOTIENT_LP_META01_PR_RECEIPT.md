# Quotient-LP PR Receipt: Universal Positivity Dual

Internal workspace receipt. Not external writing.

## PR

- URL: https://github.com/Foundation-0/quotient-lp-bounds/pull/47 (OPEN)
- Repo: Foundation-0/quotient-lp-bounds, base `main`
- Branch: `feat/universal-positivity-dual-bounds`
- headRefOid: `6e47fe6b841247a8a32ee2f6a32336d091afa5cf`
- Local HEAD at commit: `6e47fe6b841247a8a32ee2f6a32336d091afa5cf` (MATCH: True)
- Live body byte-identical to the locally gated `PR_BODY.md` (diff empty)
- Title: `feat(studies): add universal positivity dual bounds (exact S^4 ceilings, Landau bracket, S^2 orbit bounds)`
- Staging clone `$HOME/.cache/pr_stage/qlp-meta01` deleted after push

## Staged files (13, all under `studies/universal-positivity-dual-bounds/`)

R4.txt, README.md, REPORT.md, SHA256SUMS, UniversalPositivityDual.lean,
coefficients.json, formal_receipt.txt, gaussian.json, lakefile.lean,
lean-toolchain (v4.37.1), run_r4.py, verify_exact.py, witnesses.json.

## Exclusions and scrub actions

- Excluded: `sources.json` (48 internal `../door*` sibling paths), `prepare_inputs.py`
  (internal `door{n}_*` extractor globs), `check_formal.sh` (host path under
  `~/.gemini/...`), `astra_ultra_meta01.log`, `vibe_qlp_meta01_pingpong_pr.log`,
  `PINGPONG_CRITIQUE_META01.md` (per instructions), `__pycache__`, `.lake/`,
  `lake-manifest.json` (deleted after the Lean build).
- `verify_meta01_exact.py` renamed to `verify_exact.py` (filename carried the
  internal id); `sources.json` dropped from PINS; `provenance()` removed;
  `run_r4.py` `--sources` mode removed; REPORT.md references to the excluded
  files reworded; wire-count sentence updated 5,907 -> 5,800 and
  "four pinned inputs" -> "three pinned inputs".
- `META01_UNIVERSAL_POSITIVITY_DUAL_REPORT.md` renamed to `REPORT.md`.
- Final sweep over all staged bytes: 0 em dashes (U+2014), 0 hits for
  door/meta01/meta-/cloud_/lpi-/sop-/cs-<digit>/kg-/track s//home//Users/
  w18-/w19-/exp-q/audit-.
- `UniversalPositivityDual.lean` is byte-identical to the workspace original
  (sha256 bfdd08a5a77ed777b36bcbb2610973210f8792b1d8f8a9d7380f03e9e74f33f3).

## Verification evidence (on exact committed bytes; tree clean at commit)

- Python 3-mode R4 parity, single pass of each mode via
  `python3 -I -B run_r4.py --record`: `-I -B`, `-I -O -B`, `-I -B -W error`
  all exit 0, stderr empty, byte-identical stdout sha256
  `5647d0a5a873f7eeb5c73ead9344ab2e1161462e96ff1e9d6f98dce3c0ab444b`.
  Rejections: 1440 proof/comparison/parser mutations, 5800 wire
  single-token serialization changes. "exact audit passed". Receipt in R4.txt.
- Lean 4.37.1 under host_resource_guard
  (`--exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc
  'lake build && lake env leanchecker --fresh UniversalPositivityDual'`):
  RC=0. `lake build`: "Build completed successfully (5 jobs)".
  leanchecker negative control (nonexistent module): exit 1
  "Could not find any oleans", so the RC=0 is a real check.
  0 sorry/admit/axiom/native_decide/unsafe; imports: Init only.
  Guard logs preserved in workspace as `lean_guard_output.log` and
  `lean_guard_attempts.log`.
- Guard contention note: attempts 1-5 returned RC=2 (POOL_FULL held by other
  sessions, then INSUFFICIENT_CPU_RAM at 8.69 GiB < 10 GiB required; machine
  load average reached 60 on 16 cores from concurrent sessions). Attempt 6
  acquired the slot and passed. Direct unguarded `leanchecker --fresh` runs
  hang under this load; the guarded path is the valid verification route.
- SHA256SUMS regenerated over the final 11 manifest files; `sha256sum -c`
  all OK; manifest completeness rule (exact file-set match per run_r4.py)
  verified separately. `.lake/` and `lake-manifest.json` deleted before commit.

## apros gate results

- Gate script path note: the task-specified
  `$HOME/.gemini/config/plugins/aletheia-research/scripts/verify_apros_gate.py`
  does not exist on this machine; used the skill-canonical
  `$HOME/Projects/expedition/scripts/verify_apros_gate.py` (840 lines,
  same A1-A8 rule set).
- `README.md`: `--dupes --strict` PASS, 0 failures, 0 warnings.
- `PR_BODY.md` (local): `--dupes --strict` PASS, 0 failures, 0 warnings.
- Live PR body + title (fetched via `gh pr view --json`): PASS,
  0 failures, 0 warnings.
- PR body closes with the required blockquote line
  "> Automated posting by agentic team with human oversight."
- Zero em dashes, zero @-mentions, zero internal ids, zero host paths,
  zero model/vendor/CLI names in README, title and body.

## Part 1 deliverable

`PINGPONG_CRITIQUE_META01.md` written in the workspace before packaging:
verification audit of all four headline claims with edge cases (axial-family
t in [30,48] outside the script screen; antipodality theorem prose-bridged
not formalized; prior work already excludes 73; bracket width 2.39e-5 misses
1e-5) and round-2 targets (S^3 d=4 strength 5/7 with D=10/20 and antipodality
ranges N<=23/43; S^5 d=6 with D=21/56 and ranges N<=47/117; S^2 not portable;
ternary shell t=2,3 at n=18/27, j=16/24; K_3(11,2) and K_3(13,2) mod-3
residue rows; subspace congruence row at (q,k)=(3,4),(2,7); Landau closure via
primal degree 156->312, bandwidth cap 540->1080, kernel window exponent 2->4).
