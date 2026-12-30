# Receipt: continuum#102 ping-pong (commit 513dc19a) + math0#54 tracker update

Date: 2026-12-30 (UTC). Executor: automated research workflow on behalf of ahrazzle.

## Part 1: Foundation-0/continuum#102

### Commits inspected
- `513dc19af4fd175f9c0d76995e5d0f2c4e7254cb` ("Bridge: settings of the counting runs and a blind test, registered before either is evaluated", 2026-12-30T18:23:26Z, author orda-aska).
- Confirmed via `gh pr view` that this IS the current head of PR #102 (branch `bayan/amazing-sagan-la2z5w`); no newer commits were pushed after it.
- Full clone of PR #102 head staged at `$HOME/.cache/pr_stage/continuum_102_check/` (since deleted, see below).

### What 513dc19a registered
Single-file change: `studies/entropic-madelung-equilibrium/PREREGISTRATION_BRIDGE.md` (+33/-0, status M). No scripts, no data files, no hashes/seeds/checksums added. SHA-256 of the file at head: `a118ea24b4b0574a7c63c998a8d45676b185e1fa65e759f0839e71ca0591dfde`.

The new dated entry (2026-12-30T18:23Z) registers:
1. A correction: the pole-condition miss (s_n + 2s_phi = 0) is below 2e-6 up to phase 2 + 1e-11 (not 1e-10); 4e-6 at 1e-10, 1e-5 at 1e-9. Of 13 variants of (0.9, 0.1, 30), ten hand over at 1e-8, three at 1e-10.
2. Trial-run table for (0.9, 0.1, 100) with the solver taking over with points at rest and no pole correction: L (expected 0.6404) passes only in the 2 + 1e-9 hand-over column (0.6409-0.6411 at tol 1e-7/800 pts; 0.6405 at tol 1e-8/1120 pts); fails at 1e-10 (7.11; 1.073-1.076) and at 1e-8 (1.6-12; 1.4-3.7). Largest |Ric3| at phase 2.5 is 3.083-3.087e-7 across all seven 1e-9 variants. Author honestly declares the 1e-9 choice was made after seeing the table, so trial runs do not count.
3. A blind test (B1-B3) on two unevaluated slice sets (tol 1e-9 with 800 points; tol 1e-7 with points 1.6x closer): B1 predicts |Ric3| = 3.085e-7 within 1% at phase 2.5 and L = 0.6404 within 1% from 2 + 1e-9; B2 predicts the 1e-9 set beats both table rows from 2 + 1e-10; B3 predicts no improvement from 2 + 1e-8 (round-off limited, L fails). The blind slice sets are NOT in the repo; nothing blind was opened.
4. Counting runs (started only after the entry was public): run 1 = 800 points / tol 1e-8 / 800 points after hand-over; run 2 = 1120 points / tol 1e-9 / 1120 points after. Hand-over at phase 2 + 1e-9 in both, smoothing width 0.035, no pole correction after. Limits unchanged: runs agree to 5%, constraint errors below 5%, T1-T7 as registered, L within 2% of 0.6404. If they disagree or L fails, the case is reported unresolved with no further setting changes.

### Sibling PR activity since 18:23Z
- #101: no new commits or comments (last update 17:53:36Z).
- #104: no activity (last update 2026-12-29T23:40:42Z).
- #106: one new comment at 18:26:58Z from ahrazzle (ours) on arm64 `long double` being binary64 vs x86 extended precision for the M1 Max replication at `9a87dc4`; head unchanged at `9a87dc4e1a1536a53c427d0c232de1bb2b09fc16`. Acknowledged in our #102 reply (referenced once as #106).

### x86_64 verification performed (host: x86_64, CUDA_VISIBLE_DEVICES="", PYTHONDONTWRITEBYTECODE=1, python3 -I -B)
 Independent script `x86_check_513dc19a.py` (staged under `$HOME/.cache/pr_stage/`, SHA-256 `95fd5e5e579ed158aa18b240eac062a3e057623eb9ab5d5fa6aa842cffe9782a`; output SHA-256 `672e349f8560015dd3997ada766c24913681bdd9049c7040e15bde333cdd7fd1`). Final run: exit code 0, "RESULT: all checks passed". Checks:
1. L target from the registered law: (cos(pi/4)/cos(pi/20))^(4/3) = 0.640452, matching registered 0.6404 within the 2% limit (rel dev 0.008%) and our own direct constant-K evolution values 0.640449/0.640452 (posted 17:53:33Z).
2. Trial-table consistency: all 2 + 1e-9 column cells within 0.11% of 0.6404 (pass); all 1e-10 and 1e-8 column cells outside the 2% limit (fail), as registered.
3. Error-scaling band: checkable cell 7.11 -> 1.0745 gives factor 6.62, inside the stated 3-8 band; band implies effective order 0.48-0.90 per decade (sublinear, mixed truncation + round-off signature).
4. B1 sharpness: predicted 3.085e-7 is the midpoint of observed 3.083-3.087e-7; spread 0.130% of prediction, inside the 1% band.
5. Architecture digit budget at hand-over 2 + 1e-9 (pi - T ~ 1e-9): binary64 keeps ~6.2 significant digits in (pi - T); x86 80-bit extended keeps ~9.5 (host reports 16-byte long double, 8-byte double). Implication: the slice digit-loss error and the B3 round-off floor are precision-model dependent and may shift ~1 decade on arm64/binary64.
6. Pole-miss growth per decade of hand-over phase: factors 2.0 and 2.5 (2e-6 -> 4e-6 -> 1e-5), much slower than pure round-off scaling.
- No repo scripts were run: 513dc19a adds no runnable scripts, and running the bridge solvers was neither possible (not in repo) nor appropriate (counting runs are orda-aska's, registered as started after the entry went public).

### Live comment (posted and re-verified)
- URL: https://github.com/Foundation-0/continuum/pull/102#issuecomment-8231714710
- Content: confirms independent x86_64 inspection of 513dc19a (head, no newer commits), the file SHA-256, the L = 0.640452 recomputation, trial-table consistency, the 6.6x error-scaling factor and its sublinear-order implication, the off-grid counting-run observation, B1 sharpness, the binary64 vs x86-extended digit-budget checkpoint with a forced-binary64 control-run proposal, and the exact next x86_64 step (independent re-derivation of L at phases 2.1/2.5 in both precisions vs B1-B3 and the 5% limit).

## Part 2: Foundation-0/math0#54 tracker update

### Verified live state
- math0#510: OPEN, head `4da3ec5cf87277baa7c3b25276c38328fd66c370` (branch `feat/hypergraph-turan-ramsey-flags`), not merged.
- math0#511: OPEN, head `18f708eaf0071fd4e86da2c23cb2a10a7e24385b` (branch `feat/hagihara-example-3-7-sign-changes`), not merged.
- math0#54 latest comments (17:34:29Z and 18:41:35Z, both ahrazzle) record PRs #505-#509 and dataset v2 updates; #510/#511 and the hypergraph-flag-algebra-certificates dataset were NOT yet recorded, so the update does not duplicate anything.

### Live comment (posted and re-verified)
- URL: https://github.com/Foundation-0/math0/issues/54#issuecomment-8231715714
- Content: one structured update covering PR #510 (16/16 certificates, 6,584 models, 122 PSD blocks, 6 sharp bounds, 90/90 adversarial probes rejected, 259/259 mutations killed, 3x parity verified, 16/16 tagged N0), PR #511 (Hagihara arXiv:2611.10920v2 Example 3.7, entire open (beta, alpha) gap closed unconditionally for all real t below alpha; 14/14 exact checks, 346/346 mutations killed, 12/12 parity runs, tagged N1_provisional; public proof contribution link), and the companion HF dataset ahrazzle/hypergraph-flag-algebra-certificates (commit 4acfeafa83a3ae575d7d13766de4b3355892e80e, Apache-2.0).

## Gate and leak-scan results (both comments)

| Comment | Staged gate (`--dupes --strict`) | Live re-fetched gate | Leak scan (staged + live) |
|---|---|---|---|
| continuum#102 (8231714710) | 0 failures, 0 warnings (exit 0) | 0 failures, 0 warnings (exit 0) | 0 hits |
| math0#54 (8231715714) | 0 failures, 0 warnings (exit 0) | 0 failures, 0 warnings (exit 0) | 0 hits |

- Gate command: `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict <file>` with PYTHONDONTWRITEBYTECODE=1.
- Leak scan regex covered: /home/<user>/ and /Users/ host paths, em dash U+2014, en dash U+2013, @-mentions, internal IDs (OPUS-*, ASTRA-*, LPI-*, SOP-*, CS-<digit>, EXP-Q*, Track S*), model/vendor/CLI names. Zero hits on staged and live bodies.
- Both live bodies end with the exact footer line `Posted via an automated research workflow on behalf of ahrazzle.` (verified as last non-empty line, exactly one occurrence each).
- Live bodies re-fetched via `gh api` match the staged files byte-for-byte except trailing newlines added by the API.

## Staging cleanup
- `$HOME/.cache/pr_stage/continuum_102_check/` (full clone of PR #102 head): DELETED (verified absent after removal).
- No staging ever touched /tmp. Remaining small staged artifacts (comment drafts, live re-fetches, check script) sit in `$HOME/.cache/pr_stage/` alongside pre-existing files from other sessions.
