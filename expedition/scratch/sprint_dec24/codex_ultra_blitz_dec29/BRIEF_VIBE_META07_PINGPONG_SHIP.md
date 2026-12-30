# Vibe Flash Ping-Pong Critic + math0 PR Shipper: Cyclotomic Autocorrelation / Weighing / Ramanujan Cayley / SIC Obstruction Bridge

Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/meta07_cyclotomic_autocorr_bridge`

## Part 1: Mistral-5-Flash Adversarial Ping-Pong Critique (write BEFORE PR packaging)
Read `META07_CYCLOTOMIC_AUTOCORR_BRIDGE_REPORT.md`, `CyclotomicAutocorrBridge.lean`, and `verify_meta07_exact.py`.
Write `PINGPONG_CRITIQUE_META07.md` (concise, concrete, math-dense, no fluff) covering:
1. **Exactness & Verification Audit**: Confirm whether all 4 headline claims (`1,728` exact zero-PAF sequences of length `54` / `333` classes; `6` Ramanujan Cayley graphs from weighing-matrix supports; restricted nonexistence of proper $CW(732, 169)$ with injective projection mod `183`; $d=199$ SIC quartic identities + entrywise phase-extraction obstruction) are verified by `verify_meta07_exact.py` and `CyclotomicAutocorrBridge.lean` with zero gaps or overstated scope.
2. **Surgical Round-2 Amplification Targets (for Astra / Opus ping-pong)**:
   - Can the weighing-matrix-support -> Ramanujan Cayley bridge directly feed bilayer qLDPC Tanner graphs (targeting $[[n, k \ge 12, d_{\text{circ}} \ge 10]]$ in $\le 6$ CNOT layers) or directed/undirected degree-diameter/cage records? Give exact parameter targets!
   - Can the $CW(732, 169)$ mod-183 obstruction generalize to an infinite congruence family of circulant weighing matrix nonexistence theorems, or kill remaining Perreault Table-3 gaps (`164`, `172`, `188`)?
   - Does the entrywise phase-extraction obstruction for $d=199$ SICs generalize to an exact algebraic obstruction theorem across all Zauner dimensions?

## Part 2: Ship Verified PR to `Foundation-0/math0`
1. Clone `Foundation-0/math0` cleanly into `$HOME/.cache/pr_stage/math0-meta07` (NEVER `/tmp`!). Create branch `feat/cyclotomic-autocorrelation-ramanujan-bridge`.
2. Copy ONLY clean deliverables into `studies/cyclotomic-autocorrelation-ramanujan-bridge/` (do NOT copy `*.log`, `.lake/`, `lake-manifest.json`, or internal ping-pong/critique memos; keep `CyclotomicAutocorrBridge.lean`, `verify_meta07_exact.py`, `run_r4.py`, `certificates.json`, `seeds.json`, `normal.json`, `bins.txt`, `R4.txt`, `SHA256SUMS`, plus a clean `README.md` and `lakefile.lean` / `lean-toolchain` matching `Foundation-0/math0` conventions — check existing `studies/` layout first!).
3. **Mandatory External Writing (`apros`, SOP-24)**: Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write `README.md` + PR title/body in Raz's voice with ZERO em dashes (`—`), ZERO `@`-mentions, ZERO internal IDs (`Door *`, `META-*`, `CLOUD_*`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), ZERO `/home/<user>` paths, ZERO model/vendor/CLI names. Run `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/verify_apros_gate.py" --dupes --strict <files>` and confirm `0` failures! Also scrub any internal IDs/host paths inside `README.md` and committed `.lean`/`.py` comments if present (re-verify after any edit!).
4. **3× R4 Parity + Lean 4.37.1 Verification (on exact committed bytes)**:
   - Run `verify_meta07_exact.py` under `-I -B`, `-I -O -B`, `-I -B -W error` (`PYTHONDONTWRITEBYTECODE=1`).
   - Run Lean build & kernel check via `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh CyclotomicAutocorrBridge'` (confirm `RC=0`, `0` sorry/admit/axiom/native_decide/unsafe).
   - Delete `.lake/` and `lake-manifest.json` before `git add` & `git commit`. Regenerate `SHA256SUMS` for committed study files.
5. Push branch, open PR via `gh pr create --repo Foundation-0/math0`, verify live PR body/title with `verify_apros_gate.py --dupes --strict` (`0` failures), delete `$HOME/.cache/pr_stage/math0-meta07`, and write `MATH0_META07_PR_RECEIPT.md` in the workspace with live PR URL, commit SHA, Lean theorem count, mutation count, R4 parity, and apros status.
