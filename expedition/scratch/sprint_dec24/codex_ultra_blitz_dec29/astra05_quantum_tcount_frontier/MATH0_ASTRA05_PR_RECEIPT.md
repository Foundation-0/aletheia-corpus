# MATH0 ASTRA-05 PR Receipt

Date: 29 December 2026. Shipper: Mistral Vibe (Mistral 5 Flash) running the verified publication workflow.

## Publication

- PR: https://github.com/Foundation-0/math0/pull/498 (OPEN)
- Branch: `feat/clifford-t-fixed-width-arithmetic-frontier`
- Commit: `62cd1a3ae10004af5fb1dab90e8a8c47a6707f7e` (141 files)
- Study directory: `studies/clifford-t-fixed-width-arithmetic-frontier/`
- PR title: "Add fixed-width Clifford+T arithmetic frontier study (19 benchmarks, exact verification)"
- PR body ends with the exact footer: `Posted via an automated research workflow on behalf of ahrazzle.`

## What was shipped

- `verify_quantum_tcount.py` byte-identical to source (SHA-256 `29840e8ba9f39afcea3451831bd273b35c4a735916f50225f4753d0b790afa0f`); exact verification kept intact.
- `circuits/` all 73 published QASM schedules (the task text said 55; the verifier globs every `circuits/*.qasm` and byte-compares `pareto.tsv`, so all 73 are required and were shipped).
- `u14/` (3) and `door32/` (9) prior circuits: required by the pinned `audit/input.sha256` and by hardcoded paths in the verifier.
- `refs/` (pins.json + 19 verbatim QC references), `audit/` (input.sha256, search.json.gz, boards.py, boards.txt, papers.txt, paper_versions.tsv, qa4..qa10.csv, ls.json), `seeds/` (pins.txt + 7 CC BY 4.0 masks).
- `pareto.tsv`, `metrics.json`, `mutations.json`, `lean_handoff_bundle.json` byte-identical (the verifier regenerates and byte-compares all four; bundle SHA-256 `2078e80af10e711db3ab211f369e43df92ecba8462e6f1337ca24caee1bd9a84` confirmed live).
- Reproduction chain: `optimizer.cpp`, `synthesize.py`, `build.py`, `fetch_refs.py`, `fetch_seeds.py`.
- New: `README.md`, `R4.txt` (regenerated in the staged directory, relative paths only), `SHA256SUMS` (140 files).
- No binaries, no `.zip`, no `.log`, no `__pycache__` committed.

Additions beyond the task's explicit file list, made for full reproducibility and license attribution: `synthesize.py` (imported by `build.py`; without it `build.py` is broken), `seeds/` (read by `build.py`; carries the CC BY 4.0 seed attribution the derived gf(2^m) circuits reuse), and the clean `audit/` text pins (boards.py/txt, papers.txt, paper_versions.tsv, qa*.csv, ls.json).

## Verification results

3x R4 exact parity inside the staged study directory (Python 3.14.8, CPU only, no Lean, no GPU):

- `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`: all RC=0, 0-byte stderr, byte-identical stdout SHA-256 `069d484e837661ac399ad90e43c0964d9af158a1a09430e8b2d7c33276b391db` (matches the source report's common hash exactly).
- `PASS 19 benchmarks 73 candidates 12 replays 102/102 rejected` in every run; 102 REJECT lines counted.
- Fresh-clone verification (re-clone of the pushed branch into a separate directory): `sha256sum -c SHA256SUMS` 140/140 OK; one `python3 -I -B verify_quantum_tcount.py` run RC=0, 0-byte stderr, same stdout SHA-256 `069d484e...`, same PASS line.

## apros gate results (verify_apros_gate.py --dupes --strict)

- Staged `README.md`: PASS, 0 failures, 0 warnings.
- Staged PR body: PASS, 0 failures, 0 warnings.
- Re-fetched LIVE PR body (`gh pr view 498 --json body`): PASS, 0 failures, 0 warnings (identical to staged body except GitHub's trailing newline).
- Scrubbed `LEAN_HANDOFF_SPEC.md`: PASS, 0 failures (5 A8 paragraph-length warnings only; the spec is a dense technical handoff document and is not one of the three required 0/0 gate targets).

## Leak hygiene

- Mandated grep (`/home/|ASTRA|OPUS-|CLOUD-U14|Door 32|Braid 5|SOP-|LPI-|CS-|EXP-Q|claude|codex|mistral|gemini|anthropic|openai`) over the entire staged study directory: 0 hits, before and after commit.
- Broader case-insensitive scan (astra, opus, cloud-u14, door 32, braid, sop-, lpi-, exp-q, kg-, audit-, track): 0 hits.
- Em-dash scan over all staged text files: 0 hits.
- Commit message and PR title contain no internal IDs and no model/vendor/CLI names; per the task's zero-vendor-names constraint the usual vendor co-author trailer was deliberately NOT appended to this public commit.

## Scrubbing decisions and the immutable-identifier note (as instructed)

Scrubbed (not hash-pinned by the verifier):

- `optimizer.cpp` line 1 comment: removed the run name; now reads "All-to-all CNOT routing, layered synthesis and binary cubic shifts."
- `LEAN_HANDOFF_SPEC.md`: title changed to "Formalization handoff · pure Init · Lean 4.37.1"; theorem names renamed `u14_adder_exact`→`prior_adder_exact`, `u14_com_exact`→`prior_com_exact`, `astra_adder_exact`→`candidate_adder_exact`, `astra_com_exact`→`candidate_com_exact`, `astra_gf4_exact`→`candidate_gf4_exact`. Bundle SHA-256 reference in the spec unchanged and verified live.

Kept intact as immutable data (renaming would break pinned hashes or the verifier's byte-exact regeneration checks), per the task's escape hatch:

- Directory names `u14/` and `door32/`: hardcoded in `verify_quantum_tcount.py` and pinned by SHA-256 inside `audit/input.sha256` (itself pinned in the verifier).
- `metrics.json` keys `u14/...`, `door32/...`; `mutations.json` labels `U14/...`; `lean_handoff_bundle.json` key `u14Blocks`: all byte-compared against verifier-regenerated output.
- `verify_quantum_tcount.py` internal `u14/` paths and `U14` code labels: exact verification kept intact as instructed.
- `synthesize.py` reads `Path("door32", ...)`: same pinned prior-circuit directory.
- `LEAN_HANDOFF_SPEC.md` line 46 references the immutable bundle key `u14Blocks` in backticks (data key, not prose).

No `astra`/`u14` prose references appear anywhere outside these immutable keys and paths; the README and PR body refer to the prior circuits only as "prior baseline" with the public PR URLs (math0#454, math0#479).

## Honest Law-4 scope (as shipped in README and PR body)

- Headline U0 triples shipped with deltas: qcla_adder_10 79/20/208 (-52 T vs GTO 131; -59 D, -24 C at equal T vs math0#454 79/79/232), qcla_com_7 67/16/120 (-24 T vs GTO 91; -33 D, -5 C vs #454 67/49/125), adder_8 79/27/146 (-74 vs GTO 153), qcla_mod_7 187/55/470 (-17 vs GTO 204; CNOT-dominating alternatives 187/84/330 and 187/108/298 disclosed), ham15-low 85/37/238 (-4), ham15-med 180/82/362 (-13), mod_mult_55 17/6/41 (-3, TT + 512-dim dense), gf2^6..10_mult 69/4/382, 97/5/580, 99/5/712 (-24 vs Fisher 123; -16/-109/-93 vs #454 115/114/805), 135/5/1055, 139/5/1157 (-18 vs Fisher 157).
- Disclosed: FRONTIER_OPEN misses (mod_red_21 70 vs GTO 64; gf2^5_mult 59 vs Fisher 49, V-branch transfer unverified); T-par lower QCLA T-depths 11 and 12 at higher T and CNOT under a different cost model; CNOT trade-offs where the prior baseline uses fewer CNOTs (ham15-low, ham15-med, mod_mult_55, adder_8, selected qcla_mod_7); GTO (arXiv:2612.06602) and Fisher et al. (arXiv:2603.29894) are preprint comparisons, Fisher scoring diagonal signatures at free Clifford completion; pure-Init Lean 4.37.1 formalization of the five bundled endpoints in progress as a companion follow-up, no Lean jobs run.

## Cleanup

- Deleted `$HOME/.cache/pr_stage/math0_clifford_t_frontier` and `$HOME/.cache/pr_stage/math0_clifford_t_fresh` after fresh-clone verification; confirmed gone. No staging directory remains under `$HOME/.cache/pr_stage/math0_clifford_t_frontier*`.
- Source artifacts under the ASTRA-05 scratch directory were not modified (read-only usage throughout).
