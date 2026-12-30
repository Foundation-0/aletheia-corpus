# PR Receipt: Cyclotomic Autocorrelation / Ramanujan Bridge

## Live PR

- URL: https://github.com/Foundation-0/math0/pull/481
- Title: Add cyclotomic autocorrelation bridge study
- Branch: `feat/cyclotomic-autocorrelation-ramanujan-bridge` -> `main`
- State: OPEN (mergeStateStatus BLOCKED, awaiting review)
- Commit SHA: `d3fe657a11c61fab93961fb5977e9dfd2ac247da`
- Study path: `studies/cyclotomic-autocorrelation-ramanujan-bridge/`

## Committed files (12)

`CyclotomicAutocorrBridge.lean`, `verify_meta07_exact.py`, `run_r4.py`, `certificates.json`, `seeds.json`, `normal.json`, `bins.txt`, `R4.txt`, `SHA256SUMS`, `README.md`, `lakefile.toml`, `lean-toolchain`.

Excluded per instructions: `*.log`, `.lake/`, `lake-manifest.json`, the internal report and the ping-pong critique memo. `.lake/` and `lake-manifest.json` were deleted before `git add`; `SHA256SUMS` was regenerated over exactly the committed files (verified with `sha256sum -c`, all OK).

## Verification on the exact committed bytes

- Lean theorem count: 23 (imports only `Init`).
- Proof escapes: 0 `sorry` / `admit` / `axiom` / `native_decide` / `unsafe` (grepped).
- Lean build + kernel check: `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh CyclotomicAutocorrBridge'` returned RC=0 (both `lake build` and the fresh `leanchecker` replay exited 0). Toolchain pinned `leanprover/lean4:v4.37.1`.
- R4 parity: `python3 -I -B run_r4.py` returned RC=0 on the committed bytes; three modes (`-I -B`, `-I -O -B`, `-I -B -W error`) produced byte-identical stdout, empty stderr, unchanged inputs, matching `R4.txt`. Transcript SHA-256 `0ec66dcff29777799957dffc00ef23dc2dcd6aef371c49e7d675cd413c88f36b`.
- Mutation count: 5024 rejected alterations (4009 result scalars, 12 pinned bytes, 1003 semantic), matching `R4.txt`.
- Certificates SHA-256 `f3687ea2a02bf22ac6759ba898d93a9f7386e867c46dbc79241a09a993ba7253`.

## apros status

Gate: `verify_apros_gate.py --dupes --strict`.

- `README.md`: PASS, 0 failures (2 A8 paragraph-length warnings on bullet-list blocks; A8 is warning-only).
- Live PR title: PASS, 0 failures, 0 warnings.
- Live PR body: PASS, 0 failures, 0 warnings.
- Zero em dashes, zero `@`-mentions, zero internal IDs, zero host paths, zero model/vendor/CLI names in the README, PR title and PR body. Committed `.lean`/`.py` sources grepped clean of em dashes, host paths and internal IDs.

Note on conventions: the repo's `studies/` layout uses `lakefile.toml` (not `lakefile.lean`); `lakefile.toml` + `lean-toolchain` were provided to match existing studies (echelon-delsarte-schur-lean4, circulant-butson-hadamard-obstructions) and to make `lake build` work.

## Host contention note

The shared host was under heavy load (load average up to 47) from other sessions' Lean jobs during verification. The guarded Lean check succeeded on a retry once the pool and memory window opened; the R4 parity was confirmed via a background run to completion (EXIT_RC=0). No verification step was skipped.

## Part 1 deliverable

`PINGPONG_CRITIQUE_META07.md` (in this workspace, not committed) audits the four headline claims and proposes Round-2 targets: CSS orthogonality of `C(|f|)` vs `C(f)` on the (31,16)/(33,25) seeds for a `[[62/66, k>=12, d>=10]]` qLDPC candidate; the `w = p^2` gate check before generalizing the CW(732) obstruction to Perreault Table-3 orders 164/172/188; and restating the d=199 phase-extraction obstruction as a two-magnitude-spectrum theorem rather than a dimension-universal one.
