# PR Receipt: Mixed-Covering and Johnson Certificates (Door 78 rescue)

## Live PR

- **URL:** https://github.com/Foundation-0/quotient-lp-bounds/pull/48
- **Commit SHA:** `be1778144fa1f078375414b844304a82a7a1a5cf`
- **Branch:** `feat/mixed-covering-johnson-certificates`
- **State:** OPEN
- **Files:** 25, all under `studies/mixed-covering-johnson-certificates/`

## What shipped (and what did not)

Shipped: 18 exact-integer Johnson-scheme SDP dual certificates for `A(n,d,w)` upper bounds (all strict vs the SHA-256-pinned Brouwer snapshot fetched 2026-12-29), 10 verified `[[n,n-10,5]]_4` quantum stabilizer codes (8 raise the codetables.de lower bound on `d` from 4 to 5; 2 reproduce known optima), the pure-`Init` Lean 4.37.1 framework file, both exact checkers, the pinned `sources/Andw.html`, README, SHA256SUMS.

Not shipped (deliberate): the `K(7,7,2) >= 1279` mixed-covering lower-bound claim (log prose only, no certificate exists), `BZ.part` (duplicate Lean fragment), discovery logs, vendored `pkgs/`/cache (365 MB), `tmp/` binaries.

## Lean build (exact staged bytes)

- **File:** `studies/mixed-covering-johnson-certificates/CodingTheoryCert.lean`
- **Toolchain:** Lean 4.37.1, `import Init` only
- **Command:** `lean -j1 -M 1500 -DwarningAsError=true CodingTheoryCert.lean` under `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900`
- **Result:** RC=0 (workspace bytes and staged bytes both; staged run needed 2 attempts due to lean-pool contention from concurrent sessions, not the file)
- **Audit:** 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`
- **Honest label:** framework lemmas only (Brouwer-Zimmermann residual bound, stabilizer commutation, LP/SDP weak duality); instantiates no concrete table bound

## R4 replay (exact staged bytes)

- **Entry points:** `check_johnson.py`, `check_linear.py`
- **Modes:** `-I -B`, `-I -O -B`, `-I -B -W error` with `PYTHONDONTWRITEBYTECODE=1`
- **Parity:** 3/3 byte-identical stdout, empty stderr, exit 0, for both checkers
- **Output hashes (identical workspace vs staged):** johnson `662d959615c55cf8ab3ded61a11f95de8c15ded31745216f8223bbd809591854`, linear `b1b890cd53ad62f88583b57e5271f2ddeead455c8ed88eaea7ebf339b5ac9ef7`
- **Mutations rejected:** 10/10 (Johnson certificate tampering)
- **Bare asserts:** 0; **floats in certification paths:** 0

## SHA256SUMS

- **Files covered:** 24 (+ SHA256SUMS itself = 25 committed)
- **Verification:** `sha256sum -c SHA256SUMS` RC=0 on staged bytes before commit

## Hygiene

- **apros gate (`--dupes --strict`):** 0 failures / 0 warnings on staged README.md, PR title, PR body; re-run on the **live** fetched PR title and body: 0/0
- **Live body vs staged body:** byte-identical except a trailing newline added by GitHub; automated-posting line present exactly once
- **Em dashes (U+2014):** 0 in all committed files
- **Internal IDs:** 0 (`Door *`, `Wave *`, `SOP-*`, home paths, session identifiers)
- **@-mentions:** 0
- **Forbidden files:** 0 (`.log`, `.pdf`, `.zip`, `__pycache__`, `.pyc`, `.lake/`, `lake-manifest.json`; no lake project was created, so nothing to delete)
- **Brouwer snapshot pin:** `sources/Andw.html` sha256 `cef981d8ded2d2444e625c9f0a1cbc010db4782a8d43f75e1d7debe6ba07cd55` matches the hash pinned inside `check_johnson.py`

## Cleanup

- Staging directory `$HOME/.cache/pr_stage/qlp-door78/` deleted after live PR verification. PR title/body/live-fetch copies retained in `$HOME/.cache/pr_stage/` (`qlp-door78-PR-TITLE.md`, `qlp-door78-PR-BODY.md`, `live_body.md`, `live_title.md`, `live_pr_meta.json`, `live_files.txt`).

## Honest limits (also stated in the PR)

1. Improvement claims are against the pinned 2026-12-29 table snapshots; N1 tags are provisional with respect to publication priority.
2. The Johnson semidefinite model is a single-author derivation. Certificate arithmetic is exactly verified independently of the float solver, and split caps are recomputed by a second implementation, but the harmonic analysis deserves independent mathematical review before upstream submission to Brouwer.
3. No certified bound falls below any table lower bound (checker-enforced), ruling out contradiction with known constructions.
4. Gap spec for the next round is in `DOOR78_CODING_THEORY_COVERING_WAVE2_REPORT.md` section 5: finish the `K(7,7,2)` certificate under Door 69 verify-then-tag discipline, instantiate at least one concrete bound in Lean, independent review of the Johnson harmonic analysis, literature sweep for the 8 quantum N1 candidates.
