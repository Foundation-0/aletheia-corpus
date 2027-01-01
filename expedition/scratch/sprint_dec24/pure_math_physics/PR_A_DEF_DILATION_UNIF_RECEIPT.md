# PR Receipt: Dilation-Defect-Coercivity Unification & Obstructions ([REDACTED_SECRET:private_org_ref])

- **PR URL:** https://github.com/[REDACTED_SECRET:private_org_ref]/pull/76
- **PR number:** 76 (state: OPEN)
- **Commit SHA:** d8438e4c561d9ef4072cd10f61b13a7f85654c94 (single commit, branch `feat/dilation-defect-coercivity-unification` off `main`)
- **Staged folder:** `studies/dilation-defect-coercivity-unification/` (staged at `/tmp/pr_stage_def_dilation_unif`, since removed)

## Staged file SHA-256 (matches shipped SHA256SUMS.txt, `sha256sum -c` PASS)

```
534980c1628bad1a0057ff286c9c53192bad0a56eb0e2d4b4437781e7d08151a  DilationDefectCoercivityUnification.lean
ffa7dcd991905f570b2e464b8dda227af2167f1dfc0466c1b33fe1750d4cead1  MONOGRAPH.md
0e0a5ca2b6d887cef803d0efb2befea87ad950142119a452208e67697a0ca68f  README.md
a1fb4f345e76604000b388a3293b720f503c642e0d0718ba1f96e99797fde1df  verify_dilation_unification.py
2d8320104c314006270b68f4820b38f983cf5af29feb822622aea7d8b1e11617  verify_dilation_unification_independent.py
```

## Sanitization applied (originals untouched)

- `.lean`: 7 doc-comment lines only (removed `Track S21d` internal ID, one `Mastodon 3/5` codename, five em dashes). Every theorem statement and proof byte-identical; verified by diff.
- `.py` (both): docstrings/comments/PASS-banner strings only (removed `Strike 5`, `Mastodon 3/5`, old file names). No logic changes; verified by diff.
- `MONOGRAPH.md`: file-name links updated to public names; internal receipt row replaced with README/SHA256SUMS row.
- Final hygiene grep across all staged files + PR body: 0 hits for `/home/`, `Strike`, `LPI-`, `SOP-`, `K-06`, `Track S`, `#8885`, model/vendor names, em/en dashes, `Mastodon`, `carbon`.

## Verification results (all run from the staged directory)

- `lean -o` (Lean 4.37.1) under host_resource_guard `--pool lean --min-mem-gib 10 --timeout-seconds 240`: **RC=0**, no diagnostics (re-run after comment edits).
- `leanchecker --fresh DilationDefectCoercivityUnification` under same guard: **RC=0**, 0 diagnostics (re-run after comment edits).
- `verify_dilation_unification.py` in modes `-I -B`, `-I -O -B`, `-I -B -W error`: **RC=0 all three, byte-identical stdout** (sha `8d519a89206bfc9a0d70c0ed46abe770bdfd76e3cf69d895cf60d43bb16128c5`), 0 B stderr, 8,899 checks, 12/12 fault kills, 0 pycache.
- `verify_dilation_unification_independent.py` in same 3 modes: **RC=0 all three, byte-identical stdout** (sha `51c25b9e5dbcc57b596b758dc0194f3d23ceab08ae0f1e6145d36b06290a3aad`), 0 B stderr, 1,469 checks, 14/14 tamper kills, 0 pycache.
- **R4 parity verdict: PASS** — dual zero-shared-code exact verifiers agree byte-identically across all three isolated modes.

## Prose gate (verify_apros_gate.py --dupes --strict)

- `README.md`: PASS, 0 errors, 0 warnings
- `MONOGRAPH.md`: PASS, 0 errors, 0 warnings
- `PR_BODY.md` (local): PASS, 0 errors, 0 warnings
- **Live PR body read back via `gh pr view 76 --json body`:** byte-identical to local file; gate **PASS, 0 failure(s), 0 warning(s)** (LIVE_GATE_RC=0)

## Scope honesty

PR body and README state plainly: all 63 theorems are standalone Lean 4.37.1 (`import Std` only, zero `sorry`, zero custom axioms, zero `native_decide`) machine-checked bare-operator and rational-certificate theorems paired with dual exact Python verifiers; no replay of any external interval-arithmetic dataset and no claim of human verification of upstream proofs.
