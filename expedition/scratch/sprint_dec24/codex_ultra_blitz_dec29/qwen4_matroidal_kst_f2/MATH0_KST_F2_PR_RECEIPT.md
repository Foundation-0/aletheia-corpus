# MATH0 KST F2 PR Receipt

- PR: https://github.com/Foundation-0/math0/pull/495 (OPEN)
- Branch: `feat/binary-matroidal-kst-k35` -> base `main`
- Commit SHA: `89ecd3e11cb93f9c22c29e2444585a4f3e6374c3`
- Study path: `studies/binary-matroidal-kst-k35/`
- Theorem count: 30 (`grep -c '^theorem' BinaryMatroidalKst.lean`)

## Lean 4.37.1 (pure `import Init`, 546 lines)
- Hygiene: zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`partial` in code (tokens appear only in the header comment).
- `#print axioms` on all 30 theorems: only standard `[propext, Classical.choice, Quot.sound]`; axiom-free: `b1_derivative_identity`, `b2_line_splitting`.
- Local: `lake build` RC=0; `leanchecker --fresh BinaryMatroidalKst` RC=0.
- Fresh-clone (pushed commit `89ecd3e1`): `lake build` from source RC=0 (42s); `#print axioms` RC=0; `leanchecker --fresh` RC=0 (within 300s timeout; no `decide` exceeded budget).
- Host guard obeyed throughout: `flock ~/.cache/aletheia-pools/lean.lock`, MemAvailable >= 12 GiB, GPU < 200 MiB; `leanchecker` never invoked with `--help`/`--version`.

## Python exact verifier (stdlib only)
- Hygiene: zero floats, zero bare `assert`s (self_audit: float_literals=0 bare_asserts=0).
- 3x R4 parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`): all RC=0, empty stderr, byte-identical stdout.
- SHA-256 (all three modes, local and fresh-clone): `256dbb263cc06c982b5102b9dc2e48fc33a000db8e7c7eb523674408b071cab8`.
- `supplementary_checks.py`: RC=0 (local and fresh-clone).

## SHA256SUMS
- 8 files listed; `sha256sum -c SHA256SUMS` all OK in both the staging clone and the fresh verify clone.

## apros gate (`verify_apros_gate.py --dupes --strict`)
- `README.md` (staged): 0 failures, 0 warnings.
- PR body (staged file): 0 failures, 0 warnings.
- PR body (live re-fetch via `gh pr view 495 --json body`): 0 failures, 0 warnings; identical to staged (only a trailing-newline diff from `--jq`).
- PR body ends with: `Posted via an automated research workflow on behalf of ahrazzle.`

## Scope honesty (Law 4)
- Kernel-proved in Lean: factorization `t^5+t^4+1=(t^2+t+1)(t^3+t+1)`, Frobenius obstruction for all `gcd(m,6)=1`, char-2 derivative + line-splitting identities, finite witnesses for m=2..5.
- Checked in Python: exhaustive m=2..7 and the Bezout step at m=5,7.
- Sharpness stated: `K_{3,4}` occurs at m=5,7 (t=4); m=4 fails (faithful `K_{3,9}`, t=9); m=3 distinct max 8 yet faithful max 4.

## Cleanup
- Deleted both staging dirs: `~/.cache/pr_stage/math0_binary_matroidal_kst` and `~/.cache/pr_stage/math0_binary_matroidal_kst_verify` (confirmed absent).

## Deviation note
- Staged `lean/` additionally includes `lake-manifest.json` and `Axioms.lean` beyond the brief's minimal list, because the README reproduce section runs `lake env lean Axioms.lean` and a fresh `lake build` needs the manifest.
