# ASTRA-11: HF + physics0 Ship Receipt

Date: 2026-12-30 (UTC). CPU-only, zero GPU, zero Lean builds.

## HF dataset (live, verified)

- URL: https://huggingface.co/datasets/ahrazzle/j1j2-heisenberg-2d-exact-cert
- HEAD commit (main): `4a94e3b05fca40b3a0087e1a63b5b8989c3a19ba`
- Remote files: 340/340 (0 missing, 0 hash mismatch vs local `SHA256SUMS`)
- apros gate on HF `README.md`: 0/0

## physics0 PR (live, verified)

- URL: https://github.com/Foundation-0/physics0/pull/35 (OPEN)
- Branch: `feat/j1j2-2d-heisenberg-exact-bounds`
- Commit: `187fc0e96a9bc09e3a6a3dff14ed3c0e45b2c544`
- Study: `studies/j1j2-heisenberg-2d-exact-bounds/`, 15 files, 364 KB, 0 `.bin` in git
- Fresh-clone: `sha256sum -c` 14/14 OK, `verify_handoff.py` PASS, git clean
- Code-scanning: `not-configured` (no duplicate `codeql.yml`)

## 3x R4 parity (verify_handoff.py)

`-I -B`, `-I -O -B`, `-I -B -W error`: all rc=0, empty stderr, byte-identical stdout
SHA-256 `638ffc272a309a1b9a0e2ae6ce2624c891447a91476b97db7ccd09bbfdafdfda`.

## apros gate (`--dupes --strict`): all 0/0

HF `README.md`; physics0 study `README.md`; staged PR body; live PR body (via `gh`);
`b3_cascade/FORENSIC_TIMELINE.md`; `b3_cascade/PALOMAR_ENTRY_DRAFT.md`;
`b3_cascade/ALPHAXIV_DRAFT_OUTLINE.md`; `b3_cascade/SELF_REFLECTION.md`.

## Cleanup

Both `$HOME/.cache/pr_stage/astra11_physics0*` directories deleted after fresh-clone
verification. No re-upload to HF performed.
