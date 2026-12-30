# Forensic Timeline: Square-Lattice J1-J2 Heisenberg Exact Lower Bounds

Internal audit trail. Every fact below is copied from the primary artifacts on disk in
the parent directory and the staged release. Nothing is reconstructed from memory.
CPU-only throughout, zero GPU, zero Lean builds.

## 1. Starting point and prior bounds

- Prior exact reflection-cone certificate (physics0 PR #30): `-4307/6250 = -0.68912` at
  g = 0 and `-10451/20000 = -0.52255` at g = 1/2.

- December 2026 preprint by R. Patel, Theorem 1.1: `-0.678874405` at g = 0 (exact claim,
  not replayed here).

- Wang et al. (arXiv:2604.01555), Table 12: numerical 10x10 SDP values `-0.534018` at
  g = 2/5, `-0.510813` at g = 1/2, `-0.505984` at g = 3/5.

## 2. Certified results (source session, 2026-12-29)

Four exact rational lower bounds on the ground-state energy per site, valid for every
periodic L x L torus with L >= 6 (including odd L) and the infinite lattice:

| g | bound | decimal |
| --- | ---: | ---: |
| 0 | -678873/1000000 | -0.678873 |
| 2/5 | -2119/4000 | -0.529750 |
| 1/2 | -100763/200000 | -0.503815 |
| 3/5 | -264036586999/500000000000 | -0.528073173998 |

A continuous concavity chord envelope covers [0, 3/5] from three exact chords. An exact
6x6 transfer obstruction confirms the auxiliary comparison cannot reach -0.503 at g = 1/2
or -0.678 at g = 0; the verifier computes this ceiling directly.

Gains over prior exact bounds: +0.010247 at g = 0, +0.018735 at g = 1/2 (both over the
reflection-cone certificate), and +0.000001405 over the Patel preprint at g = 0.

## 3. Certificate structure

- 325 binary factor files (315 for three reflection-positive points, 10 for a translated
  16-site open cluster), 281,025,984 bytes total, about 269 MB.

- 106,930 strictly positive integer Cholesky roots across all blocks.

- Witness form W = 2^-68 U U^t, an integer Cholesky factorisation read in reverse
  coordinate order. Every diagonal root strictly positive.

- Exact integer Gram product reconstructed and matched to a SHA-256 commitment per lower
  triangle.

- All spin-algebra rounding enclosed by exact integer bounds with a rational error
  allowance spent explicitly.

## 4. Independent verification

Three interpreter modes (`-I -B`, `-I -O -B`, `-I -B -W error`) all exit 0 with empty
stderr and byte-identical stdout. Main verifier stdout SHA-256
`9dc8133d5cce9b60319f3daf629f86de63151ab06d522371d6b3222bbf6ba1bb` (source run); shipped-copy
confirmation run SHA-256 `8ff552974cecd38103b8e375ec101f3efeaf23da65575b4eaeaf40f86db136dc`.

Compact handoff (`verify_handoff.py` + `lean_handoff.json`): 8 spins, 34 blocks, 256
positive integer pivots, proving e0 >= -63/100 per site for L >= 4 at g = 1/2. Three-mode
replay byte-identical, stdout SHA-256
`638ffc272a309a1b9a0e2ae6ce2624c891447a91476b97db7ccd09bbfdafdfda`.

Mutation suite: 51 of 51 deliberately corrupted certificates rejected, each with a named
reason recorded in `MUTATIONS.txt`.

## 5. Ship to HF dataset and physics0 PR #35 (2026-12-30 UTC)

- HF dataset: `https://huggingface.co/datasets/ahrazzle/j1j2-heisenberg-2d-exact-cert`,
  HEAD commit `4a94e3b05fca40b3a0087e1a63b5b8989c3a19ba`, 340 files verified live
  (0 missing, 0 hash mismatch against local `SHA256SUMS`).

- physics0 PR: `https://github.com/Foundation-0/physics0/pull/35` (OPEN), branch
  `feat/j1j2-2d-heisenberg-exact-bounds`, commit
  `187fc0e96a9bc09e3a6a3dff14ed3c0e45b2c544`. 15 tracked files, 364 KB total, 0 `.bin`
  files in git.

- Fresh-clone verification: `sha256sum -c SHA256SUMS` 14/14 OK, `verify_handoff.py` PASS,
  `git status` clean.

- apros gate (`verify_apros_gate.py --dupes --strict`): HF README 0/0, physics0 study
  README 0/0, staged PR body 0/0, live PR body 0/0.

- Staging caches under the pr_stage directory deleted after verification.

## 6. Scope limits carried into every external claim

1. These are lower bounds on the ground-state energy per site. They do not determine the
   ground-state energy or select between gapless and gapped phases.

2. They do not establish or exclude a spin liquid.

3. The proof is exact rational arithmetic plus a written transfer and representation
   argument. No proof-assistant verification of the main bounds is claimed.

4. The g = 3/5 endpoint is weaker than the numerical SDP value at that point; this is
   stated openly in every external document.

5. No unconditional worldwide priority claim is made; comparisons are against the listed
   baselines only.
