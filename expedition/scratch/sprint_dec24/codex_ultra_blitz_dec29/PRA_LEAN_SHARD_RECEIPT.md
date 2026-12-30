# PR-A Lean verification receipt · 2026-12-30

`nonabelian-2bga-css-192-12-14` passed on Lean 4.37.1. The two witness
proofs use 144 pairings per side and GF(2) linearity. The input masks are
unchanged. The independent matrix and weight-14 witness comparisons passed.

**Clean `lake build`** returned 0 in 15.46 s and reproduced the 13 checked
`.olean` files byte for byte. All rows below used separate `lake build <Mod>`
calls in dependency order from an empty cache, followed by
`lake env "$HOME/.local/bin/leanchecker" --fresh <Mod>`. Every command
returned 0 under `flock "$HOME/.cache/aletheia-pools/lean.lock"` with
`LEAN_NUM_THREADS=1`. Times include Lake startup and exclude lock wait.
Linux `getrusage(RUSAGE_CHILDREN).ru_maxrss` was measured per invocation.

| Module | Build (s) | Fresh (s) | Fresh peak RSS (KiB) | Fresh rc |
| --- | ---: | ---: | ---: | ---: |
| `LibPart` | 0.25 | 5.66 | 222,460 | 0 |
| `CssData` | 0.35 | 5.52 | 223,288 | 0 |
| `CssParity` | 0.15 | 5.58 | 222,584 | 0 |
| `CssOrthWeight` | 7.86 | 15.89 | 719,072 | 0 |
| `CssEchX` | 0.54 | 5.96 | 322,400 | 0 |
| `CssEchZ` | 0.54 | 5.99 | 301,076 | 0 |
| `CssBackX` | 0.45 | 5.69 | 301,248 | 0 |
| `CssBackZ` | 0.45 | 5.69 | 301,172 | 0 |
| `CssBiorthogonal` | 0.25 | 5.40 | 223,204 | 0 |
| `CssLogical` | 1.25 | 6.72 | 309,584 | 0 |
| `CssDistance` | 0.25 | 5.45 | 225,680 | 0 |
| `CssCerts` | 0.15 | 19.88 | 717,196 | 0 |
| `Main` | 0.15 | 19.24 | 717,164 | 0 |

**Maximum fresh RSS** was 719,072 KiB (702.2 MiB) for `CssOrthWeight`.

**API and axioms.** Lean accepted all 43 original certificate signatures.
`Main` printed the dependencies of all 50 public certificate theorems. A
scratch audit checked those plus the 21 unchanged `LibPart` theorems.
All 71 used subsets of `[propext, Classical.choice, Quot.sound]`.

**Python R4.** `verify_2bga_css_codes.py` returned 0 for `-I -B` (13.77 s),
`-I -O -B` (13.92 s) and `-I -B -W error` (13.32 s). Empty stderr and
identical stdout in all runs, with `ALL CHECKS PASSED` and `floats_used`
false. The stdout SHA-256 is
`bf2f8ee0cbb8506964dd59f001c600d9f5015116c2dcac9c1b0654b2f5273e9b`.

**Integrity.** `sha256sum -c SHA256SUMS` passed for 73/73 files.
The manifest excludes itself and `lean/.lake/`. No absolute home paths
remain. Local Lake metadata uses relative project paths, and a cached
build passed with unchanged object hashes. No push or PR.
