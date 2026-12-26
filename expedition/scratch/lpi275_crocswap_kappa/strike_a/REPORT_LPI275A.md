# LPI-275A | Track A | Exact joint covers for #8141
Local assessment on 2026-12-21 is **N2 within the finite linear model, N0 for kappa**. No global priority claim.
For t=4 the minimum is 19 tests for p=3 and 8 for p=2. #8141 greedy uses 23 and 10, respectively.
Triple incidences per label per side save exactly 4/23. Oriented groups fall from 184 to 152.
For Walsh L=4, q=16, free incidences fall from 108 to 92 and free groups from 142848 to 140800.
These are counts under separate linear lists for each support. No runtime ratio, endpoint or full tape controller follows.
The 4096-record local table covers all 3375 eligible deltas, hence 13824000 ordered pairs.
The signed rational Walsh identity holds on 65536 difference classes. Dropping triple ownership breaks 11900 classes.
All 19 row deletions, a duplicate replacement, a hit-bit flip and a later valid owner were rejected.
Joint.lean proves coverage, separation, ownership and the scaled Walsh identity by kernel checking.
PROOF.md excludes 18 rows using eight-row rigidity and five-row completions, including repeated tests.
Two exact programs agree, one with 3850560 matchings and one with 1792 extension trials. Residual.lean checks arithmetic only.
The lower bound uses written reasoning plus finite computation. Full Lean formalization remains open.
## Inputs and decision
CrocSwap/integer-mult-bounds main 80ed882d2a2352529f5be06672459cedf856c1eb, depth one with sparse checkout after inspection. No writes to GitHub.
- #8102 a739963c682d47b07e949861da58d2a1bcdbc4c6 checks strict slack for 0.4999. Main.lean invokes imported procedures.
- #8137 7e674949300ca35e19685d7b329c2116f031dadf links external Lean with a growing penalty. Its source link and checkout pins differ.
- #8138 3f9a228403689b901babfc47e43ae054a3e22acd leaves 7/779 outside the 1464 splice. No rewrite or new invoice claimed.
- #8141 0b581c4f538423fbe2a9d59beb8d2a21f494905c supplies the exact finite target, Lemma 1 and page 6, credited to Jacob Sussman.
Each upstream checker matched its pinned JSON receipt in all three modes. The new list also passed upstream cuts and owner.
## Reproduction
```bash
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi275_crocswap_kappa/strike_a
ROOT=[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/crocswap_imb
export TMPDIR="$ROOT/temp" TMP="$ROOT/temp" TEMP="$ROOT/temp"
# Initial setup only, already completed in the local workspace
# git clone --depth 1 https://github.com/CrocSwap/integer-mult-bounds.git "$ROOT/repo"
# git -C "$ROOT/repo" fetch --depth 1 origin pull/8102/head:pr-8102 pull/8137/head:pr-8137 pull/8138/head:pr-8138 pull/8141/head:pr-8141
sha256sum -c SHA256SUMS
bash replay.sh
g++ -O3 -std=c++20 -march=native -Wall -Wextra -Werror search.cpp -o "$TMPDIR/discover" && "$TMPDIR/discover"
```
The final command optionally rediscovers the witness. GCC 16.2.1 reproduced it. Floating point affects discovery only.
replay.sh runs CPython 3.14.8 here with `-I -B`, `-I -O -B`, `-I -B -W error` and compares outputs.
It runs `lean +leanprover/lean4:v4.34.1 -DwarningAsError=true` on each Lean file. Only standard axioms appear.
Regenerate the local table with `python3 -I -B verify.py "$ROOT/repo" --emit`. REPLAY.log records the passing run.
## SHA-256
```
0ebec5cab5be4e9e62d26f8496892f8a381a5bafe83dc31d31150a50104f3bad  Joint.lean
2fe38edce9f5c5b214514a13930948fd9ec9c6f45631ef5324f9773b74b6175b  Residual.lean
f2d3ff3aa175a6da4125c9f0835f07de0ce189211f5878ee7db6f935ccbfa842  verify.py
3a65b4762ebe7b6f1b1d616481d30b5153c8f5e8d3e29eeb0f8664bc60f69500  obstruction.py
d2fc071cea0cf77472e62532e01deba3dc739cd01790ef1ebb58be701fe73534  dual.py
733fb60d13d9910e1d0476af16d02c5a079f902d2ee0fe1bb993d89bba625110  transitions.bin
1dbad6b67d8ce149f03ad806de3d7c927bb79338cb4e7dcf31a83772ff220c23  PROOF.md
a980d408ae1e45fc679e30deb39d8ac2e4c1f7fb12cb9693247a897db212c834  replay.sh
2cf71f5f7c7df31c963cbdc8d9bafa0f48275c0236b2fdfb3e04cb04b291748b  REPLAY.log
97f787fc67b439bdff43194c396003e36cf3f6434576146e4acbe6af54d04557  search.cpp
```
