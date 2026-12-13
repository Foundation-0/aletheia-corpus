# H(3,4) 21-Block Equitable Partition Impossibility (`Foundation-0/math0#103`)

- **Verdict:** **IMPOSSIBLE (`UNSAT`)** — $H(3,4) = K_4 \square K_4 \square K_4$ admits **no** equitable partition with block-size multiset $(6^3, 4^5, 3^2, 2^9, 1^2)$ (21 blocks, 64 vertices).
- **PR & Commit:** `https://github.com/Foundation-0/math0/pull/103` | branch `feat/h34-equitable-partition-21` | SHA `2a273d5d25a1c200a0fc60b6581a94dd9ae08e2f` | `studies/hamming-h34-equitable-partition/` + `.github/workflows/hamming-h34-equitable-ci.yml`.
- **Universal Two-Singleton 3-Divisibility Theorem (Bare Form):** Every equitable partition $\pi$ of $H(3,4)$ with exactly two singletons $\{u\}, \{v\}$ satisfies $S_{\equiv 0 \pmod 3}(\pi) := \sum_{3 \mid |C|} |C| \ge 48$, sharply across the three $\operatorname{Aut}(H(3,4)) \cong S_4 \wr S_3$ pair orbits:
  - $d_H(u,v) = 1$: $S_{\equiv 0 \pmod 3}(\pi) = 60$ exact (witness `[18,12,9,9,6,6,2,1,1]`, 9 blocks; `45` canonical partitions, all `60`).
  - $d_H(u,v) = 2$: $S_{\equiv 0 \pmod 3}(\pi) \ge 48$ sharp (witness `[12,12,12,6,4,4,4,3,3,2,1,1]`, 12 blocks; `2` canonical partitions).
  - $d_H(u,v) = 3$: $S_{\equiv 0 \pmod 3}(\pi) \ge 54$ sharp (witness `[12,12,12,8,6,6,3,3,1,1]`, 10 blocks; `16` canonical partitions).
- **Target Obstruction & Mechanism:** $(6^3, 4^5, 3^2, 2^9, 1^2)$ has `2` singletons and $S_{\equiv 0 \pmod 3} = 3\cdot 6 + 2\cdot 3 = 24 < 48$ (deficit $\ge 24$). Double-counting $|C|b_{C,s} = b_{s,C}$ + joint distance bi-shell invariance $S_{i,j}(u,v)$ + $\gcd(3,1)=\gcd(3,2)=1$ 3-divisibility transfer cascades across all three orbits.
- **Singleton Phase Diagram ($k$ singletons in $H(3,4)$):**
  - $k = 1$: $S_{\equiv 0 \pmod 3}(\pi) \ge 36$ (`N_1(u) ∪ N_2(u)` forced 3-divisible via monochromatic axis triangles).
  - $k = 2$: $S_{\equiv 0 \pmod 3}(\pi) \ge 48$ sharp (`45 + 2 + 16 = 63` canonical equitable partitions).
  - $k = 3$: **IMPOSSIBLE** (`186/186` canonical triples force a 4th unique tri-distance singleton).
  - $k = 4$: **POSSIBLE** with $S_{\equiv 0 \pmod 3} = 0$ — explicit 21-block control $(8^2, 4^7, 2^8, 1^4)$ (`witness21Blocks`).
- **Standard Genetic Code Defects (`U=0, C=1, A=2, G=3`):** $d_H(\mathrm{AUG}, \mathrm{UGG}) = 2$, `11/21` non-equitable blocks, `77/441` non-constant ordered pairs, `89` total $L^1$ degree spread, `48`-block coarsest equitable refinement $(2^{16}, 1^{32})$.
- **Pure-`Init` Lean `4.36.0`:** `188/188` zero-axiom theorems (`AXIOMS=[]`, zero `propext`/`Classical.choice`/`Quot.sound`/`sorry`/`native_decide`/Mathlib, `-DwarningAsError=true`), `leanchecker --fresh RC=0`, verbatim isolated-tmpdir CI replay byte-matching `axiom_audit.log`.
- **C11 Oracle (`src/hamming_h34_cert.c`):** `-std=c11 -Wall -Wextra -Werror -pedantic -O3` + ASan/UBSan PASS (`0` errors); targeted 3-orbit refuter (`d1=57, d2=28, d3=44` nodes); `--bench`: `30,660` fast bundles/s (`5000` in `163.08 ms`), `41` full 3-orbit refutes/s (`50` in `1206.89 ms`).
- **Python Oracle (`hamming_h34_equitable_verify.py`, `test_hamming_h34_equitable.py`):** stdlib `int` only (`0` floats, `0` bare `assert`s), `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical, `11/11` tests PASS, `50/50` single-site mutants killed (`100%`).
- **Audits & CI Snapshot:** `aletheia audit-check --lean-audit --safety-scan` PASS (`0` findings on study dir + workflow); local leak sweep PASS (`13` files); `gh pr checks 103` snapshot: `0` failing / `0` cancelled (`hamming-h34-equitable-ci.yml` run `49120088675` queued).
- **Key Artifact SHA-256s:** `HammingH34Equitable.lean` `a89fc97c4679de381cfc5a2c2768caa3a5a1ce37ee0009ca20925acd6d290947` | `src/hamming_h34_cert.c` `f1941a7bcea5b1405d4053914c389a7a1d7d0357e777d6c101ffb425853c9142` | `certificate.json` `d6cc7329d4220d4da487a6da11793c0337bc137d61123a0f984de7d408abf2fe`.
