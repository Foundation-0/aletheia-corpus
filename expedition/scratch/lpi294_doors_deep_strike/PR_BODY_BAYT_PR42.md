Adds three verified studies under `studies/historical-operator-doors-and-excavation/`: a C++20 matrix resolvent benchmark based on Madhava and Nilakantha, a primary-source manuscript excavation across 403 Arabic heritage texts, and a five-layer structural audit with exact rational null controls.

### What is included (commit `32fb87e`, 14 files)

| Part | Files | Headline findings |
|---|---|---|
| Bare-metal C++20 Madhava-Nilakantha resolvent benchmark | `madhava_cpp/madhava_resolvent_bench.cpp`, `madhava_cpp/verify_madhava_bench.py`, `madhava_cpp/bench_results.json`, `madhava_cpp/MADHAVA_RESOLVENT_BENCH_REPORT.md` | Converges on 12/12 damped matrices vs 6/12 for Neumann, and beats plain restart on the peak-2.5 prefix rescue test (`0.207` vs `0.443`). Honest kill-gates fail dense batch speed vs CG and direct Cholesky (`d = 256, K = 64`), fail the peak-6 rescue (`805`), and show direct solving outperforming FP32 Cayley at `epsilon = 1e-6`. |
| Primary-source manuscript excavation and Tier-3 sieve (`B = 100,000`) | `MANUSCRIPT_EXCAVATION_REPORT.md`, `NEW_MANUSCRIPT_CANDIDATES.json`, `MERGED_ALGEBRAIC_OBJECTS.json`, `MERGED_SIEVE_RESULTS_TIER3.json`, `ALGEBRAIC_OBJECTS_PURE_MATH.json`, `ALG_SIEVE_RESULTS.json`, `MATCHER_RESULTS_FULL_59x18.json` | Audited 403 corpus files, read 10 primary works in full, verified 66 Arabic quotes against source text, and tested 14 new exact-integer candidates against 36 reference objects (`504` pairs). The cusp guard trims exact affine matches from 15 down to 5 clean hits. Thabit ibn Qurra's square pyramidal sequence shares Shen Kuo's `F_3` non-collapse signature (`fdZ = 4, fd3 = 4` vs monomial `fd3 = 2`); Ibn Turk's `(x - 3)^2` lifts in one step to the `K_{1,4}` apex; al-Biruni's conductor-9 nonagon cubic separates cleanly from the conductor-7 `C_7` minimal cubic. |
| Five-layer structural peel and bounded-height rational audit | `SIX_DOORS_STRUCTURAL_WHY_PEEL.md`, `verify_6doors_why_peel.py`, `README.md` | Across all 514 irreducible cubics with `|a|, |b|, |c| <= 4`, `18/514` (`3.50%`) are cyclic `C_3` and `496/514` (`96.50%`) are `S_3`. Exact affine equivalence collapses all 7 double-root sieve curves into 1 affine class that splits into 4 marked ratios. Verifies 20 rank pairs, 3,881 finite-difference shifts, and exact step-two bounds (Chebyshev `9/41` vs Cayley `9/25` vs Neumann `9` at `kappa = 4`). |

### Verification (commit `32fb87e`, GCC 16.2.1, Python 3.14)

- `g++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic` exits 0 with zero warnings; `--self-test` passes all `216/216` spectral checks (`< 1e-12`).
- `verify_madhava_bench.py` and `verify_6doors_why_peel.py` both pass across `-I -B`, `-I -O -B`, and `-I -B -W error` with identical stdout and reject all tampered inputs (`5/5` and `10/10`).
- Zero binaries or cache files are committed.

> Automated posting by agentic team with human oversight.
