ALETHEIA-SCOPE: pure-lean

# Resume Pure-Mathematics Exact-Rational Higher-Distance & Qutrit Quantum Code Bounds

Continue directly from the existing workspace in the current directory (`./BRIEF_OPUS43_QEC_HIGHER_DISTANCE.md` and `./solver/`). Do NOT redo the initial web literature harvest from scratch; first inspect `./solver/` (`lpcore.py`, `paulis.py`, `terw.py`, `sdpcore.py`, `stab.py`, `gtilde.py`, `sdp2.py`, `sdp3.py`, `scan.py`, `scan1.log`) and diagnose why `scan1.log` gave `c* ~ -1e-8` (near zero) on `((7,3,3))_2`, `((9,13,3))_2`, `((11,7,4))_2`.

## Immediate Action Plan (Target <= 35 Minutes Wall Time)
1. **Diagnose & Fix `solver/sdp3.py` / `solver/lpcore.py` (First 5 Minutes):**
   - Check why `((7,3,3))_2` did not refute under `sdp3.py` (check normalization, Rains shadow inequalities, Terwilliger block signs, `A_0 = 1`, `B_0 = 1`, `K B_j - A_j >= 0`, MacWilliams duality, and whether `((7,3,3))_2` is already refuted by plain Shor-Laflamme + Rains shadow LP or requires full 3-point Terwilliger / Rains-Munne-et-al. non-Abelian blocks!).
   - Verify exact feasible positive controls (`((5,2,3))_2`, `((7,2,3))_2`, `((6,2,3))_2`? no `((6,1,3))_2`, `((8,8,3))_2`, `((9,12,3))_2` vs `((9,13,3))_2`, `((10,24,3))_2`, `((11,2,4))_2`, plus qutrit `q=3` controls `((4,3,2))_3`, `((5,9,2))_3`, `((5,3,3))_3` / `((4,1,3))_3` / `((7,27,3))_3` etc. — confirm EVERY positive control is feasible with exact rational enumerators!).
2. **Generate Exact-Rational Certificates (`certificates/*.json`):**
   - Produce a focused, rock-solid suite of **at least 12 to 18 exact-rational nonexistence / upper-bound certificates** (pure integer / `fractions.Fraction`, **ZERO floats** in verified certificates, **ZERO `assert`** statements in verifier/mutator) covering:
     - **Binary `d = 3` and `d = 4`** (`q = 2`): exact LP/shadow/Terwilliger SDP certificates — include classical controls (`((6,2,3))_2` or `((7,3,3))_2`, `((10,25,3))_2`, `((11,3,4))_2` / `((11,7,4))_2`, `((12,2,5))_2`, etc.) AND push for genuine sharp SDP-over-LP improvements (e.g., `((8,9,3))_2`, `((9,13,3))_2`, `((10,25,3))_2`, `((11,25,3))_2`, `((12,?,4))_2`, `((13,?,4))_2`, or any `d=3,4` entry where exact-rational Terwilliger SDP strictly beats Shor-Laflamme + Rains LP!).
     - **Qutrit (`q = 3`) `d = 2, 3, 4`**: exact-rational Shor-Laflamme + Rains shadow LP and Terwilliger SDP bounds for `((n,K,d))_3` (including `q=3, d=2` odd-length / non-integer-dimension bounds and `q=3, d=3` bounds like `((5,4,3))_3` / `((6,4,3))_3` / `((7,28,3))_3` / `((8,?,3))_3` / `((9,?,3))_3` / `((10,?,4))_3` — verify exact `q=3` Krawtchouk & Rains shadow identities rigorously!).
     - For EVERY certificate claimed strictly stronger than standard LP, attach an exact-rational LP feasible obstruction enumerator proving standard Shor-Laflamme + Rains LP CANNOT match the SDP bound!
3. **Strict Novelty Accounting (`N0` / `N1` / `N2`):**
   - Ground every bound against verbatim prior-art tables (`codetables.de`, Huber-Grassl, Rains, Munne-van den Berg-Vallentin arXiv:2408.10323v2, Yu-Chen-Oh).
   - Default to `N0` unless strictly verified against verbatim full text; tag `N1` for first exact-rational machine-checkable certificate of a known floating-point / analytical bound; tag `N2` ONLY if strictly improving the best published bound across all cited tables AND backed by a verified LP obstruction!
4. **Standalone Pure-Stdlib Verifier, Mutation Suite, `3x R4`, & Report:**
   - Write `verify_qec_higher_distance.py` (pure Python stdlib `int`/`Fraction`, zero external imports, zero floats, zero bare `assert`s, exact PSD rational $LDL^\top$ checking for every SDP block, exact Krawtchouk/MacWilliams/Rains/Terwilliger algebraic identities, exact positive-control checks).
   - Write `mutate_qec_higher_distance.py` (pure stdlib, zero bare `assert`s, `>= 100` distinct semantic/certificate mutations achieving `100%` kill rate, `0` survivors).
   - Run **3x R4 parity** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on BOTH scripts: exit `0`, `0` stderr, byte-identical stdout, sealed in `SHA256SUMS` (`sha256sum -c SHA256SUMS` OK).
   - Write the complete, brutally honest summary report to **`OPUS43_QEC_HIGHER_DISTANCE_REPORT.md`** (and `PRIOR_ART_QEC_HIGHER_DISTANCE.md`), strictly observing all requirements of `./BRIEF_OPUS43_QEC_HIGHER_DISTANCE.md`.
   - Keep `certificates/` compact (`< 4 MiB` total), remove temporary `*.npy` scratch blobs before sealing `SHA256SUMS` (or keep any positive control vectors as compact exact JSON/text).
