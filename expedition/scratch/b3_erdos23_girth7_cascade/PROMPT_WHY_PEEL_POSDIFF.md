# SOP-27 Retrodictive Future-Back Inversion & Recursive "Why?" Peel: Bare-Lattice `posdiff` (Combo 3)

You are performing a rigorous **`SOP-27` Retrodictive Future-Back Inversion & Recursive "Why?" Peel** (with mandatory **T1-T4 False-Bedrock Sieve**) on our Combo 3 breakthrough (`Foundation-0/math0#307`, `studies/posdiff-small-n-and-lean/`).

**Primary files to read first:**
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/pp_combo3_posdiff/REPORT_POSDIFF.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/pp_combo3_posdiff/verify_posdiff.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/pp_combo3_posdiff/PosDiffBounds.lean`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/pp_combo3_posdiff/SOP27_WHY_PEEL_POSDIFF.md` (existing Round-1 4.6 KB stub; build a deeper Round-2 treatise that incorporates the post-hoc Law-4 prior-art audit!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/PRIOR_ART_POSDIFF_SUMMARY.md`

**Hard rules:**
- **Time budget discipline:** Keep every Python search/enumeration strictly `<= 25 seconds` wall time (do NOT launch multi-minute brute-force `h(8)` searches — if `h(8)` exact search exceeds 20s, prove sharp exact bounds `lb <= h(8) <= ub` via exact witness + tree depth and write ALL 3 deliverable files cleanly with >= 60s to spare!).
- **ZERO em dashes (`U+2014`) and ZERO en dashes (`U+2013`)** anywhere in the output.
- **Exact arithmetic ONLY** for any new small-`n` / structural check (zero floats, zero bare `assert`s).
- **Honest Law 4:** Preserve exact novelty tags (`N2` candidate for Result 6: exact all-dimension values `h(n) = n` for `n <= 6` and `h(7) = 6` via extreme-vector decision trees + zero-import Lean 4; `N1` independent blind rediscovery crediting ProofCouncil `arXiv:2607.09474` and Sarfraz-Ahmed `Zenodo 23481037` for exponent `1/2`, `h_2 = Theta(n^{2/3})`, and `e_d`).

## Mandatory `SOP-27` Structure

1. **Stage A -> B Bare-Operator Extraction:**
   - Strip all number-theoretic (`gcd`, prime exponents, `Erdos #539`) vocabulary to the pure lattice-order operator: for `A subset Z_{>= 0}^d`, `|A| = n`, the positive-part difference map `u |-> max(u - v, 0)` (equivalently `L_1`/coordinatewise positive excess `posdiff(A) = { (a - b)_+ : a, b in A }`).
   - Identify the exact invariant group (`S_d` coordinate permutations + coordinatewise monotone order automorphisms on finite supports + direct-sum product submultiplicativity `h(m n) <= h(m) h(n)` via coordinate lifting, vs the Twisted Doubling coupling across dimensions!).

2. **Future-Back Inversion (Stand in the Solved Future):**
   - Suppose we ALREADY knew the exact asymptotic order of `h(n)` (including the subpolynomial factor `exp(c sqrt(log n))` vs `polylog(n)` vs constant!) AND the exact all-dimension sequence `h(n)` for `n <= 20`.
   - Looking backward from that solved future, what hidden defaults in classical 1D/2D sumset thinking (`h_1(n) = n`, `h_2(n) = Theta(n^{2/3})`) blinded intuition to the sharp jump at `n = 7` (`h(6) = 6 -> h(7) = 6`) and the dimension-explosion collapse to `sqrt(n) exp(O(sqrt(log n)))`?

3. **Recursive "Why?" Peeling to Certified Bedrock (Mandatory T1-T4 False-Bedrock Sieve):**
   Peel AT LEAST 5 recursive "Why?" layers on BOTH core surprises, testing every candidate stopping point against the **T1-T4 False-Bedrock Sieve**:
   - **T1 (Vocabulary Relabeling):** Is the explanation merely renaming the theorem?
   - **T2 (Dimension/Parameter Mirage):** Does the mechanism break when `d` grows or when `n` crosses `7, 8, ...`?
   - **T3 (Unverified Extremality):** Did we assume the winning extremal configuration (`n = 7` giving `6` positive differences) is unique without checking?
   - **T4 (Premature Stop Before Exact Invariant):** Is there a deeper combinatorial/polyhedral/poset obstruction underneath (e.g., Helly/Dilworth/Sperner/order-dimension/incidence-graph rank of the comparability relation `a <= b` vs strict positive differences)?
   Specifically peel:
   - **Core Surprise 1 (The Sharp `n = 6 -> 7` All-Dimension Phase Transition):** WHY does `h(n) = n` hold for ALL `d >= 1` up to `n = 6`, and WHY does `n = 7` suddenly collapse to `h(7) = 6` (and in what exact minimum dimension `d_min(7)` does `h(7) = 6` first appear)? Peel the exact extreme-vector decision tree (`certs/tree6.txt`): what poset / hypergraph / coordinate-dominance identity forces `|posdiff(A)| >= |A|` for `n <= 6` and first breaks at `n = 7`? Can we extend the exact extreme-vector tree or certify `h(8)` and `h(9)` across all `d >= 1` (or prove exact upper/lower bounds for `n = 8, 9, 10, 11, 12`)?
   - **Core Surprise 2 (The `1/2` Exponent & Subpolynomial `exp(O(sqrt(log n)))` Barrier):** WHY does Twisted Doubling hit exponent `1/2` (matching ProofCouncil `arXiv:2607.09474`) while stalling at a `sqrt(log n)` subpolynomial factor? What exact information-theoretic / entropy / incidence-matrix bedrock (`|A| <= |posdiff(A)|^2` vs `|A| <= sum_x ...`) separates `sqrt(n)` from `sqrt(n) exp(c sqrt(log n))`?
   - **STOP at proven mathematical bedrock** (explicitly declare what is proved bedrock vs open — zero metaphysics!).

4. **Cross-Pillar Transfer & Falsifiable Open Questions (`>= 4`):**
   - Run strict Law-5 classification (`EXACT_ISOMORPHISM`, `STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION`, or `REJECTED_VOCAB_SMUGGLING`) against:
     1. Tropical/min-plus matrix rank & tropical convexity (`(a - b)_+` as tropical quotient!),
     2. Quantization / sparse residual codebook compression (can `n` vectors in `Z_{>=0}^d` be represented with `O(sqrt(n) exp(O(sqrt(log n))))` positive residual deltas? What breaks if negative deltas or non-monotone rounding are present?),
     3. Brouwer `k = 3` / Erdos odd-girth `>= 7` extremal lifts.
   - Surface `>= 4` concrete falsifiable open questions (each with a specific finite small-scale falsifier, starting with `h(8)` and `h(9)` across all `d >= 1`, minimum dimension `d_min(n)` for `h(n) < n`, and whether `h(n) = o(sqrt(n) exp(eps sqrt(log n)))`).

## Deliverables
1. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/pp_combo3_posdiff/SOP27_WHY_PEEL_POSDIFF_R2.md` (complete deep Round-2 treatise incorporating the post-audit Law-4 separation, 5+ recursive layers, mandatory T1-T4 sieve, Future-Back Inversion, Law-5 classification, and `>= 4` falsifiable open questions; zero em/en dashes).
2. Save an exact R4 verifier (`0` floats, `0` bare `assert`s, verified `3x -I` bit-identical across `-I -B`, `-I -O -B`, `-I -B -W error`) at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/pp_combo3_posdiff/verify_posdiff_why_peel.py` certifying `d_min(7)`, the exact structural anatomy of the `n = 6 -> 7` transition (`certs/tree2.txt..tree6.txt`), and exact bounds (or exact value!) for `h(8)` and `h(9)`.
3. Write a `<= 22`-line summary at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/pp_combo3_posdiff/WHY_PEEL_POSDIFF_R2_SUMMARY.md`.
