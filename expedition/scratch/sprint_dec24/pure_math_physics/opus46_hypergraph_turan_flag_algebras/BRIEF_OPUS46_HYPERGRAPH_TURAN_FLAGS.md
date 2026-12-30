ALETHEIA-SCOPE: pure-lean

# Frontier Pure-Mathematics Strike: Exact-Rational 3-Uniform Hypergraph Turán Densities & $K_4$ Ramsey Multiplicity Flag Algebras

## Mission
Establish a rigorous, **100% exact-rational (`int` / `fractions.Fraction`), zero-float, zero-external-dep machine-verified Flag Algebra certificate suite** for **3-uniform hypergraph Turán densities** and **graph Ramsey multiplicity / induced density bounds**, extending our verified tournament Flag Algebra suite (`Foundation-0/math0#507`) into classical extremal hypergraph and graph combinatorics!

## Target Portfolio (Aim for 10 to 16 Exact-Rational Flag Algebra Certificates)
Build exact-rational Razborov Flag Algebra SDP certificates ($H$-free 3-graphs or 2-edge-colored complete graphs, exact type/flag multiplication tables constructed purely combinatorially from scratch, exact rational $LDL^\top$ PSD Gram blocks `Q_tau >= 0` + exact rational slack inequalities!):

1. **Mandatory Classical Controls (`N0` — Exact Sharp / Known Benchmarks):**
   - **Mantel / Turán $K_3$ & $K_4$ graph controls** ($n=4, 5$ exact rational Flag Algebra certificates proving $\pi(K_3) \le 1/2$ and $\pi(K_4) \le 2/3$, plus Goodman's exact Ramsey multiplicity $m(K_3) \ge 1/4$!).
   - **3-Uniform Hypergraph Controls (`N0`):**
     - **Fano plane $F_7$** ($\pi(F_7) = 3/4$, Keevash–Sudakov / De Caen–Füredi — exact-rational Flag Algebra proof if feasible at $n \le 7$, or **exact $F_5 = \{123, 124, 345\}$ generalized triangle** $\pi(F_5) = 2/9$ [Bollobás 1974 / Frankl–Füredi 1983] — exact-rational Flag Algebra certificate at $n = 5$ or $n = 6$!).
     - **3-uniform loose triangle / tight 5-cycle $C_5^{(3)}$** ($\pi(C_5^{(3)}) = 2\sqrt{3} - 3 \approx 0.4641016$ [Mubayi–Rödl / Razborov 2010 / Balogh–Clemen–Lidický] — exact-rational upper bound via $n=5$ or $n=6$ Flag Algebras!).
     - **3-uniform $K_4^{(3)-}$** (3 edges on 4 vertices, famous open problem: Erdős–Sós conjecture $\pi(K_4^{(3)-}) = 2/7 \approx 0.285714$, Baber–Talbot `0.286889`, Falgas-Ravry–Vaughan `0.286889`, Razborov `0.2871`, Glebov–Král'–Volec — push exact-rational $n=5$, $n=6$, and symmetry-reduced $n=7$ Flag Algebras!).
     - **3-uniform $K_4^{(3)}$** (Turán's famous 1941 $5/9$ conjecture! Chung–Lu `0.5936`, Razborov `0.561666` at $n=6$ / `0.5615` at $n=7$ — generate exact-rational $n=5$ and $n=6$ machine-checkable certificates AND check exact gap to Razborov 2010!).

2. **High-Value Frontier Targets (Push for `N1` Exact-Rational Certifications & Candidate `N2_provisional` Improvements):**
   - **3-Uniform Hypergraph Turán Densities & Jump / Induced Densities (`n = 5, 6, 7`):**
     - **$K_4^{(3)-}$** (exact-rational $n=6$, and symmetry-reduced $n=7$ if computationally feasible in `< 15 min` CPU RAM `< 4 GiB`!),
     - **$K_4^{(3)}$** (exact-rational $n=6$ Flag Algebra upper bound — first exact-rational zero-float standalone proof if Razborov's 2010 certificate was floating-point!),
     - **$C_5^{(3)-}$** (tight 5-cycle minus one edge, $\pi = 1/4$, exact sharp!),
     - **Induced 3-graph densities / Inducibility** ($K_4^{(3)-}$-inducibility, $F_5$-inducibility, $P_3^{(3)}$ / 4-vertex 2-edge 3-graph inducibility `ind(H)` — many published bounds are floating-point Flag Algebras or open for exact-rational certification!),
     - **Codegree Turán density $\pi_2$ or Link-graph / Generalized Turán density** $\mathrm{ex}(n, H_1, H_2)$ (e.g., maximizing $K_4^{(3)-}$ copies in $K_4^{(3)}$-free 3-graphs, or maximizing $K_3$ in $K_4$-free / $C_5$-free graphs, or maximizing $C_5$ in $K_3$-free graphs — Hatami–Hladký–Král'–Norine–Razborov / Grzesik $C_5$-in-$K_3$-free $= 1/5^5 \cdot 5! = 24/625$!).
   - **2-Colored Graph Ramsey Multiplicity & Sidorenko / Thomason Bounds:**
     - **$K_4$ Ramsey Multiplicity** ($c(K_4) \le 1/33$ Thomason 1989; best lower bounds via Flag Algebras: Sperfeld 2011 `0.0296`, Cummings et al. / Parczyk–Pokutta–Spiegel–Szabó 2022–2024 `0.02976+` — compute exact-rational $n=6$ and symmetry-reduced $n=7$ Flag Algebra lower bounds!).
     - **Monochromatic $K_4$ vs $K_3$ / $K_4^-$ / $C_5$ asymmetric Ramsey multiplicities** (exact-rational Flag Algebra lower bounds!).

## Mandatory Method & Verification Discipline
1. **Strict Prior-Art Calibration (`N0` / `N1` / `N2_provisional` — Law 4):**
   - Check published exact and floating-point Flag Algebra bounds verbatim from primary sources (Razborov 2007/2010, Baber–Talbot 2011/2012, Falgas-Ravry–Vaughan 2012/2013, Grzesik 2012, Hatami et al. 2013, Parczyk–Pokutta–Spiegel–Szabó 2022/2024, Lidický–Pfender, Balogh–Clemen–Lidický, Pikhurko).
   - Record every benchmark bound, year, paper, and arithmetic type (exact rational vs floating-point SDP) in `PRIOR_ART_HYPERGRAPH_FLAGS.md`.
   - Tag novelty conservatively:
     - `N0`: known exact rational or analytical bound already proven exactly (Mantel, Turán, Goodman, $F_5=2/9$, $C_5^{(3)-}=1/4$, $C_5$-in-$K_3$-free $= 24/625$, etc.).
     - `N1`: first standalone pure-stdlib exact-rational machine-checkable certificate matching/confirming a published floating-point Flag Algebra bound (e.g. exact-rational $n=6$ $K_4^{(3)}$, $K_4^{(3)-}$, or $c(K_4)$ matching published float bounds within tight exact rational certification!).
     - `N2_provisional`: ONLY if strictly improving the best published bound across all checked primary sources (backed by exact rational certificate AND explicit feasible construction upper/lower bound sandwich proving zero contradiction!).
2. **Exact-Rational Zero-Float Certificates (`certificates/*.json`):**
   - Every certificate MUST be verifiable from **first principles** without trusting any precomputed flag multiplication table!
   - Specifically, the pure-stdlib verifier MUST enumerate non-isomorphic unlabeled models ($H$-free 3-graphs or 2-colored graphs on $n$ vertices) and typed flags directly from canonical labeling, recompute the exact rational flag-product densities $p(\sigma; F_1, F_2; G)$ from scratch in `int`/`Fraction`, verify EVERY Gram matrix $Q_\tau \succeq 0$ via **exact rational $LDL^\top$** (all pivots $\ge 0$, zero floats!), verify every linear combination / slack $\ge 0$, and verify the exact global bound $B$!
   - **Mandatory Construction Sandwich:** For EVERY bound in the portfolio, verify an explicit finite combinatorial construction (e.g. Turán / blow-up / iterated blow-up / Paley / cyclic / Erdős–Sós construction) giving the opposite bound so that `lower <= exact_value <= upper` with ZERO sign errors or over-claiming!
3. **Standalone Pure-Stdlib Verifier, Mutation Suite, & `3x R4` Parity:**
   - Write `verify_hypergraph_flags.py` (pure Python stdlib `int`/`Fraction`, ZERO external imports, ZERO floats, ZERO bare `assert`s, strict JSON duplicate-key & canonical-rational checking).
   - Write `mutate_hypergraph_flags.py` (pure Python stdlib, ZERO bare `assert`s, `>= 120` distinct semantic/Gram-indefinite/flag-table/bound/schema mutations achieving **100% kill rate, `0` survivors**).
   - Run **3x R4 parity** (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on BOTH scripts: exit `0`, `0` stderr, byte-identical JSON output across all 3 runs, sealed in `R4.json` and `SHA256SUMS` (`sha256sum -c SHA256SUMS` OK).
4. **Compute & Payload Hygiene:**
   - **Pure CPU ONLY** (`CUDA_VISIBLE_DEVICES=""`), modest RAM (`< 4 GiB`), keep solving fast (`scipy`/`cvxpy`/`scs`/`clarabel` inside `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` ONLY for searching/rounding Gram matrices, then verify strictly via system `python3 -I -B`!).
   - Keep `certificates/` compact (`< 4 MiB` total!) and remove any temporary `.npy`/`.npz` scratch files before sealing `SHA256SUMS`.
   - Write the complete, brutally honest summary report to **`OPUS46_HYPERGRAPH_TURAN_FLAGS_REPORT.md`**.
