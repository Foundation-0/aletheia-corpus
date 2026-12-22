You are running a deep mathematical recursive "Why?" peel and live computational/theoretical push on **Cluster 2: Rank-3 Spectral Turán × Verge Copositivity**, covering Pilot #2 (`466042/696303 > 2/3` weighted $K_4$-free witness) and Portfolio Bridge #4 (wiring `Foundation-0/verge`'s Rayleigh/orbit-quotient search onto exact rational copositivity $(1-1/\omega)K - A \circ K^+$).

### Strict Scope
Stay strictly inside your working directory (`./` and `./inputs/`). Do NOT browse outside it.
Files available in `./inputs/`:
- `OPUS56_HIGH_EV_ROADMAP.md`
- `p5_vector_ms.py`, `p5b_vector_ms.c`, `p5c_elw.c`, `v5_exact_witness.py`
- `meta_search.py`, `meta_firewall.py` (from `Foundation-0/verge`)

### Part A: Recursive "Why?" Peeling with Four-Test False-Bedrock Sieve
Apply layer-by-layer recursive "Why?" peeling (testing every claimed barrier against **T1** prototype/bug/capacity split, **T2** basis/metric/representation swap, **T3** dual/quotient/inversion flip, and **T4** explicit true-bedrock certificate) to BOTH:
1. **Pilot #2 (Weighted Rank-3 Spectral Turán Breaks $2/3$, Unweighted Does Not):**
   - **Why** does the rank-2 weighted Bollobás–Nikiforov inequality $\lambda_1^2 + \lambda_2^2 \le (1 - 1/\omega)\|A\|_F^2$ hold for ALL nonnegative symmetric matrices while rank-3 breaks at $n=11$ for $\omega=3$ (`466042/696303 > 2/3`)? Strip to the exact cone geometry: what geometric property of 2D unit vectors on $S^1$ (e.g. angular ordering / circular arc / rank-2 PSD cone) holds in $\mathbb{R}^2$ and fails in $\mathbb{R}^3$ (`S^2`)?
   - **Why** did edge weights $A_{ij} = \langle x_i, x_j \rangle_+$ break $2/3$ while vertex weights (unweighted blow-ups $A_{ij} = w_i w_j \mathbf{1}_{i \sim j}$) stayed at $2/3$ in the pilot? Is there a clean algebraic / Cauchy–Schwarz / Motzkin–Straus obstruction separating edge-weighted from vertex-weighted matrices, OR does a larger/structured unweighted $K_4$-free graph break $2/3$ too?!
2. **Bridge #4 (`Foundation-0/verge` Exact Copositivity Engine):**
   - Express the rank-$\ell$ spectral Turán inequality for fixed rational directions $\hat x_i \in \mathbb{Q}^\ell$ as exact copositivity of $M(\hat x, G) = (1 - \frac{1}{\omega})K - A \circ K^+$ where $K_{ij} = \langle \hat x_i, \hat x_j \rangle^2$ and $K^+_{ij} = \langle \hat x_i, \hat x_j \rangle_+^2$.
   - Peel why Rayleigh cuts + orbit quotients apply natively to $M(\hat x, G)$ (especially when $M$ is NOT PSD, only copositive on $\mathbb{R}_{\ge 0}^n$!) and where a naive PSD/spectral relaxation misses genuine copositive witnesses!

### Part B: Live Push (Minimize, Generalize, Exhaust Unweighted, Wire Verge, Formalize Lean 4!)
Do NOT stop at prose — execute four concrete live pushes (budget ~8 minutes total):
1. **Push 2A (Minimal Order $n_{\min}$ & Generalization to $\omega \ge 4$):**
   - Search exhaustively (or near-exhaustively in C) over $K_4$-free graphs on $n = 5, 6, 7, 8, 9, 10$ vertices to find the **exact minimal vertex count $n_{\min}$** where weighted rank-3 breaks $2/3$ (and sharpen the rational ratio beyond `466042/696303`!).
   - Test **rank $\ell = \omega = 4$** ($K_5$-free vs $3/4$) and general $\ell = \omega$: does an explicit structural family (e.g. a geometric/spherical cap or Cayley/Ramsey construction) refute the weighted ELW conjecture for **ALL $\omega \ge 3$**?!
2. **Push 2B (Unweighted / Blow-up Exhaustive Kill Gate on $K_4$-Free Graphs):**
   - Run an exhaustive vertex-weighted (blow-up) test over maximal $K_4$-free graphs on $n \le 9$ vertices (plus structured $n = 10..16$ families like generalized Turán, circulants, Schläfli/Clebsch/Chvátal/Mycielski/$K_4$-free Ramsey graphs!) at $\ell = \omega = 3$.
   - If ANY vertex-weighted graph exceeds $2/3$: clear denominators to construct an **exact unweighted $K_4$-free counterexample to the Elphick–Linz–Wocjan conjecture**!!
   - If NONE exceeds $2/3$: isolate the exact structural mechanism (T4) keeping vertex-weighted $\le 2/3$ even when edge-weighted breaks $2/3$!
3. **Push 2C (Bridge #4 Live Verge Adapter Benchmark):**
   - Build a clean exact-rational Bridge #4 script `./bridge4_verge_copositivity.py` importing/using the exact search & firewall primitives from `./inputs/meta_search.py` and `./inputs/meta_firewall.py` on $M(\hat x, G) = (1-1/\omega)K - A \circ K^+$.
   - Reproduce a strict violation (`> 2/3`) through exact rational Rayleigh/orbit search with mandatory negative controls (verify $\omega=2$ rank-2 stays $\le 1/2$, verify tampered non-$K_4$-free graph is rejected by the firewall!).
4. **Push 2D (Zero-`sorry` Lean 4 Certificate of Minimal Weighted Counterexample):**
   - Write `./WeightedSpectralTuranCounterexample.lean` proving in Lean 4 (check `which lean` — 4.36.0 or 4.37.1, zero external Mathlib imports if possible, empty axiom list `[]`!): (a) the minimal witness graph is $K_4$-free (via `decide`), and (b) its exact integer Gram matrix $X$ / weighted adjacency $A_{ij} = \langle x_i, x_j \rangle_+$ satisfies the exact algebraic inequality certifying $\lambda_1^2 + \lambda_2^2 + \lambda_3^2 > \frac{2}{3}\|A\|_F^2$ (via the Cauchy–Schwarz lower bound $\langle A, X \rangle^2 / \|X\|_F^2 > \frac{2}{3}\|A\|_F^2$, which is purely polynomial over $\mathbb{Z}$!!). Compile with `lean` and verify `#print axioms`!

### Deliverables (write inside `./`)
1. `./WHY_PEEL_SPECTRAL_TURAN_VERGE.md`: Full T1–T4 recursive Why-Peel + all live push findings (minimal $n_{\min}$, $\omega=4$ generalization, unweighted kill gate, Bridge #4 Verge benchmark, Lean 4 certificate; zero em/en dashes, zero host paths).
2. `./bridge4_verge_copositivity.py` + `./verify_cluster2_exact.py` (3-mode R4 `-I -B`, `-I -O -B`, `-I -B -W error` bit-identical, zero `__pycache__`, tamper tests).
3. `./WeightedSpectralTuranCounterexample.lean` (compiled `rc=0`, `0 sorry`, `#print axioms`).
4. `./RECEIPT_CLUSTER2.md` (`<=18 lines`: SHA-256s, minimal $n_{\min}$ & exact rational ratio, $\omega=4$ verdict, unweighted kill-gate verdict, Verge adapter result, Lean compile/axioms, 3-mode R4 hash).
