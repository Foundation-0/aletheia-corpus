# Cross-Family Adversarial Guillotine: Kalai Hyperconnectivity H_d(K_{n_1,...,n_k}) & All-k Weak-Order Dominance

Read:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/unseen_transfer_wave2/NEON_TRANSFER_STRIKE.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/unseen_transfer_wave2/oracle_transfer_w2.py`

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/unseen_transfer_wave2/astra_guillotine/`

## Mission (Zero-Shared-Code Cross-Family Referee!)
Independently build Kalai's hyperconnectivity matrix $H_d(G)$ over exact finite fields / $\mathbb{Q}$ (ZERO shared code with `oracle_transfer_w2.py`, ZERO floats!) and try RUTHLESSLY to break EVERY claim in `NEON_TRANSFER_STRIKE.md`:

1. **Theorem 1 (Complete 4-branch $O(k)$ closed-form rank $r_{\mathcal{H}_d}(K_{n_1,\dots,n_k})$ & max skew-stress rank $\rho_\Lambda$ for ALL $k \ge 2, d \ge 1$):**
   - Check EVERY boundary and adversarial partition: large $k=5,6,7,8$, unbalanced parts ($n_1 \gg n_2 \dots$), equal parts ($n_1=\dots=n_k$), $a_i + a_j > m$, $S_4 = \sum_{i=1}^4 a_i - 2m$ transition cliffs, odd $m$ vs even $m$, small $d=1,2,3$ and large $d$ near $N-1$!
   - Check the inclusion-exclusion formula $s_\Lambda = \max(0, \binom{m}{2} - \sum \binom{a_i}{2} + \sum_{i<j}\binom{(a_i+a_j-m)_+}{2})$ — wait: what if THREE subspaces have triple intersection $a_i + a_j + a_\ell > 2m$?! Can triple/quadruple inclusion-exclusion terms EVER cause a counterexample to that 2-term inclusion-exclusion formula?! HUNT HARD FOR THAT!!
   - Check the proof of the odd-$m$ Pfaffian-pencil bound and Zero-Coloop Dichotomy ($s_\Lambda > 0 \implies 0$ coloops)!
2. **Corollary 1 ($d$-hyperconnectivity iff $\sum \binom{n_i}{2} \le \binom{m}{2} \land (n_1 = m \lor n_1+n_2 \le m+1)$):** Test against direct $H_d$ rank!
3. **Theorem 2 (Hermitian Parity-Cure $\mathcal{S}_{\text{Herm}} = \mathcal{S}_{\operatorname{Sym}^2}(\mathcal{R}_d) \oplus i\,\mathcal{S}_{\Lambda^2}(\mathcal{H}_{d+1})$):** Verify rigorously over $\mathbb{C}$ (exact Gaussian rationals $\mathbb{Q}(i)$ or $\mathbb{F}_p[i]$!).
4. **Theorem 3 (All-$k$ Weak-Order Dominance $r_{\mathcal{H}_d}(K_{n_1,\dots,n_k}) \le r_{\mathcal{R}_d}(K_{n_1,\dots,n_k})$ for ALL $k\ge 2, d\ge 1$):** Compare directly against the PROVED `math0#632` closed form for $r_{\mathcal{R}_d}(K_{n_1,\dots,n_k})$ AND direct matrices for $10,000+$ partitions (including pathological 5..10-part partitions!). Verify the analytic proof line by line!
5. **Honest Novelty Check (`N0`/`N1`/`N2`):** Compare against Kalai (1985), Crespo Ruiz–Santos (2022/2023/2025 bipartite $k=2$ case!), Bernstein–Dewar–Gortler–Nixon–Sitharam–Theran!

## Deliverables
1. `verify_kalai_guillotine.py` (Pure Python stdlib, exact modular/rational arithmetic, ZERO floats, ZERO bare `assert`s, R4 3-mode parity).
2. `ASTRA_GUILLOTINE_KALAI_TRANSFER.md` (<=120 lines): Per-theorem verdict (`SURVIVED_SHIP_MATH0`, `SURVIVED_REFINED`, or `FALSIFIED_COUNTEREXAMPLE`), any counterexamples found (especially triple-overlap test!), proof audit, honest novelty (`N0`/`N1`/`N2`), and R4 SHA-256 receipt!
