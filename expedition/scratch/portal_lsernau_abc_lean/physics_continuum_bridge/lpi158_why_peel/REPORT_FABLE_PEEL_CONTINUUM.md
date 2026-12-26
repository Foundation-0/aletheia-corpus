# REPORT_FABLE_PEEL_CONTINUUM · LPI-158 Lineage B — Continuum-Physics & Field-Theory SOP-27 Why-Peel

**Scope.** Synthesis of `FABLE_HARVEST.md` (repository excavation of `Foundation-0/continuum`, main + PRs #83–#87, `packages/kahler-schur-ptkrein`, `periodic-table-invariants`, `thesis/`) with `SUMMARY_ASTRA_PEEL.md` (the Green-matrix information mechanism). This report is the Fable-lineage continuum-physics reading: what the peel `W_0 → W_bedrock` means as a statement about coarse-graining, curvature regimes, and information loss in a continuum field theory — and what it explicitly does **not** mean.

---

## 1. SOP-27 Why-Peel: `W_0 → W_bedrock` as a real-space RG statement

The peel is a chain of successively deeper re-descriptions of one object: a finite PSD block matrix `M = [[G, v],[vᵀ, H]]` with one marked information point `Y`.

- **W_0 (chain match, exact).** `G = P D_r Pᵀ`, `G_ij = t_min(i,j)`, `K = Δᵀ D_r⁻¹ Δ = G⁻¹`, `det G = ∏ r_i`. The Green matrix of a weighted chain *is* the covariance of an integrated process; its inverse precision is a discrete second-derivative (Dirichlet) operator. This is the lattice regularization of a 1D free field: `G` = propagator, `K` = action kernel.
- **W_1 (Theorem A — Schur–Kron decimation = Gaussian conditioning).** For any SPD `K` partitioned as `[[A, C],[Cᵀ, D]]`, restricting to taps `T` gives `S_T = (K⁻¹)_TT⁻¹`… precisely `S_T = A − C D⁻¹ Cᵀ = G_T⁻¹`. Energy split:
  `(v,y)ᵀK(v,y) = Q_T(v) + (y + D⁻¹Cᵀv)ᵀ D (y + D⁻¹Cᵀv)`,
  with conditional law `X_I | X_T ~ N(−D⁻¹Cᵀv, D⁻¹)`. Physically: integrating out the forgotten coordinates (`I`) at fixed retained boundary (`T`) is exactly **Schur-complement decimation** — the real-space RG step. The minimum-energy extension `E_T = (1, −D⁻¹Cᵀ)ᵀ` satisfies `K E_T = R_Tᵀ S_T`, `E_Tᵀ K E_T = S_T`.
- **W_2 (trees and arithmetic charts).** On trees `G_uv = Σ_{e∈[o,u]∩[o,v]} r_e = d_r(o, lca(u,v))` — the resistance metric is an ultrametric-like tree distance. Residue-ball leaves give `(log p)·min{h, ord_p(x−y)}`: a **log clock**, not a p-adic distance. Theorem B: three kernels on the same points, chain `P_o(R) = G → P_o(D_p) → C_o = P_o(D_p^{∘2})`.
- **W_3 (analogies killed — see §6).** Strassen and Cantor fold-ins fail; no vocabulary smuggling.
- **W_4 (meta-fold).** Puzzle-Artwork recognition + 2035 future-back inversion (§4, §5).
- **W_bedrock (7) — the exact coarse-graining loss identity.** For nested tap sets `T ⊆ U` with orthogonal projectors `Π_T = F_T G_T⁻¹ F_T*` onto the retained span (`Π_T Π_U = Π_T`):

  **`H − Q_T = (H − Q_U) + ‖(Π_U − Π_T) Y‖²`**

  This is the master equation of the whole peel. Read as continuum physics: `H` is the total information (squared norm) of the marked field configuration `Y`; `Q_T` is what a coarse-grained description on taps `T` recovers; the identity says **coarse-graining loss is exactly additive and exactly quadratic** — the loss from `U` down to `T` is the squared norm of the component of `Y` living in the retained-at-`U` but forgotten-at-`T` subspace. No cross terms, no approximation: an exact real-space RG `β`-function for information, with `Π_U − Π_T` the projector onto the shell of modes integrated out in that RG step. The surviving identity beyond positivity is **block congruence** (Haynsworth inertia additivity), not dynamics.

---

## 2. Meta-folding

The peel folds twice. First fold: the *same* linear-algebraic operation (Schur complement / bordered determinant / projector nesting) appears as (a) Gaussian conditioning in statistics, (b) Kron reduction in circuit theory, (c) harmonic extension in PDE, (d) arithmetic filtration restriction on residue towers, (e) real-space RG decimation in field theory. The meta-fold refuses to identify these: they share an *operator*, not an *interpretation*. Second fold: the artwork itself (finite RKHS + distinguished vector + trace maps) is recognized as one puzzle among many in the `Foundation-0/continuum` portfolio, and the 2035 inversion asks what future theorems this artwork *forces to exist* (§5). Meta-folding is complete only when the kills of §6 are stated with the same precision as the theorems.

---

## 3. The 3-regime geometric / signature phase diagram

The continuum repo's own witnesses (`studies/curvature-triad-and-transform-crossover`, `packages/kahler-schur-ptkrein`) plus the peel's inertia computations organize into three regimes, separated by **signature**, not by vocabulary:

| Regime | Geometry | Signature test | Exact witnesses |
|---|---|---|---|
| **I. Hilbert / Green** | Finite RKHS, PSD Gram, grounded resistance kernel | `M ⪰ 0`, `s_T = H − Q_T ≥ 0`, `det M_T = det(G_T)·s_T` | Grounded Green/resistance kernel is PSD on **every** finite connected graph (`L = BᵀWB ⪰ 0`); chain `G_ij = t_min(i,j)`; ` KahlerSchur.lean` Hermitian PSD Kähler split `g = Re G`, `Ω = 2 Im G` with exact 2×2 uncertainty bound and universal all-`d` Lagrange/Cauchy–Binet SOS over `Z[i]` |
| **II. CAT(0) / affine-invariant SPD(n)** | Nonpositively curved cone of SPD matrices, Bures–Wasserstein/affine-invariant metric | Geodesic convexity, `CAT(0)` comparison; Bures angle defect | `CAT(0)` flat-Euclidean witnesses: unit-arm tripod `det G = −4`, `vᵀGv = −3`, CN slack `2`, ratio `9/4`; directional width `W(S) = P/2` on Pythagorean triples; real-tensor floor `R⁴ ≥ n⁹` (`19,684 > 19,683`). **Bures separation: `√82 > 9`** — the Bures/Wasserstein distance between the compared covariance states exceeds the Hilbert-space chord bound `9`, certifying that regime II geometry is *not* regime I geometry |
| **III. Indefinite Krein / non-commutative** | Krein space `(H, η)`, `η² = I`, `η`-pseudo-Hermitian operators; broken-PT phases | Indefinite inertia, null norms, Jordan obstruction | `PTKrein.lean`: `krein_inner_conserved`, `krein_eigen_pairing_zero`, `krein_real_distinct_orthogonal`, `krein_broken_pt_null_norm` (broken-PT eigenstates have **zero** η-norm), `ep2_jordan_null_norm` / `ep2_jordan_obstruction_2d`, `krein_dark_mode_separates_ep2`; 4×4 witness `V* diag(2,2,1,−3) V` with inertia `(3,1)`. **Non-commutative commutator curvature:** for non-commuting covariance pulses the gap curvature is `(Q₁₂² + Q₂₁²)(u − v)²` — the squared commutator components `Q₁₂, Q₂₁` weight the coordinate separation `(u−v)²`, so curvature here is generated by *non-commutativity*, not by a metric |

**Regime boundaries are sharp and computable.** The tripod paradox resolves by signature bookkeeping across all three regimes at once: (i) `X = D_p − R_eff` (cycle/alternate-route effect, rank `|E|−|V|+1`) vanishes iff the graph is a tree, and if nonzero is **indefinite** — regime III behavior inside a regime-I object; (ii) squaring `D_p` is a second independent operation: on the unit tripod `D_p = R`, `G = I₃` (PSD) yet `C_o = 2I₃ − 11ᵀ` has `1ᵀC_o1 = −3`, `det = −4`, inertia `(2,1,0)` — fails PSD already on a tree; (iii) the cone-angle defect `⟨x, y∔z⟩ − ⟨x,y⟩ − ⟨x,z⟩ = 2` is a third, geometric obstruction. Haynsworth inertia additivity `In(M) = In(A) + In(D − B*A⁻¹B)` is the bookkeeping rule: unit `C_n` gives `In(X) = (a, n−a, 0)`, `In(C_o) = (n−a, a−1, 0)` with `a = m` for `n = 2m`, `a = 1 + 2⌊m/2⌋` for `n = 2m+1`.

**Causal-currents caveat (from `studies/causal-currents-continuum`).** A nonzero commutator alone implies neither Markov circulation nor loss of injectivity; the diagonal pulse `T_a(x) = x/(x+a)` contracts exactly when `(u+a)(v+a) > a`, with explicit counterexamples at `a = 1/2`. Regime-III curvature claims must be stated per-map, not per-vocabulary.

---

## 4. 2035 Future-Back Inversion

Invert the direction of proof: instead of deriving consequences from the artwork, ask which currently-missing theorems the artwork *requires* to exist by 2035, and predict them now.

**The blind spot:** compatibility of **one** marked vector `Y` through **all** restrictions `T`. A separately chosen budget `Q_T` on each reduced network need not measure the same information; the bedrock identity `(7)` is exactly the consistency condition that repairs this — it forces all `Q_T` to be readings of a single `H` and a single nested family of projectors. Predictions (falsifiable, exact-rational checkable):

1. **Pivot (6):** `C_T^⊥ = G_T − v_T v_Tᵀ/H` with `det C_T^⊥ / det G_T = s_T / H`, and height rigidity `|h_i − h_j|² ≤ λ² (e_i − e_j)ᵀ C_T^⊥ (e_i − e_j)`.
2. **The loss formula (7)** as the unique additive consistent coarse-graining law.
3. **Two realizations of the same `(G, v)` with different `H`** — verified concretely on K4 matched data: two indicator presentations with identical `(G, v)` give `H/log p = 15` or `12`, both with `E/log p = 12`. Same observable boundary data, different hidden information: the marked point `H` is *not* determined by `(G, v)`, and any future "information = boundary data" theorem is false without an `H`-compatibility hypothesis.

---

## 5. Honest portfolio Puzzle-Artwork map of `Foundation-0/continuum`

Separating **true pieces of this artwork** (the finite RKHS + marked vector + trace maps + Schur/projector mechanism) from **separate puzzles** that happen to live in the same repo:

**True pieces of this artwork:**
- **`#70` / `study brownian-tap-schur-tripod` (commit `2269124`, PR #87):** grounded tap reduction, scalar Schur budget, four-point tripod obstruction — `TapTripod.lean` (263 lines) + `VerifyAxioms.lean` + `verify_tap_tripod.py`. Direct formalization of the peel's W_1/W_bedrock mechanism.
- **`packages/kahler-schur-ptkrein/KahlerSchur.lean` (781 lines):** Hermitian Kähler split over `Z[i]`, exact 2×2 PSD uncertainty bound, universal all-`d` cleared-denominator Kähler–Schur–Lagrange SOS identity, exact Hermitian Schur congruence `d² Q_G(x,y) = d Q_{S_d}(x) + Q_D(dy + D_adj B* x)`. This is the regime-I algebraic backbone — **but** its Berry-curvature/PT-symmetric content is a *separate puzzle* (see kills).
- **PRs #83–#87 (gain realizability / Hagedorn tail, Leech covering angle, Hagedorn free-field units, H4/600-cell isotropy audit, tripod obstruction):** the gain-realizability study (`#83`) contains the rank-one Sherman–Morrison conductance envelope `R(Δc) = R₀ − Δc d²/(1 + Δc R_uw)`, `g = G τ/(1+τ)` — a genuine regime-I/RG-adjacent piece (Möbius contrast response, `G = 1 − R_short/R₀`). The Leech (`#84`), Hagedorn (`#85`), and H4/600-cell (`#86`) studies are **separate puzzles**: sphere-packing covering angles, free-field partition polynomials, and finite-group isotropy cancellation share no operator with the marked-vector artwork.
- **`periodic-table-invariants/`:** certificate JSON + verifier for a periodic table of invariants — a **classification index**, useful as a map but not itself a piece of the artwork.
- **`thesis/continuum.md`:** the narrative synthesis layer; read it as the map legend, not as a theorem source.

**Separate puzzles (do not fold into this artwork):** `wall-breaker-adelic` (Bruhat–Tits/Witt-carry arithmetic), `schur-steklov-galois`, `pi-packing-covering-dichotomy`, `coxeter-pi-dichotomy-nonade`, `trig-creal`, `transverse-dag-theory`, the `expedition-synthesis` scripts (fold-sheaf collapse, tropical quotient sheaf bridge, two-loop omitted variable), `causal-currents-continuum` pulse dynamics, `galactic-shadow-duality`, `quasicrystal-scale-invariants`, `k-collar-orthoplex-sos`, `latent-codec-duality`, `continuum-boundary-leakage`. The `PTKrein.lean` half of `kahler-schur-ptkrein` belongs to regime III and is a separate puzzle from the regime-I Kähler–Schur half despite sharing a package.

---

## 6. Explicit Law-4 / Law-5 kills (zero vocabulary smuggling)

- **Law 4 (no false transfer):** Matrix inversion implies neither Gibbs self-similarity nor any probability law for original digit values (counterexample: `b, 2b` with squared lengths `1` and `4`, pairing `2`). "Z itself must be linear" is false as typed — bijective relabelling preserves information; entropy (nats) becomes a squared norm only through the information point + splitting lemma, `s_T = dist(ζ(P_w), ζ(N_w) ∔ I)²`. For general centered variables `E_T X_T` is only the best **linear** predictor. `HasFullNorm` does not imply the resistor sign constraint (three disjoint equal Haar bands give `K₁₂ = +1`).
- **Law 5 (no operator/obstruction smuggling):** Strassen "duality" ≠ the attained quadratic dual `Q_T(v) = max_a(2aᵀv − aᵀG_T a)` — different domain, quantifier, operation, conclusion. Cantor diagonalization is a fixed-point obstruction on `ℝ/ℤ` (two reductions give `‖y−x−1/4‖ ≤ 1/8` and `‖x−y−1/4‖ ≤ 1/8`, summing to `1/2 ≤ 1/4`; even `3/16` defeats those tolerances) — no negative covariance, no Cantor step in the energy split (1). **No Berry curvature, PT symmetry, or Kähler dynamics transferred from `KahlerSchur.lean`** — Haynsworth inertia says nothing about dynamical generators. No map intertwines Witt carries / Vojta Jacobian minors with `B₀ᵀ j = 0`; `a+b=c` is not an adelic cycle (`p = 3`: `1+1 = 2` vs `1+2 = 3`, identical input valuations, output depths `0` vs `1`). A first cycle forces discrepancy `X ≠ 0`, never a general implication of negative comparison inertia.

---

## 7. Next-stage continuum-physics theorems (sharp, falsifiable)

1. **Exact RG shell-additivity theorem (formalize first).** For any SPD `K` and nested taps `T ⊆ U ⊆ N`, with `Π_T` the orthogonal projectors of the bordered system: `H − Q_T = (H − Q_U) + ‖(Π_U − Π_T)Y‖²`, together with `S_T = G_T⁻¹ = A − CD⁻¹Cᵀ`, `K E_T = R_Tᵀ S_T`, `E_Tᵀ K E_T = S_T`, `M_T ⪰ 0 ⟺ s_T ≥ 0`, `det M_T = det(G_T)·s_T` with nullspace `(w, −1)` at equality, and pivot `det C_T^⊥/det G_T = s_T/H` — all in exact rational arithmetic, plus the one-marked-`(G,v,H)` compatibility through the whole restriction family (the 2035 blind spot). *Falsifier:* any nested triple `T ⊂ U ⊂ N` on any named network where the identity fails by a nonzero rational.
2. **Signature phase-boundary theorem.** For the three kernels `D_p − R_eff`, `P_o(D_p)`, `C_o = P_o(D_p^{∘2})` on a finite connected graph: `X = D_p − R_eff` is PSD iff the graph is a tree (else indefinite with explicit two-coordinate compression `±x`), and `C_o` fails PSD on the unit tripod with inertia exactly `(2,1,0)`; combined with the Bures separation `√82 > 9`, this gives a computable three-regime classifier. *Falsifier:* a connected non-tree graph with `X ⪰ 0`, or a tree on which `C_o ⪰ 0`.
3. **Commutator-curvature quantization theorem.** For covariance pulses with non-commuting coordinate maps `Q₁₂, Q₂₁`, the gap curvature `(Q₁₂² + Q₂₁²)(u−v)²` is the *exact* second-order term of the pulled-back distance, and it vanishes iff the pulses commute on the compared coordinates — separating regime-III (Krein/non-commutative) curvature from regime-I/II metric curvature by an exact algebraic test. *Falsifier:* a commuting pair with nonzero `(Q₁₂² + Q₂₁²)(u−v)²` curvature, or a non-commuting pair with zero curvature at second order.

---

*Lineage: LPI-158 B (Fable). Sources: `FABLE_HARVEST.md`, `SUMMARY_ASTRA_PEEL.md`. All exact-arithmetic claims above are inherited from the Astra probe certificates (`probe_lpi158_astra.py`, PASS under `python3 -I -B`) and the continuum repo's own verifiers; no new computation was run for this synthesis.*
