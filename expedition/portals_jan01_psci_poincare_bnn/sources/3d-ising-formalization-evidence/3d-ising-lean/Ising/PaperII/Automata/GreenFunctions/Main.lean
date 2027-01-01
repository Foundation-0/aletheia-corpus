import Ising.PaperII.Automata.GreenFunctions.Period
import Ising.PaperII.Automata.GreenFunctions.Hat
import Ising.Shared.Lattice.Determinants.Definitions

/-!
# Stage AK: entry points (Section `mod:sec-fisher`, tex l.2236-2422)

One theorem per inventory entry of stage AK of `manuscript/cubic_ising_ams.tex`
("Arithmetic and finite-volume representations for the cubic Ising pressure"):

* `cubAK_main_I59`: Definition `mod:def-decoration` (l.2245-2269), the eighteen-label gadget, the
  decorated graph `𝒟_L` and its lexicographic order;
* `cubAK_main_I60`: Lemma `mod:lem-bijection` (l.2271-2318), the weight-preserving bijection
  between perfect matchings of `𝒟_L` and even edge subsets of `T_L`, and the unique matching of
  nonzero weight at `z = 0`;
* `cubAK_main_I61`: equations `mod:eq-haf-physical` and `mod:eq-unimodular` (l.2320-2337),
  `Haf W_L(z) = P_{T_L}(z)`, `Pf A₀ = 1`, `det A₀ = 1`, `A₀⁻¹ ∈ M₁₈(ℤ)`, `Pf A_L(0) = 1`;
* `cubAK_main_I62`: the Laurent symbol (l.2339-2358), `𝒜ᵀ(z, X) = -𝒜(z, X⁻¹)`, its inverse
  `𝒢 = ∑ g(r; k) z^k X^r` with integral `g(r; k)`;
* `cubAK_main_I63`: Lemma `mod:lem-propagation` (l.2360-2401), the light cone, the periodization
  and the windings `{-1, 0, 1}³` for `L = 2n + 3`, `k ≤ n`;
* `cubAK_main_I64`: the ordinary Green matrix (l.2403-2422), rationality, the index shift and the
  degree bounds `18, 36` (determinant) and `17, 34` (adjugate).

Conventions: the paper's directions `e₁, e₂, e₃` are `i : Fin 3` (`infraUnit L i`, `cubAK_unit i`);
the paper's matrices over `ℤ⟦z⟧` are `cubAK_WL (PowerSeries ℤ) L PowerSeries.X` and
`cubAK_AL (PowerSeries ℤ) L PowerSeries.X`; `P_{T_L} = P_L^{per}` is the library's `torusHtPoly L`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

universe u

/-- Every Laurent polynomial is the sum of its terms `c_r X^r`. -/
theorem cubAK_lau_expand (f : cubAK_Lau) :
    f = ∑ r ∈ f.coeff.support, f.coeff r • cubAK_mono r := by
  ext r
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [cubAK_mono, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h)

/-- **[I59] Definition `mod:def-decoration`** (tex l.2245-2269). The cell gadget has the twelve
edges of the four triangles `(0,2,12), (4,13,14), (6,15,16), (8,10,17)` and the nine reference
pairs `(0,1), …, (16,17)`: twenty-one local edges; the stubs are `1, 3, 5` (`a_i`) and `7, 9, 11`
(`b_i`). For every `L ≥ 1` the edges of `𝒟_L` are the local edges inside a cell and the physical
edges `{(u, a_i), (u + e_i, b_i)}`, and the vertices are ordered lexicographically by
`(u₁, u₂, u₃, α)` with `u_i ∈ {0, …, L-1}`. -/
theorem cubAK_main_I59 :
    cubAK_triEdges = {s(0, 2), s(0, 12), s(2, 12), s(4, 13), s(4, 14), s(13, 14), s(6, 15),
      s(6, 16), s(15, 16), s(8, 10), s(8, 17), s(10, 17)} ∧
    cubAK_refEdges = {s(0, 1), s(2, 3), s(4, 5), s(6, 7), s(8, 9), s(10, 11), s(12, 13),
      s(14, 15), s(16, 17)} ∧
    Disjoint cubAK_triEdges cubAK_refEdges ∧ cubAK_localEdges.card = 21 ∧
    cubAK_stubs = {1, 3, 5, 7, 9, 11} ∧
    (∀ (L : ℕ) [NeZero L] (x y : cubAK_Vtx L),
      (s(x, y) ∈ cubAK_edges L ↔
        (cubAK_site x = cubAK_site y ∧ s(cubAK_label x, cubAK_label y) ∈ cubAK_localEdges) ∨
        ∃ i : Fin 3,
          (cubAK_label x = cubAK_out i ∧ cubAK_label y = cubAK_in i ∧
            cubAK_site y = cubAK_site x + infraUnit L i) ∨
          (cubAK_label x = cubAK_in i ∧ cubAK_label y = cubAK_out i ∧
            cubAK_site x = cubAK_site y + infraUnit L i)) ∧
      (x < y ↔
        (cubAK_site x 0).val < (cubAK_site y 0).val ∨
        ((cubAK_site x 0).val = (cubAK_site y 0).val ∧
          (cubAK_site x 1).val < (cubAK_site y 1).val) ∨
        ((cubAK_site x 0).val = (cubAK_site y 0).val ∧
          (cubAK_site x 1).val = (cubAK_site y 1).val ∧
          (cubAK_site x 2).val < (cubAK_site y 2).val) ∨
        ((cubAK_site x 0).val = (cubAK_site y 0).val ∧
          (cubAK_site x 1).val = (cubAK_site y 1).val ∧
          (cubAK_site x 2).val = (cubAK_site y 2).val ∧ cubAK_label x < cubAK_label y))) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun L _ x y ↦ ⟨?_, ?_⟩⟩
  · rw [cubAK_edges, Finset.mem_union, cubAK_mk_mem_localSet, cubAK_mk_mem_physSet]
  · exact cubAK_lt_iff_lex x y

/-- **[I60] Lemma `mod:lem-bijection`** (tex l.2271-2318). For `L ≥ 3` there is a
weight-preserving bijection between the perfect matchings of `𝒟_L` and the even edge subsets of
`T_L`: an original edge is active iff its intercell edge is selected (`cubAK_active`), and the
weight of a matching for `W_L(z)` is `z^{|S|}` (any commutative ring, any `z`). At `z = 0` the
reference matching (the nine reference pairs in every cell) is the unique perfect matching of
nonzero weight. -/
theorem cubAK_main_I60 (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    Set.BijOn (cubAK_active L) (cubAK_pm L : Set (Finset (Sym2 (cubAK_Vtx L))))
      (cubAK_evenSets L : Set (Finset (Sym2 (InfraSite L)))) ∧
    (∃ e : (cubAK_pm L : Set (Finset (Sym2 (cubAK_Vtx L)))) ≃
        (cubAK_evenSets L : Set (Finset (Sym2 (InfraSite L)))),
      ∀ M, (e M : Finset (Sym2 (InfraSite L))) = cubAK_active L M ∧
        ∀ (R : Type u) [CommRing R] (z : R),
          ∏ f ∈ (M : Finset (Sym2 (cubAK_Vtx L))), cubAK_WL R L z f.inf f.sup =
            z ^ (e M : Finset (Sym2 (InfraSite L))).card) ∧
    cubAK_refMatching L ∈ cubAK_pm L ∧ cubAK_active L (cubAK_refMatching L) = ∅ ∧
    ∀ M ∈ cubAK_pm L, (∏ f ∈ M, cubAK_WL ℤ L 0 f.inf f.sup ≠ 0 ↔ M = cubAK_refMatching L) := by
  have hbij : Set.BijOn (cubAK_active L) (cubAK_pm L : Set (Finset (Sym2 (cubAK_Vtx L))))
      (cubAK_evenSets L : Set (Finset (Sym2 (InfraSite L)))) :=
    ⟨fun M hM ↦ cubAK_active_mem_evenSets hL hM, cubAK_active_injOn hL, cubAK_active_surjOn hL⟩
  refine ⟨hbij, ⟨hbij.equiv _, fun M ↦ ⟨rfl, fun R _ z ↦ cubAK_weight_eq hL R z M.2⟩⟩,
    cubAK_refMatching_mem_pm, cubAK_active_refMatching,
    fun M hM ↦ cubAK_zero_weight_iff hL ℤ hM⟩

/-- **[I61] Equations `mod:eq-haf-physical` and `mod:eq-unimodular`** (tex l.2320-2337). For
`L ≥ 3`: `Haf W_L(z) = P_{T_L}(z) = P_L^{per}(z)` over `ℤ⟦z⟧` and over `ℤ[z]`, where
`P_{T_L} = torusHtPoly L` is the even-subgraph polynomial of the torus (the library's
`evenDetEnum ℤ (infraEdges L)`; over `ℚ` it is `torusHtGraphSeries (infraEdges L)`). Moreover
`Pf A₀ = 1`, `det A₀ = 1`, `A₀⁻¹ ∈ M₁₈(ℤ)` (the adjugate; the rational inverse is integral), the
reference pairs do not cross and `Pf A_L(0) = 1` (these hold for every `L ≥ 1`). -/
theorem cubAK_main_I61 (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    cubAI_Haf (cubAK_WL (PowerSeries ℤ) L PowerSeries.X) = (torusHtPoly L : PowerSeries ℤ) ∧
    cubAI_Haf (cubAK_WL (Polynomial ℤ) L Polynomial.X) = torusHtPoly L ∧
    torusHtPoly L = evenDetEnum ℤ (infraEdges L) ∧
    PowerSeries.map (Int.castRingHom ℚ) (cubAI_Haf (cubAK_WL (PowerSeries ℤ) L PowerSeries.X)) =
      torusHtGraphSeries (infraEdges L) ∧
    cubAI_Pf (cubAK_A0 ℤ) = 1 ∧ (cubAK_A0 ℤ).det = 1 ∧
    cubAK_A0 ℤ * (cubAK_A0 ℤ)⁻¹ = 1 ∧ (cubAK_A0 ℤ)⁻¹ * cubAK_A0 ℤ = 1 ∧
    (cubAK_A0 ℤ)⁻¹ = (cubAK_A0 ℤ).adjugate ∧
    (cubAK_A0 ℚ)⁻¹ = ((cubAK_A0 ℤ)⁻¹).map (Int.castRingHom ℚ) ∧
    cubAI_cr (cubAK_refMatching L) = 0 ∧ cubAI_Pf (cubAK_AL ℤ L 0) = 1 ∧
    PowerSeries.constantCoeff (cubAI_Pf (cubAK_AL (PowerSeries ℤ) L PowerSeries.X)) = 1 := by
  have hps : (torusHtPoly L).eval₂ (Int.castRingHom (PowerSeries ℤ)) PowerSeries.X =
      (torusHtPoly L : PowerSeries ℤ) := by
    have h : Polynomial.eval₂RingHom (Int.castRingHom (PowerSeries ℤ)) PowerSeries.X =
        Polynomial.coeToPowerSeries.ringHom := by
      apply Polynomial.ringHom_ext
      · intro a
        simp
      · simp
    exact congrArg (fun f ↦ f (torusHtPoly L)) h
  have hpol : (torusHtPoly L).eval₂ (Int.castRingHom (Polynomial ℤ)) Polynomial.X =
      torusHtPoly L := by
    rw [show Int.castRingHom (Polynomial ℤ) = Polynomial.C from RingHom.ext_int _ _,
      Polynomial.eval₂_C_X]
  have hHaf := cubAK_Haf_WL hL (PowerSeries ℤ) PowerSeries.X
  rw [hps] at hHaf
  refine ⟨hHaf, ?_, rfl, ?_, cubAK_Pf_A0 ℤ, cubAK_det_A0 ℤ, cubAK_A0_inv.2.1, cubAK_A0_inv.2.2.1,
    cubAK_A0_inv.2.2.2, cubAK_A0_inv_map ℚ, cubAK_cr_refMatching L, cubAK_Pf_AL_zero ℤ L,
    cubAK_constantCoeff_Pf_AL L⟩
  · rw [cubAK_Haf_WL hL, hpol]
  · rw [hHaf, torusHt_map_poly]

/-- **[I62] The Laurent symbol** (tex l.2339-2358). `𝒜(z, X) = A₀ + z ∑_i (X_i E_{a_i b_i} -
X_i⁻¹ E_{b_i a_i})` with `(a_i) = (1, 3, 5)`, `(b_i) = (7, 9, 11)`; `𝒜ᵀ(z, X) = -𝒜(z, X⁻¹)`; the
finite periodized matrix `A_L(z)` is skew-symmetric (every `L ≥ 1`); `𝒜` is invertible over
`ℤ[X^{±1}]⟦z⟧` and `𝒢 = 𝒜⁻¹ = ∑_k ∑_r g(r; k) z^k X^r` with integral `18 × 18` matrices
`g(r; k)`: the inverse computed over `ℚ[X^{±1}]⟦z⟧` has the same (integer) coefficients. -/
theorem cubAK_main_I62 :
    cubAK_symbol = cubAK_A0 (PowerSeries cubAK_Lau) +
      (PowerSeries.X : PowerSeries cubAK_Lau) •
        ∑ i : Fin 3, (Matrix.single (cubAK_out i) (cubAK_in i)
            (PowerSeries.C (cubAK_mono (cubAK_unit i))) -
          Matrix.single (cubAK_in i) (cubAK_out i) (PowerSeries.C (cubAK_mono (-cubAK_unit i)))) ∧
    cubAK_symbol.transpose = -(cubAK_symbol.map (PowerSeries.map cubAK_inv)) ∧
    (∀ (L : ℕ) [NeZero L], cubAI_IsAlt (cubAK_AL (PowerSeries ℤ) L PowerSeries.X)) ∧
    IsUnit cubAK_symbol.det ∧ cubAK_symbol * cubAK_G = 1 ∧ cubAK_G * cubAK_symbol = 1 ∧
    (∀ (k : ℕ) (α β : Fin 18), PowerSeries.coeff k (cubAK_G α β) =
      ∑ r ∈ (PowerSeries.coeff k (cubAK_G α β)).coeff.support, cubAK_g r k α β • cubAK_mono r) ∧
    (∀ (r : Fin 3 → ℤ) (k : ℕ) (α β : Fin 18),
      (PowerSeries.coeff k ((cubAK_symbol.map (PowerSeries.map cubAK_toRat))⁻¹ α β)).coeff r =
        (cubAK_g r k α β : ℚ)) := by
  refine ⟨?_, cubAK_symbol_transpose, fun L _ ↦ cubAK_AL_isAlt _ _, cubAK_symbol_inv.1,
    cubAK_symbol_inv.2.1, cubAK_symbol_inv.2.2, fun k α β ↦ cubAK_lau_expand _, cubAK_g_rat⟩
  rw [cubAK_symbol, cubAK_A1, ← RingHom.mapMatrix_apply, map_sum]
  simp only [map_sub, RingHom.mapMatrix_apply, Matrix.map_single]

/-- **[I63] Lemma `mod:lem-propagation`** (tex l.2360-2401). The light cone `g(r; k) = 0` for
`‖r‖₁ > k`; the geometric expansion `[z^k] 𝒢 = (-A₀⁻¹ 𝒜₁)^k A₀⁻¹` of the proof; for every
`L ≥ 1`, `A_L(z)` is the periodization of the symbol (displacement convention, l.2349-2352),
`G_L = A_L⁻¹` is a two-sided inverse over `ℤ⟦z⟧`, and for cell representatives
`u, v ∈ {0, …, L-1}³`, `[z^k] (G_L)_{(u,α),(v,β)} = ∑_{w ∈ ℤ³} g_{αβ}(v - u + L w; k)`, a sum with
finitely many nonzero terms; for `L = 2n + 3` and `0 ≤ k ≤ n` only `w ∈ {-1, 0, 1}³`
contribute. -/
theorem cubAK_main_I63 :
    (∀ (r : Fin 3 → ℤ) (k : ℕ), (k : ℤ) < ∑ i, |r i| → cubAK_g r k = 0) ∧
    (∀ k : ℕ, cubAK_G.map (PowerSeries.coeff k) = (-(cubAK_B * cubAK_A1)) ^ k * cubAK_B) ∧
    (∀ (L : ℕ) [NeZero L] (u v : InfraSite L) (α β : Fin 18) (k : ℕ),
      (Function.support fun w : Fin 3 → ℤ ↦
          (PowerSeries.coeff k (cubAK_symbol α β)).coeff
            (fun i ↦ ((v i).val : ℤ) - (u i).val + L * w i)).Finite ∧
        PowerSeries.coeff k
            (cubAK_AL (PowerSeries ℤ) L PowerSeries.X (cubAK_cell L u α) (cubAK_cell L v β)) =
          ∑ᶠ w : Fin 3 → ℤ, (PowerSeries.coeff k (cubAK_symbol α β)).coeff
            (fun i ↦ ((v i).val : ℤ) - (u i).val + L * w i)) ∧
    (∀ (L : ℕ) [NeZero L], cubAK_AL (PowerSeries ℤ) L PowerSeries.X * cubAK_GL L = 1 ∧
      cubAK_GL L * cubAK_AL (PowerSeries ℤ) L PowerSeries.X = 1) ∧
    (∀ (L : ℕ) [NeZero L] (u v : InfraSite L) (α β : Fin 18) (k : ℕ),
      (Function.support fun w : Fin 3 → ℤ ↦
          cubAK_g (fun i ↦ ((v i).val : ℤ) - (u i).val + L * w i) k α β).Finite ∧
        PowerSeries.coeff k (cubAK_GL L (cubAK_cell L u α) (cubAK_cell L v β)) =
          ∑ᶠ w : Fin 3 → ℤ, cubAK_g (fun i ↦ ((v i).val : ℤ) - (u i).val + L * w i) k α β) ∧
    (∀ n k : ℕ, k ≤ n → ∀ (L : ℕ) [NeZero L], L = 2 * n + 3 →
      ∀ (u v : InfraSite L) (α β : Fin 18) (w : Fin 3 → ℤ), (∃ i, 2 ≤ |w i|) →
        cubAK_g (fun i ↦ ((v i).val : ℤ) - (u i).val + L * w i) k α β = 0) ∧
    (∀ n k : ℕ, k ≤ n → ∀ (L : ℕ) [NeZero L], L = 2 * n + 3 →
      ∀ (u v : InfraSite L) (α β : Fin 18),
        PowerSeries.coeff k (cubAK_GL L (cubAK_cell L u α) (cubAK_cell L v β)) =
          ∑ w ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.Icc (-1 : ℤ) 1),
            cubAK_g (fun i ↦ ((v i).val : ℤ) - (u i).val + L * w i) k α β) :=
  ⟨cubAK_g_eq_zero, cubAK_G_coeff, fun L _ u v α β k ↦ cubAK_AL_coeff L u v α β k,
    fun L _ ↦ (cubAK_GL_inv L).2, fun L _ u v α β k ↦ cubAK_GL_coeff L u v α β k,
    fun n k hk L _ hL u v α β w hw ↦ cubAK_windings n k hk L hL u v α β w hw,
    fun n k hk L _ hL u v α β ↦ cubAK_GL_coeff_box n k hk L hL u v α β⟩

/-- **[I64] The ordinary Green matrix** (tex l.2403-2422). Every entry of
`Â(z, X) = 𝒜(z X₁X₂X₃, X)` is a polynomial in `z, X₁, X₂, X₃` (the substitution of the symbol);
`det Â` has constant term `1`; `Ĝ = 𝒢(z X₁X₂X₃, X)` is the inverse of `Â` over
`ℤ⟦z, X₁, X₂, X₃⟧`, an ordinary rational power-series matrix `Ĝ = adj(Â) / det Â`; the index
shift `g_{αβ}(r; k) = [z^k X₁^{r₁+k} X₂^{r₂+k} X₃^{r₃+k}] Ĝ_{αβ}` holds when all indices are
nonnegative, and `g(r; k) = 0` otherwise; `deg_z det Â ≤ 18`, `deg_{X_i} det Â ≤ 36`,
`deg_z adj(Â) ≤ 17`, `deg_{X_i} adj(Â) ≤ 34` (variables: `0 = z`, `i.succ = X_{i+1}`). -/
theorem cubAK_main_I64 :
    (∀ α β : Fin 18,
      (cubAK_Ahat α β : MvPowerSeries (Fin 4) ℤ) = cubAK_shift (cubAK_symbol α β)) ∧
    MvPolynomial.constantCoeff cubAK_Ahat.det = 1 ∧
    cubAK_Ahat.map MvPolynomial.coeToMvPowerSeries.ringHom * cubAK_Ghat = 1 ∧
    cubAK_Ghat * cubAK_Ahat.map MvPolynomial.coeToMvPowerSeries.ringHom = 1 ∧
    (∀ α β : Fin 18, cubAK_Ghat α β =
      (cubAK_Ahat.adjugate α β : MvPowerSeries (Fin 4) ℤ) *
        MvPowerSeries.invOfUnit (cubAK_Ahat.det : MvPowerSeries (Fin 4) ℤ) 1) ∧
    (∀ (r : Fin 3 → ℤ) (k : ℕ), (∀ i, 0 ≤ r i + k) → ∀ α β : Fin 18,
      cubAK_g r k α β =
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm (Fin.cons k fun i ↦ (r i + k).toNat))
          (cubAK_Ghat α β)) ∧
    (∀ (r : Fin 3 → ℤ) (k : ℕ), (∃ i, r i + k < 0) → cubAK_g r k = 0) ∧
    (MvPolynomial.degreeOf 0 cubAK_Ahat.det ≤ 18 ∧
      ∀ i : Fin 4, i ≠ 0 → MvPolynomial.degreeOf i cubAK_Ahat.det ≤ 36) ∧
    ∀ α β : Fin 18, MvPolynomial.degreeOf 0 (cubAK_Ahat.adjugate α β) ≤ 17 ∧
      ∀ i : Fin 4, i ≠ 0 → MvPolynomial.degreeOf i (cubAK_Ahat.adjugate α β) ≤ 34 :=
  ⟨cubAK_Ahat_eq_shift, cubAK_constantCoeff_det_Ahat, cubAK_Ghat_inv.1, cubAK_Ghat_inv.2,
    cubAK_Ghat_eq, fun r k hr α β ↦ cubAK_index_shift r k hr α β, cubAK_g_eq_zero_of_neg,
    cubAK_degreeOf_det, cubAK_degreeOf_adjugate⟩

end Ising3D
