import Ising.PaperII.Automata.GreenFunctions.Pf
import Ising.PaperII.Automata.GreenFunctions.Geometry

/-!
# Stage AK: the Laurent symbol and its Green coefficients (tex l.2339-2401)

* `𝒜(z, X)ᵀ = -𝒜(z, X⁻¹)` (`cubAK_symbol_transpose`);
* `𝒜` is invertible over `Λ⟦z⟧`, `Λ = ℤ[X^{±1}]`, since its determinant has constant term
  `det A₀ = 1`; `𝒢 = 𝒜⁻¹ = ∑_k ∑_r g(r; k) z^k X^r` with integral `g(r; k)`, and over `ℚ` the
  inverse has the same coefficients (`cubAK_symbol_inv`, `cubAK_G_map_rat`, `cubAK_g_rat`);
* the geometric expansion `[z^k] 𝒢 = (-A₀⁻¹ 𝒜₁)^k A₀⁻¹` (`cubAK_G_coeff`);
* the light cone `g(r; k) = 0` for `‖r‖₁ > k` (equation `mod:eq-cone`, `cubAK_g_eq_zero`).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-- The integer inverse `A₀⁻¹` viewed over the Laurent polynomial ring. -/
noncomputable def cubAK_B : Matrix (Fin 18) (Fin 18) cubAK_Lau :=
  ((cubAK_A0 ℤ)⁻¹).map (Int.castRingHom cubAK_Lau)

/-- The coefficient map `ℤ → ℚ` on Laurent polynomials. -/
noncomputable def cubAK_toRat : cubAK_Lau →+* AddMonoidAlgebra ℚ (Fin 3 → ℤ) :=
  AddMonoidAlgebra.mapRingHom (Fin 3 → ℤ) (Int.castRingHom ℚ)

/-- The symbol is `A₀ + z 𝒜₁` with `A₀` and `𝒜₁` constant in `z`. -/
theorem cubAK_symbol_eq :
    cubAK_symbol = (cubAK_A0 cubAK_Lau).map PowerSeries.C +
      (PowerSeries.X : PowerSeries cubAK_Lau) • cubAK_A1.map PowerSeries.C := by
  rw [cubAK_symbol, cubAK_A0_map]

/-- The inversion `X ↦ X⁻¹` sends the Laurent monomial `X^r` to `X^{-r}`. -/
theorem cubAK_gr_inv_mono (r : Fin 3 → ℤ) : cubAK_inv (cubAK_mono r) = cubAK_mono (-r) := by
  simp [cubAK_inv, cubAK_mono, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single]

/-- The intercell part satisfies `𝒜₁(X)ᵀ = -𝒜₁(X⁻¹)`. -/
theorem cubAK_gr_A1_transpose : cubAK_A1.transpose = -(cubAK_A1.map cubAK_inv) := by
  rw [← RingHom.mapMatrix_apply, cubAK_A1, map_sum, Matrix.transpose_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sub, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_single,
    Matrix.map_single, cubAK_gr_inv_mono, cubAK_gr_inv_mono, neg_neg, Matrix.transpose_sub,
    Matrix.transpose_single, Matrix.transpose_single, neg_sub]

/-- **`𝒜(z, X)ᵀ = -𝒜(z, X⁻¹)`**, where `X⁻¹` is the inversion `cubAK_inv` of `Λ` applied to the
coefficients of the `z`-series. -/
theorem cubAK_symbol_transpose :
    cubAK_symbol.transpose = -(cubAK_symbol.map (PowerSeries.map cubAK_inv)) := by
  have h0 := cubAK_A0_isAlt (PowerSeries cubAK_Lau)
  have h1 := cubAK_A0_map (PowerSeries.map cubAK_inv)
  refine Matrix.ext fun α β ↦ ?_
  have h2 := congrArg (fun M ↦ M α β) cubAK_gr_A1_transpose
  have h3 := congrArg (fun M ↦ M α β) h1
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply] at h2 h3
  simp only [cubAK_symbol, Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_mul, PowerSeries.map_X,
    PowerSeries.map_C, h3, h0.1 α β, h2, map_neg]
  ring

/-- The constant coefficient (in `z`) of the symbol is `A₀`. -/
theorem cubAK_gr_const_symbol :
    cubAK_symbol.map PowerSeries.constantCoeff = cubAK_A0 cubAK_Lau := by
  rw [cubAK_symbol_eq]
  refine Matrix.ext fun α β ↦ ?_
  simp [Matrix.map_apply]

/-- The determinant of the symbol is a unit of `Λ⟦z⟧`: its constant term is `det A₀ = 1`. -/
theorem cubAK_gr_det_unit : IsUnit cubAK_symbol.det := by
  rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply,
    cubAK_gr_const_symbol, cubAK_det_A0]
  exact isUnit_one

/-- The symbol is invertible over `Λ⟦z⟧` and `𝒢 = 𝒜⁻¹` is a two-sided inverse. -/
theorem cubAK_symbol_inv :
    IsUnit cubAK_symbol.det ∧ cubAK_symbol * cubAK_G = 1 ∧ cubAK_G * cubAK_symbol = 1 := by
  exact ⟨cubAK_gr_det_unit, Matrix.mul_nonsing_inv _ cubAK_gr_det_unit,
    Matrix.nonsing_inv_mul _ cubAK_gr_det_unit⟩

/-- **Integrality.** Over `ℚ[X^{±1}]⟦z⟧` the inverse of the symbol is the image of `𝒢`. -/
theorem cubAK_G_map_rat :
    (cubAK_symbol.map (PowerSeries.map cubAK_toRat))⁻¹ =
      cubAK_G.map (PowerSeries.map cubAK_toRat) := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.map_mul, cubAK_symbol_inv.2.1, Matrix.map_one _ (map_zero _) (map_one _)]

/-- **Integrality, coefficientwise.** The coefficient of `z^k X^r` in the inverse of the symbol
over `ℚ[X^{±1}]⟦z⟧` is the integer `g(r; k)`. -/
theorem cubAK_g_rat (r : Fin 3 → ℤ) (k : ℕ) (α β : Fin 18) :
    (PowerSeries.coeff k ((cubAK_symbol.map (PowerSeries.map cubAK_toRat))⁻¹ α β)).coeff r =
      (cubAK_g r k α β : ℚ) := by
  rw [cubAK_G_map_rat, Matrix.map_apply, PowerSeries.coeff_map, cubAK_toRat,
    AddMonoidAlgebra.coeff_mapRingHom]
  simp [cubAK_g]

/-- `B = A₀⁻¹` (over `Λ`) is a left inverse of `A₀`. -/
theorem cubAK_gr_B_mul : cubAK_B * cubAK_A0 cubAK_Lau = 1 := by
  rw [cubAK_B, ← cubAK_A0_map (Int.castRingHom cubAK_Lau), ← Matrix.map_mul,
    cubAK_A0_inv.2.2.1, Matrix.map_one _ (map_zero _) (map_one _)]

/-- **Geometric expansion.** `[z^k] 𝒢 = (-A₀⁻¹ 𝒜₁)^k A₀⁻¹`. -/
theorem cubAK_G_coeff (k : ℕ) :
    cubAK_G.map (PowerSeries.coeff k) = (-(cubAK_B * cubAK_A1)) ^ k * cubAK_B := by
  exact cubAK_coeff_inv_geom _ _ _ cubAK_gr_B_mul cubAK_G
    (by rw [← cubAK_symbol_eq]; exact cubAK_symbol_inv.2.1) k

/-! ### The light cone -/

/-- A Laurent polynomial `f` lies in the cone of radius `k` if every monomial `X^r` occurring in
`f` has `‖r‖₁ = ∑ |r_i| ≤ k`. -/
def cubAK_gr_cone (k : ℕ) (f : cubAK_Lau) : Prop :=
  ∀ r ∈ f.coeff.support, ∑ i, |r i| ≤ (k : ℤ)

/-- The zero polynomial lies in every cone. -/
theorem cubAK_gr_cone_zero (k : ℕ) : cubAK_gr_cone k 0 := by
  intro r hr
  simp at hr

/-- The cone of radius `k` is closed under addition. -/
theorem cubAK_gr_cone_add {k : ℕ} {f g : cubAK_Lau} (hf : cubAK_gr_cone k f)
    (hg : cubAK_gr_cone k g) : cubAK_gr_cone k (f + g) := by
  intro r hr
  rw [AddMonoidAlgebra.coeff_add] at hr
  rcases Finset.mem_union.1 (Finsupp.support_add hr) with h | h
  · exact hf r h
  · exact hg r h

/-- The cone of radius `k` is closed under negation. -/
theorem cubAK_gr_cone_neg {k : ℕ} {f : cubAK_Lau} (hf : cubAK_gr_cone k f) :
    cubAK_gr_cone k (-f) := by
  intro r hr
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.support_neg] at hr
  exact hf r hr

/-- The cone of radius `k` is closed under finite sums. -/
theorem cubAK_gr_cone_sum {k : ℕ} {ι : Type*} (s : Finset ι) (f : ι → cubAK_Lau)
    (hf : ∀ i ∈ s, cubAK_gr_cone k (f i)) : cubAK_gr_cone k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cubAK_gr_cone_zero k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact cubAK_gr_cone_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Radii add under multiplication, by the triangle inequality `‖x + y‖₁ ≤ ‖x‖₁ + ‖y‖₁`. -/
theorem cubAK_gr_cone_mul {a b : ℕ} {f g : cubAK_Lau} (hf : cubAK_gr_cone a f)
    (hg : cubAK_gr_cone b g) : cubAK_gr_cone (a + b) (f * g) := by
  classical
  intro r hr
  obtain ⟨x, hx, y, hy, rfl⟩ :=
    Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset f g hr)
  calc ∑ i, |(x + y) i| ≤ ∑ i, (|x i| + |y i|) :=
        Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)
    _ = ∑ i, |x i| + ∑ i, |y i| := Finset.sum_add_distrib
    _ ≤ (a : ℤ) + b := add_le_add (hf x hx) (hg y hy)
    _ = ((a + b : ℕ) : ℤ) := by push_cast; ring

/-- A single term `c X^r` with `‖r‖₁ ≤ k` lies in the cone of radius `k`. -/
theorem cubAK_gr_cone_single (k : ℕ) (r : Fin 3 → ℤ) (c : ℤ) (h : ∑ i, |r i| ≤ (k : ℤ)) :
    cubAK_gr_cone k (AddMonoidAlgebra.single r c) := by
  intro x hx
  rw [AddMonoidAlgebra.coeff_single] at hx
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hx)]
  exact h

/-- Integer constants lie in the cone of radius `0`. -/
theorem cubAK_gr_cone_intCast (c : ℤ) : cubAK_gr_cone 0 (c : cubAK_Lau) := by
  rw [AddMonoidAlgebra.intCast_def]
  exact cubAK_gr_cone_single 0 0 _ (by simp)

/-- The monomial `X_i` lies in the cone of radius `1`. -/
theorem cubAK_gr_cone_mono_unit (i : Fin 3) : cubAK_gr_cone 1 (cubAK_mono (cubAK_unit i)) :=
  cubAK_gr_cone_single 1 _ _
    (le_of_eq (by fin_cases i <;> simp [Fin.sum_univ_three, cubAK_unit]))

/-- The monomial `X_i⁻¹` lies in the cone of radius `1`. -/
theorem cubAK_gr_cone_mono_neg_unit (i : Fin 3) :
    cubAK_gr_cone 1 (cubAK_mono (-cubAK_unit i)) :=
  cubAK_gr_cone_single 1 _ _
    (le_of_eq (by fin_cases i <;> simp [Fin.sum_univ_three, cubAK_unit]))

/-- If all entries of `M` lie in the cone of radius `a` and all entries of `N` in the cone of
radius `b`, then all entries of `M N` lie in the cone of radius `a + b`. -/
theorem cubAK_gr_cone_matMul {a b : ℕ} {M N : Matrix (Fin 18) (Fin 18) cubAK_Lau}
    (hM : ∀ α β, cubAK_gr_cone a (M α β)) (hN : ∀ α β, cubAK_gr_cone b (N α β))
    (α β : Fin 18) : cubAK_gr_cone (a + b) ((M * N) α β) := by
  rw [Matrix.mul_apply]
  exact cubAK_gr_cone_sum _ _ fun γ _ ↦ cubAK_gr_cone_mul (hM α γ) (hN γ β)

/-- The entries of `B = A₀⁻¹` have displacement zero. -/
theorem cubAK_gr_cone_B (α β : Fin 18) : cubAK_gr_cone 0 (cubAK_B α β) := by
  rw [cubAK_B, Matrix.map_apply]
  exact cubAK_gr_cone_intCast _

/-- The entries of `𝒜₁` have displacement norm at most `1`. -/
theorem cubAK_gr_cone_A1 (α β : Fin 18) : cubAK_gr_cone 1 (cubAK_A1 α β) := by
  rw [cubAK_A1, Matrix.sum_apply]
  refine cubAK_gr_cone_sum _ _ fun i _ ↦ ?_
  rw [Matrix.sub_apply, sub_eq_add_neg, Matrix.single_apply, Matrix.single_apply]
  refine cubAK_gr_cone_add ?_ (cubAK_gr_cone_neg ?_)
  · split_ifs
    · exact cubAK_gr_cone_mono_unit i
    · exact cubAK_gr_cone_zero 1
  · split_ifs
    · exact cubAK_gr_cone_mono_neg_unit i
    · exact cubAK_gr_cone_zero 1

/-- The entries of `(-B 𝒜₁)^k` have displacement norm at most `k`. -/
theorem cubAK_gr_cone_pow (k : ℕ) (α β : Fin 18) :
    cubAK_gr_cone k (((-(cubAK_B * cubAK_A1)) ^ k) α β) := by
  induction k generalizing α β with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    · simpa using cubAK_gr_cone_intCast 1
    · exact cubAK_gr_cone_zero 0
  | succ k ih =>
    rw [pow_succ]
    refine cubAK_gr_cone_matMul ih (fun γ δ ↦ ?_) α β
    rw [Matrix.neg_apply]
    have := cubAK_gr_cone_matMul cubAK_gr_cone_B cubAK_gr_cone_A1 γ δ
    rw [zero_add] at this
    exact cubAK_gr_cone_neg this

/-- **Light cone** (equation `mod:eq-cone`): `g(r; k) = 0` if `‖r‖₁ > k`. -/
theorem cubAK_g_eq_zero (r : Fin 3 → ℤ) (k : ℕ) (h : (k : ℤ) < ∑ i, |r i|) :
    cubAK_g r k = 0 := by
  refine Matrix.ext fun α β ↦ ?_
  have hc := cubAK_gr_cone_matMul (cubAK_gr_cone_pow k) cubAK_gr_cone_B α β
  rw [add_zero, ← cubAK_G_coeff, Matrix.map_apply] at hc
  rw [Matrix.zero_apply, cubAK_g, Matrix.of_apply]
  by_contra hne
  exact absurd (hc r (Finsupp.mem_support_iff.2 hne)) (not_le.2 h)

end Ising3D
