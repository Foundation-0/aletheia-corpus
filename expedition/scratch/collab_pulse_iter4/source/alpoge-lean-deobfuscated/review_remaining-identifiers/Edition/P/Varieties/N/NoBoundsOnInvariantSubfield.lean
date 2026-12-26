/- Reading edition
Shows that derivations of a destabilizing subfoliation admit no uniform height and count
bounds over their constant field, using nonarchimedean determinant estimates and expansion
of derivations in a frame.
-/

import P.Varieties.I.ImportedAssumptionsAndReductions

open Matrix Set UniformBounds2 DerivationHeights.Frame2.J
namespace ProjectiveVarieties2.K
namespace InvariantSubfieldBounds
section
variable {L ι : Type} [Field L] {v : AbsoluteValue L ℝ}
theorem nonarch_sum_le_bound2 (hNonarch3 : IsNonarchimedean v) {s : Finset ι} {f : ι → L} {B : ℝ} (hBNonneg23 : 0 ≤ B) (h : ∀ i ∈ s, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B :=
  Finset.sum_induction f (fun x => v x ≤ B) (fun a b p q => (hNonarch3 a b).trans (max_le p q)) (by simpa using hBNonneg23) h
theorem abs_int_unit_eq_one (u : ℤˣ) : v ((u : ℤ) : L) = 1 := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp
variable [Fintype ι] [DecidableEq ι]
theorem det_le_prod_column_bounds (hNonarch3 : IsNonarchimedean v) {A : Matrix ι ι L} {t : ι → ℝ} (h : ∀ i j, v (A i j) ≤ t j) : v A.det ≤ ∏ j, t j := by
  rw [det_apply']
  refine nonarch_sum_le_bound2 hNonarch3 (Finset.prod_nonneg fun j _ => (v.nonneg _).trans (h j j)) fun σ _ => ?_
  rw [map_mul, abs_int_unit_eq_one, one_mul, map_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun j _ => h _ j
theorem maxMinor_square_eq_det (A : Matrix ι ι L) : norm2 v A = v A.det := by
  have : Nonempty (ι → ι) := ⟨id⟩
  refine le_antisymm (ciSup_le fun I => ?_) (le_ciSup (f := fun I : ι → ι => v (A.submatrix I id).det) (Finite.bddAbove_range _) id)
  by_cases h : Function.Injective I
  · exact ((congrArg v (det_permute (Equiv.ofBijective I (Finite.injective_iff_bijective.1 h)) A)).trans (by rw [map_mul, abs_int_unit_eq_one, one_mul])).le
  obtain ⟨a, b, e, n⟩ := Function.not_injective_iff.1 h
  rw [det_zero_of_row_eq n (funext fun j => by simp [e]), map_zero]
  exact v.nonneg _
end
theorem chain_of_normal (hDualDerivations : DualDerivationsAndJacobianChange) {k E : Type} [Field k] [CharZero k] [Field E] [Algebra k E] {r : ℕ} (hLowerPos : 0 < r) {Ω : IntermediateField k E} {y : Fin r → E}
    {D : Fin r → Derivation Ω E E} (f : TranscendenceBasisWithDualDerivations y D) (η : Derivation k E E) (h : ∀ a ∈ Ω, η a = 0) (a : E) : η a = ∑ j, η (y j) * D j a := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  let δ : Derivation Ω E E := .mk' ⟨η.toLinearMap.toAddHom, fun c x => by
    change η (c.1 * x) = c.1 * η x
    rw [η.leibniz, h c c.2, smul_zero, add_zero, smul_eq_mul]⟩ η.leibniz
  have e (x) : (δ - ∑ j, η (y j) • D j) x = η x - ∑ j, η (y j) * D j x := by
    rw [Derivation.sub_apply, ← Derivation.coeFnAddMonoidHom_apply (∑ j, η (y j) • D j), map_sum, Finset.sum_apply]
    rfl
  have := (hDualDerivations Ω E f.fg (Fin r) y f.tb).1.unique (⟨f.fg, f.tb, fun i j => by rw [Derivation.add_apply, e]; simp [f.dual]⟩ : TranscendenceBasisWithDualDerivations y fun i => D i + (δ - ∑ j, η (y j) • D j)) f
  rw [← sub_eq_zero, ← e, add_eq_left.1 (congrFun this ⟨0, hLowerPos⟩), Derivation.zero_apply]
end InvariantSubfieldBounds
open InvariantSubfieldBounds
theorem no_bounds_on_invariant_subfield : ImportedAssumptions → NoBoundsOnInvariantSubfield := by
  rintro o k E _ _ _ _ n z D₀ μ X f₀ - r η c ε Ω y D hLowerPos hFrame hAux f ⟨m, m0, l, b, γ, hγ, W⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have ch (i a) := chain_of_normal o.left_supplement_of_base hLowerPos f (η i) (fun a h => hAux a h i) a
  have hDetNe : map_log_jacobian_det η y ≠ 0 := fun h => by
    obtain ⟨w, hwNe, e⟩ := exists_vecMul_eq_zero_iff.2 h
    refine hwNe (funext (Fintype.linearIndependent_iff.1 hFrame.ind w (Derivation.ext fun a => ?_)))
    rw [← Derivation.coeFnAddMonoidHom_apply (∑ j, w j • η j), map_sum, Finset.sum_apply]
    change ∑ i, w i * η i a = 0
    simp only [ch _ a, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_mul, show ∑ i, w i * η i (y j) = 0 from congrFun e j, zero_mul]
  let e := algebraMap E (AlgebraicClosure E)
  have key (p) (u : Fin r → E) (t : Fin r → ℝ) (t0 : ∀ j, 0 ≤ t j) (h : ∀ i j, X.A.v p (X.ξ p i (e (u j))) ≤ t j) :
      X.A.v p (c p).det * X.A.v p (e (map_log_jacobian_det η y)) * X.A.v p (e (map_log_jacobian_det D u)) ≤ ∏ j, t j := by
    choose κ hκ hLattice14 using hFrame.lattice p
    have q : (of fun i j => η i (u j)) = (of fun i j => η i (y j)) * of fun i j => D i (u j) := Matrix.ext fun i j => ch i (u j)
    rw [mul_assoc, ← map_mul, ← map_mul, ← map_mul, map_log_jacobian_det, map_log_jacobian_det, ← det_mul, ← q, RingHom.map_det, ← det_mul]
    refine det_le_prod_column_bounds (X.A.hNonarch3 p) fun i j => le_of_eq_of_le (congrArg _ (hLattice14 i (u j)).symm) (nonarch_sum_le_bound2 (X.A.hNonarch3 p) (t0 j) fun s _ => ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_left ((X.A.v p).nonneg _) (hκ i s).2).trans (h s j)
  have mem (p a) : X.A.v p (e a) ≤ 1 ↔ a ∈ X.O p := by
    have := (X.germ p).val a 1
    rwa [map_one, map_one, map_one, ValuationSubring.valuation_le_one_iff] at this
  have hXiInt (p i a) (h : a ∈ X.O p) : X.A.v p (X.ξ p i (e a)) ≤ 1 := ((X.germ p).keep i _ ((X.germ p).sub a)).2 ((mem p a).2 h)
  have pos (p) : 0 < X.A.v p (c p).det * X.A.v p (e (map_log_jacobian_det η y)) := mul_pos ((X.A.v p).pos (hFrame.tensorPower2.1 p)) ((X.A.v p).pos ((map_ne_zero e).2 hDetNe))
  have hKey (p M g w) (u : Fin r → E) (t : ℝ) (h : (X.O p).valuation g ≤ (X.O p).valuation w * (X.O p).valuation (map_log_jacobian_det D u) ^ M)
      (q : X.A.v p (c p).det * X.A.v p (e (map_log_jacobian_det η y)) * X.A.v p (e (map_log_jacobian_det D u)) ≤ t) : X.A.v p (e g) * (X.A.v p (c p).det * X.A.v p (e (map_log_jacobian_det η y))) ^ M ≤ X.A.v p (e w) * t ^ M := by
    rw [← map_pow, ← map_mul, ← (X.germ p).val, map_mul, map_mul, map_pow, map_pow] at h
    refine (mul_le_mul_of_nonneg_right h (pow_pos (pos p) M).le).trans ?_
    rw [mul_assoc, ← mul_pow, mul_comm (X.A.v p (e (map_log_jacobian_det D u)))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (pos p).le ((X.A.v p).nonneg _)) q M) ((X.A.v p).nonneg _)
  have hProdLeOne (p) (u : Fin r → E) (h : ∀ j, u j ∈ X.O p) := (key p u (fun _ => 1) (fun _ => zero_le_one) fun i j => hXiInt p i _ (h j)).trans_eq Finset.prod_const_one
  have loc (M G) (g : AdaptedHeightBound D μ M (fun _ => 1) G) (g' : ∀ O (n : ℕ) (u : Fin n → E) i, IsValuationAdaptedBasis k O u i → ¬ BoundContext.Over Ω O → HasLogJacobianValuationBound D O M G (O.valuation (γ O))) (p) :
      X.A.v p (e G) * (X.A.v p (c p).det * X.A.v p (e (map_log_jacobian_det η y))) ^ M ≤ max 1 (X.A.v p (e (γ (X.O p)))) := by
    obtain ⟨u, i, D', s, huFrame, un, f', hξ, s1, s2⟩ := (X.germ p).frame
    by_cases hOver13 : BoundContext.Over Ω (X.O p)
    swap
    · obtain ⟨u', h, q⟩ := g' _ _ u i huFrame hOver13
      simpa using le_max_of_le_right (b := 1) (hKey p M G _ u' 1 q (hProdLeOne p u' h))
    have hO : IsDiscreteValuationRingOver Ω (X.O p) := ⟨(o.dvr_of_transcendence_center k E f₀.fg _ _ u i huFrame).1.1, hOver13⟩
    have hValPos : 0 < X.A.v p (e (u i)) := (X.A.v p).pos ((map_ne_zero e).2 un.1)
    have hValLtOne : X.A.v p (e (u i)) < 1 := not_le.1 fun h => un.2.1.not_ge (by simpa using ((X.germ p).val 1 (u i)).1 (by simpa using h))
    obtain h | ⟨u', i', hMem139, hCond16⟩ := o.valuation_div_eq_one_iff Ω E f.fg _ y D f _ hO
    · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (pos p) hValLtOne
      obtain ⟨u', h, q⟩ := h (u i ^ N)⁻¹
      have := hKey p 1 (u i ^ N)⁻¹ 1 u' 1 (by rwa [map_one]) (hProdLeOne p u' h)
      simp only [map_inv₀, map_pow, pow_one, map_one, mul_one, inv_mul_le_one₀ (pow_pos hValPos N)] at this
      exact (hN.not_ge this).elim
    have πs : X.A.v p (e (u i)) ≤ X.A.v p s := (pow_le_pow_iff_left₀ hValPos.le ((X.A.v p).nonneg s) (Nat.pos_iff_ne_zero.1 (le_max_right (μ (X.O p)) 1))).1
      ((pow_le_pow_of_le_one hValPos.le hValLtOne.le (Nat.sub_le _ _)).trans s2.ge)
    have := hKey p M (G * u i ^ (M - M ⌈/⌉ μ (X.O p))) 1 u' (X.A.v p s) (by rw [map_one]; exact ((o.hOrderBound9 Ω E f.fg _ y D f _ hO).2.1 u' i' _ _ _ hMem139 hCond16).1 (g _ hO _ un))
      ((key p u' (fun j => if j = i' then X.A.v p s else 1) (fun j => by split_ifs; exacts [(X.A.v p).nonneg s, zero_le_one]) fun a j => ?_).trans_eq (by simp))
    · rw [map_one, map_one, one_mul, map_mul, map_mul, map_pow, map_pow, mul_right_comm] at this
      exact le_max_of_le_left ((mul_le_iff_le_one_left (pow_pos hValPos _)).1 (this.trans (s1 M)))
    split_ifs with h
    swap
    · exact hXiInt p a _ ((o.dvr_of_transcendence_center Ω E f.fg _ _ u' i' hMem139).2.1 j)
    have w : u' i' / u i ∈ X.O p := by
      rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (un.2.2 _ hCond16.2.1) zero_le
    rw [h, ← div_mul_cancel₀ (u' i') un.1, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine ((X.A.hNonarch3 p) _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · refine (mul_le_of_le_one_left ((X.A.v p).nonneg _) ((mem p _).2 w)).trans ?_
      rw [hξ, f'.dual]
      split_ifs <;> simp
    exact (mul_le_of_le_one_right hValPos.le (hXiInt p a _ w)).trans πs
  have sl := hFrame.slope r 1 (by rw [transpose_one]; exact linearIndependent_rows_of_det_ne_zero (by simp)) (by simp)
  simp only [indexWeight, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, maxMinor_square_eq_det] at sl
  have hEpsMulPos : 0 < ε * r := mul_pos hFrame.pos (Nat.cast_pos.2 hLowerPos)
  obtain ⟨s, hs⟩ := exists_nat_gt ((∑ᶠ p, Real.log (max 1 (X.A.v p (e (γ (X.O p)))))) / (ε * r))
  obtain ⟨G, hGNe, g, g'⟩ := W s
  have x0 := mul_ne_zero hGNe (pow_ne_zero (m * (s + 1)) hDetNe)
  have pr := X.A.prod _ x0
  have fn := (((X.A.fin (G * map_log_jacobian_det η y ^ (m * (s + 1)))).union (X.A.fin (G * map_log_jacobian_det η y ^ (m * (s + 1)))⁻¹)).union hFrame.tensorPower2.2).union (finite_iUnion fun i => X.A.fin (b i))
  simp only [X.emb] at pr fn
  rw [finsum_eq_sum_of_support_subset _ (s := fn.toFinset) fun p h => ?_] at pr sl hs
  · have := Finset.sum_le_sum fun p (_ : p ∈ fn.toFinset) => show Real.log (X.A.v p (e (G * map_log_jacobian_det η y ^ (m * (s + 1))))) + (m * (s + 1) : ℕ) * Real.log (X.A.v p (c p).det) ≤ _ from
      le_of_eq_of_le (by
        rw [← Real.log_pow, ← Real.log_mul ((X.A.v p).ne_zero ((map_ne_zero e).2 x0)) (pow_ne_zero _ ((X.A.v p).ne_zero (hFrame.tensorPower2.1 p))), map_mul, map_mul, map_pow, map_pow, mul_pow]
        ring_nf) (Real.log_le_log (mul_pos ((X.A.v p).pos ((map_ne_zero e).2 hGNe)) (pow_pos (pos p) _)) (loc _ G g g' p))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, pr] at this
    rw [div_lt_iff₀ hEpsMulPos] at hs
    have : (s : ℝ) ≤ (m * (s + 1) : ℕ) := Nat.cast_le.2 ((Nat.le_succ s).trans (Nat.le_mul_of_pos_left _ m0))
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  all_goals refine fn.coe_toFinset.ge (by_contra fun q => h ?_)
  all_goals simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_lt, not_not, map_inv₀] at q
  all_goals beta_reduce
  all_goals first
    | rw [(hγ _).2 fun i => (mem p _).1 (q.2 i), map_one, map_one, max_self, Real.log_one]
    | rw [q.1.2.2, Real.log_one]
    | rw [le_antisymm q.1.1.1 ((inv_le_one₀ ((X.A.v p).pos ((map_ne_zero _).2 x0))).1 q.1.1.2), Real.log_one]
end ProjectiveVarieties2.K
