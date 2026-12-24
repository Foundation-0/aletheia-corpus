/- Reading edition
Develops linear algebra for rational subspaces, including denominator clearing, bounded
lattice generators, complexified spans, centralizers, derived subalgebras and countability
of commuting elements with cubic relation a³ = −a.
-/

import P.PureShimura.G.GaloisSpansAndRationalParts
import P.PureShimura.G.GaloisCorrespondenceAxiomsAndReductions
import P.PureShimura.K.KillingProjectionsAndAnalyticLines

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound.PeriodDomainPowers
open PureShimura2 PureShimura2.L PureShimura2.normProduct.RealRootApproximation Matrix Submodule Set
open PureShimura2.LT.A (ratVecToComplex)
variable {n m d : ℕ} {U : RationalSubspace n} {x : Vec2 n ℚ}

theorem trace_zero_on_real_span {K : Type} [Field K] {S : Set (Vec2 n K)} {l x : Vec2 n K} (h : ∀ s ∈ S, s ⬝ᵥ l = 0) (k : x ∈ span K S) : x ⬝ᵥ l = 0 :=
  span_le (p := LinearMap.ker ((dotProductBilin K K).flip l)).2 h k
theorem mem_of_forall_dotProduct_eq_zero (h : ∀ l, (∀ u ∈ U, u ⬝ᵥ l = 0) → x ⬝ᵥ l = 0) : x ∈ U := by_contra fun q => by
  obtain ⟨f, f1, f2⟩ := exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (h _ fun y q => (e y).trans (f2.le (mem_map_of_mem q))))
theorem dot_product_rat_cast (a b : Vec2 n ℚ) : ratVecToComplex a ⬝ᵥ ratVecToComplex b = (a ⬝ᵥ b : ℚ) := ((Rat.castHom ℂ).map_dotProduct a b).symm
theorem exists_common_denominator9 {ι : Type} [Finite ι] (q : ι → ℚ) : ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ a : ℤ, d * q i = a := by
  have := Fintype.ofFinite ι
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).pos, fun i => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  exact ⟨c * (q i).num, by rw [e]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm]⟩
theorem le_span_of_integral_closure {S : Set (Vec2 n ℚ)} (h : ∀ x ∈ U, (∀ i, (x i).den = 1) → x ∈ AddSubgroup.closure S) : U ≤ span ℚ S := fun x k => by
  obtain ⟨d, o, e⟩ := exists_common_denominator9 x
  exact (smul_mem_iff _ (Nat.cast_ne_zero.2 o.ne' : (d : ℚ) ≠ 0)).1 ((AddSubgroup.closure_le (span ℚ S).toAddSubgroup).2 subset_span
    (h _ (U.smul_mem _ k) fun i => (e i).elim fun a r => (congrArg Rat.den r).trans (Rat.den_intCast a)))
theorem mem_iff_forall_dotProduct_eq_zero {S T : Set (Vec2 n ℂ)} (s : S ⊆ degreeBlock U) (h : degreeBlock U ≤ span ℂ S) (t : ∀ l ∈ T, ∀ s ∈ S, s ⬝ᵥ l = 0)
    (k : ∀ l, (∀ s ∈ S, s ⬝ᵥ l = 0) → l ∈ span ℂ T) (x) : x ∈ U ↔ ∀ l ∈ T, l ⬝ᵥ ratVecToComplex x = 0 :=
  ⟨fun a l b => (dotProduct_comm ..).trans (trace_zero_on_real_span (t l b) (h (cast_mem_complexSpan_iff.2 a))), fun a => mem_of_forall_dotProduct_eq_zero fun l b => Rat.cast_eq_zero (α := ℂ).1 (by
    rw [← dot_product_rat_cast, dotProduct_comm]
    exact trace_zero_on_real_span a (k _ fun y c => trace_zero_on_real_span (by rintro _ ⟨u, p, rfl⟩; exact (dot_product_rat_cast u l).trans (Rat.cast_eq_zero.2 (b u p))) (s c)))⟩
theorem complexify_le_span {S : Set (Vec2 n ℚ)} (h : U ≤ span ℚ S) : degreeBlock U ≤ span ℂ (ratVecToComplex '' S) := degreeBlock_le_iff2.2 fun u a => by
  replace a := h a
  induction a using span_induction with
  | mem x a => exact subset_span ⟨x, a, rfl⟩
  | zero => exact (show 0 = ratVecToComplex 0 from funext fun _ => Rat.cast_zero.symm) ▸ zero_mem _
  | add x y _ _ a b => exact (show ratVecToComplex x + ratVecToComplex y = ratVecToComplex (x + y) from funext fun _ => (Rat.cast_add ..).symm) ▸ add_mem a b
  | smul c x _ a => exact (show (c : ℂ) • ratVecToComplex x = ratVecToComplex (c • x) from funext fun _ => (Rat.cast_mul ..).symm) ▸ smul_mem _ _ a
theorem sub_mul_poly_eq_zero_of_cube_eq_neg {A : Type} [Ring A] {a b : A} (p : a ^ 3 = -a) (q : b ^ 3 = -b) (c : Commute a b) :
    (a - b) * (((a - b) ^ 2 + 1) * ((a - b) ^ 2 + (1 + 1) ^ 2)) = 0 := by
  let := Subring.closureCommRingOfComm (s := {a, b}) (by rintro _ (rfl | rfl) _ (rfl | rfl) - ; exacts [.refl _, c, c.symm, .refl _])
  have e : ∀ x y : Subring.closure {a, b}, x ^ 3 = -x → y ^ 3 = -y → (x - y) * (((x - y) ^ 2 + 1) * ((x - y) ^ 2 + (1 + 1) ^ 2)) = 0 :=
    fun x y p q => by linear_combination (x ^ 2 - 5 * x * y + 10 * y ^ 2 + 4) * p - (y ^ 2 - 5 * x * y + 10 * x ^ 2 + 4) * q
  exact congrArg Subtype.val (e ⟨a, Subring.subset_closure (.inl rfl)⟩ ⟨b, Subring.subset_closure (.inr rfl)⟩ (Subtype.ext p) (Subtype.ext q))
theorem countable_of_commuting_cube_eq_neg {T : Set (SquareMatrix n ℂ)} (h : ∀ a ∈ T, a ^ 3 = -a) (c : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a) : T.Countable := by
  have : SecondCountableTopology (SquareMatrix n ℂ) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  have o : ∀ a, IsOpen {b : SquareMatrix n ℂ | (((b - a) ^ 2 + 1) * ((b - a) ^ 2 + (1 + 1) ^ 2)).det ≠ 0} := fun a =>
    isOpen_ne.preimage (Continuous.matrix_det (A := fun b : SquareMatrix n ℂ => ((b - a) ^ 2 + 1) * ((b - a) ^ 2 + (1 + 1) ^ 2)) (by fun_prop))
  suffices DiscreteTopology T from countable_coe_iff.1 ((TopologicalSpace.separableSpace_iff_countable (α := T)).1 inferInstance)
  refine discreteTopology_iff_isOpen_singleton.2 fun a => isOpen_induced_iff.2 ⟨_, o a.1, Set.ext fun b => ⟨fun k => ?_, ?_⟩⟩
  · exact Subtype.ext (sub_eq_zero.1 (((isUnit_iff_isUnit_det _).2 (Ne.isUnit k)).mul_left_eq_zero.1 (sub_mul_poly_eq_zero_of_cube_eq_neg (h _ b.2) (h _ a.2) (c _ b.2 _ a.2))))
  · rintro rfl
    rw [mem_preimage, mem_setOf_eq, sub_self, zero_pow two_ne_zero, zero_add, zero_add, one_mul, det_pow, ← two_smul ℂ, det_smul, det_one]
    simp
theorem hParamBound2 (o : 0 < d) (Λ : Submodule ℤ (Fin m → ℤ)) (h : ∀ i, Pi.single i (d : ℤ) ∈ Λ) :
    ∃ t : Fin m → Fin m → ℤ, (∀ i j, |t i j| ≤ d) ∧ span ℤ (range t) = Λ := by
  induction m with
  | zero => exact ⟨0, (·.elim0), Subsingleton.elim _ _⟩
  | succ m ih =>
    obtain ⟨ι, i0, hSucc⟩ : ∃ ι : (Fin m → ℤ) →ₗ[ℤ] Fin (m + 1) → ℤ, (∀ x, ι x 0 = 0) ∧ ∀ x j, ι x j.succ = x j :=
      ⟨.pi (Fin.cases 0 .proj), fun _ => rfl, fun _ _ => rfl⟩
    have s : ∀ i, Pi.single i (d : ℤ) ∈ Λ.comap ι := fun i => by
      rw [mem_comap]
      convert h i.succ using 1
      ext j
      cases j using Fin.cases <;> simp [i0, hSucc, Pi.single_apply, (Fin.succ_ne_zero i).symm]
    obtain ⟨t, a, e⟩ := ih _ s
    obtain ⟨g, k⟩ := IsPrincipalIdealRing.principal (Λ.map (LinearMap.proj 0))
    obtain ⟨b, p, rfl⟩ := k.ge (mem_span_singleton_self g)
    have k' : ∀ x ∈ Λ, b 0 ∣ x 0 := fun x q => Ideal.mem_span_singleton.1 (k.le (mem_map_of_mem q))
    obtain ⟨v, p', v0, v1⟩ : ∃ v ∈ Λ, v 0 = b 0 ∧ ∀ j : Fin m, v j.succ = b j.succ % d :=
      ⟨_, sub_mem p (mem_comap.1 (sum_mem (t := Finset.univ) fun j _ => smul_mem _ (b j.succ / d) (s j))), by rw [Pi.sub_apply, i0, sub_zero],
        fun j => by rw [Pi.sub_apply, hSucc]; simp [Pi.single_apply, Int.emod_def, mul_comm]⟩
    refine ⟨Fin.cons v (ι ∘ t), fun i j => ?_, ?_⟩
    · cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply, v0, v1, i0, hSucc]
      exacts [Int.le_of_dvd (Int.natCast_pos.2 o) ((abs_dvd _ _).2 (k' _ (h 0))),
        (abs_of_nonneg (Int.emod_nonneg _ (by omega))).trans_le (Int.emod_lt_of_pos _ (by omega)).le, d.cast_nonneg, a _ _]
    rw [Fin.range_cons, span_insert, range_comp, span_image, e]
    refine (sup_le ((span_singleton_le_iff_mem _ _).2 p') (map_comap_le _ _)).antisymm fun x q => ?_
    obtain ⟨c, r⟩ := k' x q
    have z : ι (fun j => (x - c • v) j.succ) = x - c • v := funext (Fin.cases (by simp [i0, r, v0, mul_comm]) (hSucc _))
    rw [← add_sub_cancel (c • v) x]
    exact add_mem_sup (smul_mem _ c (mem_span_singleton_self _)) ⟨_, mem_comap.2 (z.symm ▸ sub_mem q (smul_mem _ c p')), z⟩
theorem exists_bounded_basis_of_denominators {V : Type} [AddCommGroup V] [Module ℚ V] {S : Set V} {u : Fin m → V} (i : LinearIndependent ℚ u) (s : ∀ k, u k ∈ span ℤ S)
    (o : 0 < d) (h : ∀ x ∈ S, ∃ q : Fin m → ℚ, ∑ k, q k • u k = x ∧ ∀ k, ∃ a : ℤ, d * q k = a) : ∃ t : Fin m → Fin m → ℤ, (∀ j k, |t j k| ≤ d) ∧
      (LinearIndependent ℤ fun j => ∑ k, (t j k * (d : ℚ)⁻¹) • u k) ∧ span ℤ (range fun j => ∑ k, (t j k * (d : ℚ)⁻¹) • u k) = span ℤ S := by
  have d0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 o.ne'
  let ψ := Fintype.linearCombination ℤ fun k => (d : ℚ)⁻¹ • u k
  have e : ∀ a, ψ a = ∑ k, (a k * (d : ℚ)⁻¹) • u k := fun a => by
    simp only [ψ, Fintype.linearCombination_apply, mul_smul, Int.cast_smul_eq_zsmul]
  obtain ⟨t, a, k⟩ := hParamBound2 o ((span ℤ S).comap ψ) fun k => by
    rw [mem_comap, Fintype.linearCombination_apply_single, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, smul_inv_smul₀ d0]; exact s k
  have r : span ℤ (range fun j => ∑ k, (t j k * (d : ℚ)⁻¹) • u k) = span ℤ S := by
    simp only [← e]
    rw [range_comp' ψ, span_image, k]
    refine map_comap_eq_self (span_le.2 fun x p => ?_)
    obtain ⟨q, rfl, c⟩ := h x p
    choose c w using c
    exact ⟨c, by simp only [e, ← w, mul_comm (d : ℚ), mul_inv_cancel_right₀ d0]⟩
  refine ⟨t, a, .restrict_scalars' ℤ (K := ℚ) (linearIndependent_iff_card_le_finrank_span.2 ((finrank_span_eq_card i).ge.trans ?_)), r⟩
  have := FiniteDimensional.span_of_finite ℚ (finite_range fun j => ∑ k, (t j k * (d : ℚ)⁻¹) • u k)
  exact finrank_mono (span_le.2 (forall_mem_range.2 fun k => span_le_restrictScalars ℤ ℚ _ (r.ge (s k))))
theorem basis_of_independent_span {V : Type} [AddCommGroup V] {Λ : Submodule ℤ V} {v : Fin m → V} (i : LinearIndependent ℤ v) (e : span ℤ (range v) = Λ) :
    ∃ b : Module.Basis (Fin m) ℤ Λ, ∀ j, (b j).1 = v j := e ▸ ⟨.span i, fun j => by simp⟩
theorem weightedColumnBlocks {σ : Type} [Fintype σ] {S : Set (σ → ℂ)} {Z : Set ℂ} (f : Z.Finite) (h : ∀ x ∈ S, ∀ i, x i ∈ Z) : ∃ m ≤ Z.ncard ^ Fintype.card σ,
    ∃ u : Fin m → σ → ℂ, (∀ k, u k ∈ S) ∧ LinearIndependent ℚ u ∧ ∀ x ∈ S, ∃ q : Fin m → ℚ, ∑ k, q k • u k = x := by
  classical
  have := FiniteDimensional.span_of_finite ℚ ((Set.Finite.pi' fun _ : σ => f).subset h)
  obtain ⟨u, a, b, c⟩ := exists_fun_fin_finrank_span_eq ℚ S
  refine ⟨_, ?_, u, a, c, fun x p => (mem_span_range_iff_exists_fun ℚ).1 (b.ge (subset_span p))⟩
  simpa [ncard_eq_toFinset_card Z f] using Finset.card_le_card_of_injOn (s := Finset.univ) (t := Fintype.piFinset fun _ : σ => f.toFinset) u
    (fun k _ => Fintype.mem_piFinset.2 fun i => f.mem_toFinset.2 (h _ (a k) i)) c.injective.injOn
theorem modularAction {σ : Type} (u : Fin m → σ → ℂ) (q : Fin m → ℚ) : (of u)ᵀ *ᵥ ratVecToComplex q = ∑ k, q k • u k :=
  funext fun i => by simp [mulVec, dotProduct, ratVecToComplex, Rat.smul_def, mul_comm]
theorem factorial_mul_rat_int {q : ℚ} (h : q.den ≤ d ∧ |q.num| ≤ d) : ∃ a : ℤ, d.factorial * q = a ∧ |a| ≤ (d.factorial * d : ℕ) := by
  obtain ⟨c, e⟩ := Nat.dvd_factorial q.pos h.1
  refine ⟨c * q.num, by rw [e]; push_cast; rw [mul_right_comm, Rat.den_mul_eq_num, mul_comm], ?_⟩
  rw [abs_mul, Nat.abs_cast, Nat.cast_mul]
  exact mul_le_mul (Int.ofNat_le.2 (Nat.le_of_dvd d.factorial_pos ⟨_, e.trans (mul_comm ..)⟩)) h.2 (abs_nonneg _) (Nat.cast_nonneg _)
theorem row_spans_of_bounded_denominators {P : Vec2 n ℚ → Prop} (h : U ≤ span ℚ {x ∈ U | P x}) (o : 0 < d) (k : ∀ x, P x → ∀ i, ∃ a : ℤ, d * x i = a ∧ |a| ≤ m) : LinearGroup.SpannedByBounded U m :=
  h.trans (span_le.2 fun x p => by
    choose a e b using k x p.2
    exact (smul_mem_iff _ (Nat.cast_ne_zero.2 o.ne' : (d : ℚ) ≠ 0)).1 (subset_span ⟨U.smul_mem _ p.1, a, funext e, b⟩))
theorem exists_spanning_family {W : Submodule ℂ (Vec2 n ℂ)} {P : Vec2 n ℂ → Prop} (h : W ≤ span ℂ {x ∈ W | P x}) :
    ∃ m ≤ n, ∃ u : Fin m → Vec2 n ℂ, (∀ k, P (u k)) ∧ ∀ x, (∃ s : Fin m → ℂ, ∑ k, s k • u k = x) ↔ x ∈ W := by
  obtain ⟨u, a, b, -⟩ := exists_fun_fin_finrank_span_eq ℂ {x ∈ W | P x}
  exact ⟨_, (finrank_le _).trans_eq (Module.finrank_fin_fun ℂ), u, fun k => (a k).2, fun x => by
    rw [← mem_span_range_iff_exists_fun, b, ← h.antisymm (span_le.2 fun _ => And.left)]⟩
theorem hom_isSaturated {X : ℕ} (h : LinearGroup.SpannedByBounded U X) : ∃ (m : ℕ) (φ : Matrix (Fin n) (Fin m) ℤ), φ.rank = m ∧ (∀ i j, |φ i j| ≤ (n * X : ℕ)) ∧
    ∀ x, matrixCentralizer x ∈ U ↔ ∃ y, x = φ *ᵥ y := by
  obtain ⟨u, u1, hSpanEq, hLinIndep⟩ := exists_fun_fin_finrank_span_eq ℚ {x ∈ U | ∃ a, x = matrixCentralizer a ∧ ∀ i, |a i| ≤ X}
  have l := (finrank_le (span ℚ {x ∈ U | ∃ a, x = matrixCentralizer a ∧ ∀ i, |a i| ≤ X})).trans_eq (Module.finrank_fin_fun ℚ)
  generalize Module.finrank ℚ (span ℚ {x ∈ U | ∃ a, x = matrixCentralizer a ∧ ∀ i, |a i| ≤ X}) = m at u u1 hSpanEq hLinIndep l
  obtain ⟨c, hc⟩ : ∃ c : Vec2 n ℤ →ₗ[ℤ] Vec2 n ℚ, ∀ x, c x = matrixCentralizer x := ⟨(Int.castAddHom ℚ).toIntLinearMap.compLeft _, fun _ => rfl⟩
  have ci : Function.Injective c := fun _ _ e => funext fun i => Int.cast_injective (α := ℚ) (congrFun ((hc _).symm.trans (e.trans (hc _))) i)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Submodule ℤ (Vec2 n ℤ), ∀ x, x ∈ Λ ↔ matrixCentralizer x ∈ U := ⟨(U.restrictScalars ℤ).comap c, fun x => hc x ▸ Iff.rfl⟩
  obtain ⟨S, e⟩ := (IsNoetherian.noetherian Λ).map c
  have : ∀ x : S, ∃ q : Fin m → ℚ, ∑ k, q k • u k = x := fun x => by
    obtain ⟨z, p, r⟩ := e.le (subset_span x.2)
    rw [← r, hc]
    exact (mem_span_range_iff_exists_fun ℚ).1 (hSpanEq.ge (h ((hΛ z).1 p)))
  choose q hq using this
  obtain ⟨d, o, w⟩ := exists_common_denominator9 fun p : S × Fin m => q p.1 p.2
  obtain ⟨t, a, i, r⟩ := exists_bounded_basis_of_denominators (S := S) hLinIndep (fun k => let ⟨p, z, y, _⟩ := u1 k; e.ge ⟨z, (hΛ z).2 (y ▸ p), (hc z).trans y.symm⟩) o
    fun x p => ⟨_, hq ⟨x, p⟩, fun k => w (⟨x, p⟩, k)⟩
  have : ∀ j, ∃ b, c b = ∑ k, (t j k * (d : ℚ)⁻¹) • u k := fun j => ((r.trans e).le (subset_span ⟨j, rfl⟩)).imp fun _ => And.right
  choose b hb using this
  rw [← show c ∘ b = _ from funext hb] at i r
  rw [range_comp, span_image, e] at r
  have g : LinearMap.range (of b)ᵀ.mulVecLin = span ℤ (range b) := range_mulVecLin _
  refine ⟨m, (of b)ᵀ, by rw [rank, g, finrank_span_eq_card (.of_comp c i), Fintype.card_fin], fun i j => ?_, fun x => by
    rw [← hΛ, ← map_injective_of_injective ci r, ← g]; exact exists_congr fun _ => eq_comm⟩
  have : |(b j i : ℚ)| ≤ m * X := by
    rw [show (b j i : ℚ) = _ from congrFun ((hc _).symm.trans (hb j)) i, Finset.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (X : ℚ) fun k _ => ?_).trans_eq (by simp))
    obtain ⟨-, z, y, v⟩ := u1 k
    rw [y, Pi.smul_apply, smul_eq_mul, abs_mul, abs_mul, abs_inv, Nat.abs_cast]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mul_inv_le_one_of_le₀ (by exact_mod_cast a j k) d.cast_nonneg)).trans
      (by rw [matrixCentralizer]; exact_mod_cast v i)
  exact le_trans (b := ((m * X : ℕ) : ℤ)) (by rw [transpose_apply, of_apply]; exact_mod_cast this) (Int.ofNat_le.2 (Nat.mul_le_mul_right X l))

variable {D : Datum2} {U : RationalSubspace D.n} {S : Set (Vec2 D.n ℚ)} {y : Vec2 D.n ℝ}
theorem mem_centralizer_iff_orthogonal (s : S ⊆ U) (h : U ≤ span ℚ S) (z) : z ∈ D.lieCenter U ↔ ∀ l ∈ {l | ∃ x ∈ S, ∃ i, l = ad D.L ℚ x i}, l ⬝ᵥ z = 0 :=
  mem_centralizer_iff2.trans ⟨by rintro a _ ⟨x, p, i, rfl⟩; exact congrFun (a x (s p)) i, fun a x p => by
    rw [ad_mul_vec_antisymm, neg_eq_zero]
    exact span_le (p := LinearMap.ker (ad D.L ℚ z).mulVecLin).2 (fun x p => (ad_mul_vec_antisymm z x).trans (neg_eq_zero.2
      (funext fun i => a _ ⟨x, p, i, rfl⟩))) (h p)⟩
theorem derived_le_of_brackets {W : RationalSubspace D.n} (h : U ≤ span ℚ S) (k : ∀ x ∈ S, ∀ z ∈ S, ad D.L ℚ x *ᵥ z ∈ W) : D.shiftDerivation U ≤ W := span_le.2 (by
  rintro _ ⟨u, a, w, b, rfl⟩
  refine span_le (p := W.comap (ad D.L ℚ u).mulVecLin).2 (fun z p => ?_) (h b)
  exact (congrArg (· ∈ W) (ad_mul_vec_antisymm u z)).mpr (neg_mem (span_le (p := W.comap (ad D.L ℚ z).mulVecLin).2 (k z p) (h a))))
theorem partner_cut_out_by_forms (h : D.IsSpecialPoint y) : ∃ W : RationalSubspace D.n, (∀ l, l ∈ W ↔ permutationTags y ⬝ᵥ ratVecToComplex l = 0) ∧ ∀ x, x ∈ D.partner y ↔ ∀ l ∈ W, l ⬝ᵥ x = 0 := by
  have a : span ℚ (range fun φ : ℝ →ₗ[ℚ] ℚ => φ ∘ y) ≤ D.partner y := span_le.2 (forall_mem_range.2 (mem_real_span_iff_rho_add_central.1 (admissible_minimal_subspace h.1).2.2))
  have b : D.partner y ≤ _ := sInf_le ⟨fun u p w q => (congrArg (· ∈ _) (span_eq_bot.1 h.2 _ ⟨u, a p, w, a q, rfl⟩)).mpr (zero_mem _),
    mem_real_span_iff_rho_add_central.2 fun φ => subset_span ⟨φ, rfl⟩⟩
  obtain ⟨W, e⟩ : ∃ W : RationalSubspace D.n, ∀ l, l ∈ W ↔ ∀ φ : ℝ →ₗ[ℚ] ℚ, (φ ∘ y) ⬝ᵥ l = 0 :=
    ⟨⨅ φ : ℝ →ₗ[ℚ] ℚ, LinearMap.ker (dotProductBilin ℚ ℚ (φ ∘ y)), fun l => mem_iInf _⟩
  refine ⟨W, fun l => ?_, fun x => ⟨fun p l q => (dotProduct_comm ..).trans (trace_zero_on_real_span (forall_mem_range.2 ((e l).1 q)) (b p)),
    fun p => a (mem_of_forall_dotProduct_eq_zero fun l q => (dotProduct_comm ..).trans (p l ((e l).2 fun φ => q _ (subset_span ⟨φ, rfl⟩))))⟩⟩
  rw [e, show permutationTags y ⬝ᵥ ratVecToComplex l = (∑ i, l i • y i : ℝ) by simp [permutationTags, ratVecToComplex, dotProduct, mul_comm, Rat.smul_def], Complex.ofReal_eq_zero,
    ← Module.forall_dual_apply_eq_zero_iff ℚ]
  simp only [map_sum, map_smul, dotProduct, Function.comp_apply, smul_eq_mul, mul_comm]
theorem ResidueVector (h : y ∈ D.X) : ad D.L ℂ (permutationTags y) ^ 3 = -ad D.L ℂ (permutationTags y) := by
  have := congrArg Complex.ofRealHom.mapMatrix (connectedComponentIn_subset _ _ h).1
  rw [map_pow, map_neg] at this
  rwa [ad_complexify]
theorem countable_cubic_commutants (D : Datum2) : {a : SquareMatrix D.n ℂ | a ^ 3 = -a ∧ ∀ x, a * ad D.L ℂ x = ad D.L ℂ x * a}.Countable := countable_of_commuting_cube_eq_neg (fun _ => And.left) fun a p b q => by
  have k : ∀ {a : SquareMatrix D.n ℂ}, (∀ x, a * ad D.L ℂ x = ad D.L ℂ x * a) → ∀ x, ad D.L ℂ (a *ᵥ x) = a * ad D.L ℂ x := fun p x => ext_iff_mulVec.2 fun z => by
    rw [ad_mul_vec_antisymm, mulVec_mulVec, ← p, ← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_antisymm x, mulVec_neg]
  refine ext_iff_mulVec.2 fun x => ad_injective D.mem ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, k p.2, k q.2 (a *ᵥ x), q.2, k p.2, k q.2, q.2, mul_assoc]
theorem countable_torus_elements (h : U ≤ D.lieCenter U) : {x ∈ degreeBlock U | ad D.L ℂ x ^ 3 = -ad D.L ℂ x}.Countable :=
  countable_of_injective_of_countable_image (ad_injective D.mem).injOn (countable_of_commuting_cube_eq_neg (forall_mem_image.2 fun _ => And.right) (by
    rintro _ ⟨x, p, rfl⟩ _ ⟨z, q, rfl⟩
    rw [← sub_eq_zero, ← ad_bracket_eq_commutator, show ad D.L ℂ x *ᵥ z = 0 from bracket_mem_of_complexSpan (V := ⊥) (fun u d w e => by
      rw [← LT.A.rat_cast_ad_mulVec, mem_centralizer_iff2.1 (h e) u d]; exact funext fun _ => Rat.cast_zero) p.1 q.1, ad_zero]))
theorem defectIdeal (h : ∀ x, ∀ z ∈ U, ad D.L ℚ x *ᵥ z ∈ U) : ∃ a : SquareMatrix D.n ℂ, (a ^ 3 = -a ∧ ∀ x, a * ad D.L ℂ x = ad D.L ℂ x * a) ∧
    (∀ j, a.col j ∈ degreeBlock U) ∧ degreeBlock U ≤ span ℂ (range a.col) := by
  have o : D.TorsionMatrixCompatibility U D.y₀ := ⟨mem_connectedComponentIn D.mem, fun x _ => h x, fun x p => mem_real_span_iff_rho_add_central.2 fun φ => functional_comp_ad_mulVec (L := D.L) φ _ x ▸ h _ x p⟩
  have nd : ∀ w ∈ U, (∀ x ∈ U, w ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0) → w = 0 := fun w a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (killing_nondegenerate_on_real_span o _ (cast_mem_realSpan a) (killing_orthogonal_extends_to_real_span k)) j)
  choose b b1 b2 using fun i => exists_killing_orthogonal_projection U nd (Pi.single i 1)
  have k : ∀ z, (of b)ᵀ *ᵥ z ∈ U ∧ ∀ x ∈ U, (z - (of b)ᵀ *ᵥ z) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0 := fun z => by
    rw [show (of b)ᵀ *ᵥ z = ∑ i, z i • b i from funext fun j => by simp [mulVec, dotProduct, mul_comm]]
    refine ⟨sum_mem fun i _ => U.smul_mem _ (b1 i), fun x a => ?_⟩
    rw [congrArg (· - _) (pi_eq_sum_univ' z), ← Finset.sum_sub_distrib, sum_dotProduct]
    exact Finset.sum_eq_zero fun i _ => by rw [← smul_sub, smul_dotProduct, b2 i x a, smul_zero]
  have f : ∀ x ∈ U, (of b)ᵀ *ᵥ x = x := fun x m => (sub_eq_zero.1 (nd _ (sub_mem m (k x).1) (k x).2)).symm
  have i := congrArg (Rat.castHom ℂ).mapMatrix (ext_iff_mulVec.2 fun z => (mulVec_mulVec ..).symm.trans (f _ (k z).1))
  have c : ∀ x, (of b)ᵀ * ad D.L ℚ x = ad D.L ℚ x * (of b)ᵀ := fun x => ext_iff_mulVec.2 fun z => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    refine sub_eq_zero.1 (nd _ (sub_mem (k _).1 (h _ _ (k z).1)) fun u m => ?_)
    rw [← sub_sub_sub_cancel_left _ _ (ad D.L ℚ x *ᵥ z), sub_dotProduct, (k _).2 u m, ← mulVec_sub, killing_ad_mulVec_left, (k z).2 _ (h _ u m), neg_zero, sub_zero]
  rw [map_mul] at i
  refine ⟨Complex.I • (Rat.castHom ℂ).mapMatrix (of b)ᵀ, ⟨by rw [smul_pow, Complex.I_pow_three, pow_three, i, i, neg_smul], fun x => ?_⟩,
    fun j => smul_mem _ _ (cast_mem_complexSpan_iff.2 (b1 j)), (range_mulVecLin _).subst (motive := (degreeBlock U ≤ ·)) (degreeBlock_le_iff2.2 fun u m => ⟨Complex.I⁻¹ • ratVecToComplex u, ?_⟩)⟩
  · rw [pi_eq_sum_univ' x, ad_sum]
    refine Commute.smul_left (Commute.sum_right _ _ _ fun j _ => ?_) _
    rw [ad_smul]
    refine Commute.smul_right ?_ _
    convert Commute.map (c (Pi.single j 1)) (Rat.castHom ℂ).mapMatrix
    ext
    simp [ad, Pi.single_apply]
  · rw [mulVecLin_apply, smul_mulVec, mulVec_smul, smul_inv_smul₀ Complex.I_ne_zero]
    exact (funext fun j => ((Rat.castHom ℂ).map_mulVec _ u j).symm).trans (congrArg ratVecToComplex (f u m))
theorem rankStructure {T : Set (Vec2 D.n ℂ)} (t : ∀ x, x ∈ U ↔ ∀ l ∈ T, l ⬝ᵥ ratVecToComplex x = 0) (s : S ⊆ U) (h : U ≤ span ℚ S) (i z) :
    of (Sum.elim (fun l : T => l.1) fun x : S => ratVecToComplex (killingMatrix2 D.L ℚ *ᵥ x)) *ᵥ ratVecToComplex z = Sum.elim (fun _ => 0) (fun x : S => ratVecToComplex (killingMatrix2 D.L ℚ *ᵥ x) i) ↔
      z ∈ U ∧ ∀ x ∈ U, (Pi.single i 1 - z) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0 := by
  rw [funext_iff, Sum.forall, t, Subtype.forall, Subtype.forall]
  have e : ∀ x, ratVecToComplex (killingMatrix2 D.L ℚ *ᵥ x) ⬝ᵥ ratVecToComplex z = ratVecToComplex (killingMatrix2 D.L ℚ *ᵥ x) i ↔ (Pi.single i 1 - z) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0 := fun x => by
    rw [dot_product_rat_cast, sub_dotProduct, single_one_dotProduct, sub_eq_zero, dotProduct_comm, eq_comm]; exact Rat.cast_inj
  exact and_congr_right fun _ => ⟨fun a x p => (killing_symm ..).trans (trace_zero_on_real_span (fun x p => (killing_symm ..).trans ((e x).1 (a x p))) (h p)),
    fun a x p => (e x).2 (a x (s p))⟩
theorem denominator_bound_iff (o : 0 < d) : D.PrimePowerOrbitLocalSpec U d ↔ ∀ i, ∃ z, (z ∈ U ∧ ∀ x ∈ U, (Pi.single i 1 - z) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ x = 0) ∧ ∀ j, ∃ a : ℤ, d * z j = a := by
  have d0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 o.ne'
  refine ⟨fun h i => ?_, fun h => ⟨o, fun a => ?_⟩⟩
  · obtain ⟨b, p, q⟩ := h.2 (Pi.single i 1)
    refine ⟨(d : ℚ)⁻¹ • matrixCentralizer b, ⟨U.smul_mem _ p, fun x m => ?_⟩, fun j => ⟨b j, mul_inv_cancel_left₀ d0 _⟩⟩
    rw [← inv_smul_smul₀ d0 (Pi.single i 1), ← smul_sub, smul_dotProduct, show Pi.single i 1 = matrixCentralizer (Pi.single i 1) from funext fun j => by
      simp [matrixCentralizer, Pi.single_apply], q x m, smul_zero]
  · choose z p b q using h
    have e : matrixCentralizer (∑ i, a i • b i) = (d : ℚ) • ∑ i, matrixCentralizer a i • z i := funext fun j => by simp [matrixCentralizer, ← q, Finset.mul_sum, mul_left_comm]
    refine ⟨_, e ▸ U.smul_mem _ (sum_mem fun i _ => U.smul_mem _ (p i).1), fun x m => ?_⟩
    rw [e, ← smul_sub, congrArg (· - _) (pi_eq_sum_univ' (matrixCentralizer a)), ← Finset.sum_sub_distrib, smul_dotProduct, sum_dotProduct,
      Finset.sum_eq_zero fun i _ => by rw [← smul_sub, smul_dotProduct, (p i).2 x m, smul_zero], smul_zero]

end PureShimuraBounds2.LatticeExpressionJoinBound.PeriodDomainPowers
