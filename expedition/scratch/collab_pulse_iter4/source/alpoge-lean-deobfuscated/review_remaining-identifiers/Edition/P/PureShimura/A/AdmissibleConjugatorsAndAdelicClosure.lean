/- Reading edition
Develops admissible rational conjugators with bounded denominators and their images away
from p, proving closure under products and inverses, compatibility with congruence
subgroups, and invertibility of the generated level sets.
-/

import P.PureShimura.R.ReductiveStructureReductionStatements
import P.PureShimura.I.IsogenyEndomorphismIntegralityLemmas
import P.PureShimura.L.LatticeActionImages

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.K
open Matrix Datum2 Filter
open L (cast_integral_matrix_mul cast_integral_matrix_inv_products cast_integral_matrix_one)
open Transfer4 (logT Eqv queryKey Lower2)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)
variable {D : Datum2} {p d d' M n : ℕ} {α β : SquareMatrix D.n ℚ} {a b k : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {q : PrimesAwayFromP p}
theorem mem_all_valuation_iff_integral {α : SquareMatrix n ℚ} : (∀ i j, (d * α i j).den = 1) ↔ ∃ A, queryKey A = (d : ℚ) • α :=
  ⟨fun h => ⟨of fun i j => (d * α i j).num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h i j)⟩,
    fun ⟨A, e⟩ i j => (congrArg Rat.den (congrFun₂ e i j)).symm.trans (Rat.den_intCast (A i j))⟩
theorem absoluteHeight_iff : IsBoundedIsogeny D D d α ↔ 0 < d ∧ α * α⁻¹ = 1 ∧ D.Hom D α ∧ D.Hom D α⁻¹ ∧ (∃ A, queryKey A = (d : ℚ) • α) ∧
    ∃ A, queryKey A = (d : ℚ) • α⁻¹ := by
  refine ⟨fun ⟨h0, h1, β, h2, _, h3, h4⟩ => ?_, fun ⟨h0, h1, h2, h3, h4, h5⟩ =>
    ⟨h0, h2, _, h3, mul_eq_one_comm.1 h1, h1, fun i j => ⟨mem_all_valuation_iff_integral.2 h4 i j, mem_all_valuation_iff_integral.2 h5 j i⟩⟩⟩
  obtain rfl := inv_eq_right_inv h3
  exact ⟨h0, h3, h1, h2, mem_all_valuation_iff_integral.1 fun i j => (h4 i j).1, mem_all_valuation_iff_integral.1 fun i j => (h4 j i).2⟩
theorem admissible_mul_inv (h : IsBoundedIsogeny D D d α) : α * α⁻¹ = 1 := (absoluteHeight_iff.1 h).2.1
theorem admissible_inv_mul (h : IsBoundedIsogeny D D d α) : α⁻¹ * α = 1 := mul_eq_one_comm.1 (admissible_mul_inv h)
theorem admissible_inv (h : IsBoundedIsogeny D D d α) : IsBoundedIsogeny D D d α⁻¹ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := absoluteHeight_iff.1 h
  exact ⟨h0, h3, _, h2, h1, admissible_inv_mul h, fun i j => ⟨mem_all_valuation_iff_integral.2 h5 i j, mem_all_valuation_iff_integral.2 h4 j i⟩⟩
theorem isogeny_trans (h : IsBoundedIsogeny D D d α) (h' : IsBoundedIsogeny D D d' β) : IsBoundedIsogeny D D (d * d') (α * β) := by
  obtain ⟨h0, h1, h2, h3, ⟨A, h4⟩, B, h5⟩ := absoluteHeight_iff.1 h
  obtain ⟨hRegular, g1, g2, hComp10, ⟨A', hCompA⟩, B', hSizeBound⟩ := absoluteHeight_iff.1 h'
  rw [absoluteHeight_iff, Matrix.mul_inv_rev]
  exact ⟨mul_pos h0 hRegular, by rw [mul_assoc, ← mul_assoc β, g1, one_mul, h1], hom_mul h2 g2, hom_mul hComp10 h3,
    ⟨A * A', by rw [castIntMatrix_mul, h4, hCompA, smul_mul_smul_comm, Nat.cast_mul]⟩,
    B' * B, by rw [castIntMatrix_mul, h5, hSizeBound, smul_mul_smul_comm, Nat.cast_mul, mul_comm (d : ℚ)]⟩
theorem admissible_one2 (h : 0 < d) : IsBoundedIsogeny D D d 1 := ⟨h, hom_one, 1, hom_one, mul_one _, mul_one _, fun i j => by
  constructor <;> simp only [Matrix.one_apply] <;> split_ifs <;> simp⟩
theorem mem_principalCongruence_iff {γ : IntGL D.n} : γ ∈ D.level2 M ↔ IsAut2 D.L D.y₀ γ ∧ sameValueAt M γ.1 1 := (L.canonical_heights_holds3 D M).1 γ
theorem castGL_mul (γ δ : IntGL n) : castMap2 (γ * δ) = castMap2 γ * castMap2 δ := cast_integral_matrix_mul γ δ
theorem castGL_inv (γ : IntGL n) : (castMap2 γ)⁻¹ = castMap2 γ⁻¹ := inv_eq_right_inv (cast_integral_matrix_inv_products γ).1
theorem mulVec_castInt_eq (γ : IntGL D.n) (y : Vec2 D.n ℝ) : translateWitt (castMap2 γ) y = act2 γ y :=
  congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem complexCast_castInt (γ : IntGL n) : ratMatrixToComplex (castMap2 γ) = γ.1.map (Int.cast : ℤ → ℂ) := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem rat_cast_int_matrix_mulVec (α β : SquareMatrix n ℚ) : ratMatrixToComplex (α * β) = ratMatrixToComplex α * ratMatrixToComplex β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem rat_cast_single_one : ratMatrixToComplex (1 : SquareMatrix n ℚ) = 1 := map_one (Rat.castHom ℂ).mapMatrix
theorem height_of_mem_congruence {γ : IntGL D.n} (h : γ ∈ D.level2 M) : IsBoundedIsogeny D D 1 (castMap2 γ) := by
  have k : ∀ γ ∈ D.level2 M, D.Hom D (castMap2 γ) := fun γ h => ((L.canonical_heights_holds3 D M).2 γ (mem_principalCongruence_iff.1 h).1).2.2
  rw [absoluteHeight_iff, castGL_inv, Nat.cast_one, one_smul, one_smul]
  exact ⟨one_pos, (cast_integral_matrix_inv_products γ).1, k γ h, k _ (inv_mem h), ⟨_, rfl⟩, _, rfl⟩
theorem roundedWeight_le_scaled {M' : ℕ} (h : M ∣ M') : D.level2 M' ≤ D.level2 M := fun _ u =>
  mem_principalCongruence_iff.2 ⟨(mem_principalCongruence_iff.1 u).1, fun i j => (Int.natCast_dvd_natCast.2 h).trans ((mem_principalCongruence_iff.1 u).2 i j)⟩
theorem intMatrixToRat_injective : Function.Injective (queryKey : SquareMatrix n ℤ → _) := Matrix.map_injective Int.cast_injective
theorem castIntMatrix_one : queryKey (1 : SquareMatrix n ℤ) = 1 := map_one (Int.castRingHom ℚ).mapMatrix
theorem lift_exists (h : IsBoundedIsogeny D D d α) {A B : SquareMatrix D.n ℤ} (e : queryKey A = α) (e' : queryKey B = α⁻¹) : ∃ γ, IsAut2 D.L D.y₀ γ ∧ γ.1 = A := by
  obtain ⟨-, h1, h2, h3, -⟩ := absoluteHeight_iff.1 h
  have i : A * B = 1 := intMatrixToRat_injective (by rw [castIntMatrix_mul, e, e', h1, castIntMatrix_one])
  let γ : IntGL D.n := ⟨A, B, i, mul_eq_one_comm.1 i⟩
  have t : ∀ y, act2 γ y = translateWitt α y := fun y => e ▸ (mulVec_castInt_eq γ y).symm
  have z : ∀ x, queryKey (ad D.L ℤ x) = ad D.L ℚ (matrixCentralizer x) := fun x => by
    ext i j; simp [queryKey, ad, matrixCentralizer, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨γ, ⟨fun x => intMatrixToRat_injective ?_, Set.Subset.antisymm (Set.forall_mem_image.2 fun y m => t y ▸ h2.2 y m) fun y m =>
    ⟨_, h3.2 y m, (t _).trans ((rational_action_mul _ _ y).symm.trans (by rw [h1, rational_action_one]))⟩⟩, rfl⟩
  rw [castIntMatrix_mul, castIntMatrix_mul, z, z, e, h2.1, ← e]
  exact congrArg (fun y => ad D.L ℚ y * _) (funext fun i => ((Int.castRingHom ℚ).map_mulVec A x i).symm)
theorem conj_mem_congruence_of_admissible (h : IsBoundedIsogeny D D d α) {δ : IntGL D.n} (u : δ ∈ D.level2 (M * d ^ 2)) : ∃ γ ∈ D.level2 M, castMap2 γ = α⁻¹ * castMap2 δ * α := by
  obtain ⟨-, h1, -, -, ⟨A, h4⟩, B, h5⟩ := absoluteHeight_iff.1 h
  have k : ∀ δ ∈ D.level2 (M * d ^ 2), ∃ Z : SquareMatrix D.n ℤ, queryKey (1 + (M : ℤ) • Z) = α⁻¹ * castMap2 δ * α := fun δ u => by
    choose Z hDataZ using (mem_principalCongruence_iff.1 u).2
    have e : castMap2 δ = 1 + ((M : ℚ) * d ^ 2) • queryKey (of Z) := Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℚ) (hDataZ i j)
      rw [← castIntMatrix_one]
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, castMap2, queryKey, map_apply, of_apply, smul_eq_mul] at this ⊢
      push_cast at this
      linear_combination this
    refine ⟨B * of Z * A, (map_add (Int.castRingHom ℚ).mapMatrix _ _).trans ?_⟩
    rw [map_one, map_zsmul, map_mul, map_mul, e, mul_add, add_mul, mul_one, admissible_inv_mul h, ← Int.cast_smul_eq_zsmul ℚ]
    change 1 + _ • (queryKey B * queryKey (of Z) * queryKey A) = _
    simp only [h4, h5, smul_mul_assoc, mul_smul_comm, smul_smul, Int.cast_natCast, pow_two]
  obtain ⟨Z, e⟩ := k δ u
  obtain ⟨Z', e'⟩ := k _ (inv_mem u)
  obtain ⟨γ, g1, g2⟩ := lift_exists (isogeny_trans (isogeny_trans (admissible_inv h) (height_of_mem_congruence u)) h) e (e'.trans (by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, castGL_inv, inv_eq_left_inv h1, mul_assoc]))
  exact ⟨γ, mem_principalCongruence_iff.2 ⟨g1, fun i j => by rw [g2, add_sub_cancel_left]; exact Dvd.intro _ rfl⟩, (congrArg queryKey g2).trans e⟩
theorem padic_mul_inv_of_admissible (h : IsBoundedIsogeny D D d α) : auxWidth p α * auxWidth p α⁻¹ = 1 := by rw [← adelic_map_mul, admissible_mul_inv h, adelic_map_one]
theorem padic_inv_mul_of_admissible (h : IsBoundedIsogeny D D d α) : auxWidth p α⁻¹ * auxWidth p α = 1 := mul_eq_one_comm.1 (padic_mul_inv_of_admissible h)
theorem padic_inv_eq_of_admissible (h : IsBoundedIsogeny D D d α) : (auxWidth p α)⁻¹ = auxWidth p α⁻¹ := inv_eq_right_inv (padic_mul_inv_of_admissible h)
theorem pos_self_pairing (q : PrimesAwayFromP p) (h : 0 < d) : 0 < ‖(d : ℚ_[q.1.1])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 h.ne')
theorem entry_bound_of_admissible (h : IsBoundedIsogeny D D d α) : densityProperty q ‖(d : ℚ_[q.1.1])‖⁻¹ (auxWidth p α) := fun i j => by
  obtain ⟨h0, -, -, -, ⟨A, e⟩, -⟩ := absoluteHeight_iff.1 h
  have := int_matrix_entries_norm_le_one (q := q) A i j
  rw [e] at this
  rw [← mul_one ‖_‖⁻¹, le_inv_mul_iff₀ (pos_self_pairing q h0), ← norm_mul]
  exact (congrArg norm (show _ = (((d : ℚ) * α i j : ℚ) : ℚ_[q.1.1]) by push_cast; rfl)).trans_le this
theorem congruent_one_zero_iff : congruentModAwayFromP 1 a 0 ↔ ∀ q, densityProperty q 1 a := by simp only [congruentMod_iff_entry_bounds, sub_zero, Nat.cast_one, norm_one]
theorem entry_bound_inv_sub {a' b' : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {r : ℝ} (h : densityProperty q r (a - b)) (hrZeroCond : 0 ≤ r) (e : a' * a = 1) (e' : b * b' = 1)
    (i : densityProperty q 1 a') (i' : densityProperty q 1 b') : densityProperty q r (a' - b') := by
  have := (i.mul h.symm one_pos.le hrZeroCond).mul i' (by positivity) one_pos.le
  rwa [one_mul, mul_one, mul_sub, e, sub_mul, mul_assoc, e', mul_one, one_mul] at this
theorem congruent_one_of_mem_congruence {γ : IntGL D.n} (h : γ ∈ D.level2 M) (hp : p.Prime) : congruentModAwayFromP M (auxWidth p (castMap2 γ)) 1 := by
  choose Z hDataZ using (mem_principalCongruence_iff.1 h).2
  rw [← adelic_map_one, ← castIntMatrix_one]
  exact congruentMod_of_eqv hp ⟨0, of Z, Matrix.ext fun i j => by
    have := congrArg (Int.cast : ℤ → ℚ) (hDataZ i j)
    simp only [pow_zero, one_smul, Matrix.sub_apply, Matrix.smul_apply, castMap2, queryKey, map_apply, of_apply, smul_eq_mul] at this ⊢
    push_cast at this
    exact (one_mul _).trans this⟩
theorem wittAdditionPullback (hp : p.Prime) (q : PrimesAwayFromP p) (j : ℕ) : (q.1.1 ^ j).Coprime p := ((Nat.coprime_primes q.1.2 hp).2 q.2).pow_left j
theorem ultralimitFiltration (hp : p.Prime) (u : ℕ → SquareMatrix n (HasBoundedProjectiveCoords p)) (h : ∀ M M', 0 < M' → M'.Coprime p → M ∣ M' → congruentModAwayFromP M (u M) (u M')) :
    ∃ a, ∀ M, 0 < M → M.Coprime p → congruentModAwayFromP M (u M) a := by
  have k : ∀ i j (q : PrimesAwayFromP p), ∃ x, ∀ M, 0 < M → M.Coprime p → ‖u M i j q - x‖ ≤ ‖(M : ℚ_[q.1.1])‖ := fun i j q => by
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := q.1.1))
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun m => u (q.1.1 ^ m) i j q) _
      (fun m m' l => (dist_eq_norm _ _).trans_le ((h _ _ (pow_pos q.1.2.pos _) (wittAdditionPullback hp q m') (pow_dvd_pow _ l) i j q).trans_eq
        (by rw [Nat.cast_pow, norm_pow]))) t)
    refine ⟨x, fun M m0 c => le_of_tendsto (hx.const_sub _).norm ((t.eventually_le_const (pos_self_pairing q m0)).mono fun m l => ?_)⟩
    have o := Nat.mul_pos m0 (pow_pos q.1.2.pos m)
    have c' := c.mul_left (wittAdditionPullback hp q m)
    exact (congruentMod_iff_entry_bounds.1 (h _ _ o c' (Dvd.intro _ rfl)) q).trans ((congruentMod_iff_entry_bounds.1 (h _ _ o c' (Dvd.intro_left _ rfl)) q).symm.mono
      (by rwa [Nat.cast_pow, norm_pow])) i j
  choose x hx using k
  exact ⟨of x, fun M a b i j q => hx i j q M a b⟩
theorem exists_coprime_same_norm (hp : p.Prime) (h : 0 < d) : ∃ d' : ℕ, 0 < d' ∧ d'.Coprime p ∧ d' ≤ d ∧
    ∀ q : PrimesAwayFromP p, ‖(d' : ℚ_[q.1.1])‖ = ‖(d : ℚ_[q.1.1])‖ := by
  obtain ⟨j, d', c, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h.ne' p hp.ne_one
  exact ⟨d', Nat.pos_of_mul_pos_left h, (hp.coprime_iff_not_dvd.2 c).symm, Nat.le_mul_of_pos_left _ (pow_pos hp.pos j),
    fun q => by rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, hNormLeR hp, one_pow, one_mul]⟩

variable (D p) in
def approxClosure : Set (SquareMatrix D.n (HasBoundedProjectiveCoords p)) := {k | ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.level2 3, congruentModAwayFromP M (auxWidth p (castMap2 γ)) k}
theorem entry_bound_one_castInt (γ : IntGL n) : densityProperty q 1 (auxWidth p (castMap2 γ)) := int_matrix_entries_norm_le_one γ.1
theorem entry_bound_one_of_mem_closure (h : k ∈ approxClosure D p) : densityProperty q 1 k :=
  let ⟨γ, _, e⟩ := h 1 one_pos (Nat.coprime_one_left p); (congruentMod_iff_entry_bounds.1 e q).symm.entry_bound_one_of_close (norm_natCast_le_one5 q 1) (entry_bound_one_castInt γ)
theorem mem_closure_of_mem_level3 {γ : IntGL D.n} (h : γ ∈ D.level2 3) : auxWidth p (castMap2 γ) ∈ approxClosure D p := fun _ _ _ =>
  ⟨γ, h, congruentMod_iff_entry_bounds.2 fun _ => entry_bound_sub_self (norm_nonneg _)⟩
theorem one_mem6 : 1 ∈ approxClosure D p := by simpa only [show castMap2 (1 : IntGL D.n) = 1 from cast_integral_matrix_one, adelic_map_one] using mem_closure_of_mem_level3 (p := p) (D.level2 3).one_mem
theorem mul_mem16 (h : a ∈ approxClosure D p) (h' : b ∈ approxClosure D p) : a * b ∈ approxClosure D p := fun M m c =>
  let ⟨γ, u, e⟩ := h M m c; let ⟨δ, v, e'⟩ := h' M m c
  ⟨γ * δ, mul_mem u v, congruentMod_iff_entry_bounds.2 fun q => by
    rw [castGL_mul, adelic_map_mul]; exact (congruentMod_iff_entry_bounds.1 e q).computable_nat_mul (congruentMod_iff_entry_bounds.1 e' q) (norm_nonneg _) (entry_bound_one_castInt γ) (entry_bound_one_of_mem_closure h')⟩
theorem mem_gen_of_mem_closure (h : k ∈ approxClosure D p) : k ∈ LinearGroup D p := ⟨1, 1, k, absoluteHeight_self, by rw [adelic_map_one, one_mul], h⟩
theorem mem_gen_of_admissible (h : IsBoundedIsogeny D D d α) : auxWidth p α ∈ LinearGroup D p := ⟨d, α, 1, h, (mul_one _).symm, one_mem6⟩
variable [Fact p.Prime]
theorem fact_prime : p.Prime := Fact.out
theorem closure_mul_admissible_swap (h : IsBoundedIsogeny D D d α) (u : k ∈ approxClosure D p) : ∃ γ ∈ D.level2 3, ∃ k' ∈ approxClosure D p, k * auxWidth p α = auxWidth p (castMap2 γ * α) * k' := by
  haveI : NeZero (3 * d ^ 2) := ⟨(mul_pos three_pos (pow_pos h.1 2)).ne'⟩
  let f := (Int.castRingHom (ZMod (3 * d ^ 2))).mapMatrix (m := Fin D.n)
  obtain ⟨r, hr⟩ : ∃ r, ∀ M, 0 < M → M.Coprime p → ∃ γ ∈ D.level2 3, f γ.1 = r ∧ congruentModAwayFromP M (auxWidth p (castMap2 γ)) k := by
    by_contra! z
    choose m m0 hMem8 z using z
    obtain ⟨γ, v, e⟩ := u (∏ r, m r) (Finset.prod_pos fun r _ => m0 r) (Nat.Coprime.prod_left fun r _ => hMem8 r)
    exact z _ γ v rfl (congruentMod_iff_entry_bounds.2 fun q => (congruentMod_iff_entry_bounds.1 e q).mono (norm_natCast_le_of_dvd q (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))))
  obtain ⟨γ, v, rfl, -⟩ := hr 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨d', d0, hCoordProp, -, hCoordBound⟩ := exists_coprime_same_norm (p := p) fact_prime h.1
  refine ⟨γ, v, auxWidth p α⁻¹ * (auxWidth p (castMap2 γ⁻¹) * k) * auxWidth p α, fun M m c => ?_, by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← adelic_map_mul, ← adelic_map_mul, mul_assoc _ α, admissible_mul_inv h, mul_one, ← castGL_inv, admissible_mul_inv (height_of_mem_congruence v), adelic_map_one,
      one_mul]⟩
  obtain ⟨δ, w, e, e'⟩ := hr (M * d' ^ 2) (by positivity) (c.mul_left (hCoordProp.pow_left 2))
  obtain ⟨γ', v', g⟩ := conj_mem_congruence_of_admissible h (M := 3) (δ := γ⁻¹ * δ) (mem_principalCongruence_iff.2 ⟨(mem_principalCongruence_iff.1 (mul_mem (inv_mem v) w)).1, fun i j =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun₂ (show f _ = 0 by
      rw [map_sub, Units.val_mul, map_mul, e, ← map_mul, Units.inv_mul, sub_self]) i j)⟩)
  refine ⟨γ', v', congruentMod_iff_entry_bounds.2 fun q => ?_⟩
  rw [g, adelic_map_mul, adelic_map_mul, castGL_mul, adelic_map_mul, ← sub_mul, ← mul_sub, ← mul_sub]
  have := (pos_self_pairing q h.1).ne'
  exact (((entry_bound_of_admissible (admissible_inv h)).mul ((entry_bound_one_castInt γ⁻¹).mul (congruentMod_iff_entry_bounds.1 e' q) one_pos.le (norm_nonneg _)) (by positivity) (by positivity)).mul
    (entry_bound_of_admissible h) (by positivity) (by positivity)).mono (le_of_eq (by rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, hCoordBound]; field_simp))
theorem gen_mul_mem (h : a ∈ LinearGroup D p) (h' : b ∈ LinearGroup D p) : a * b ∈ LinearGroup D p := by
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  obtain ⟨d', β, k', g1, rfl, g2⟩ := h'
  obtain ⟨γ, v, k'', w, e⟩ := closure_mul_admissible_swap g1 h2
  exact ⟨_, _, _, isogeny_trans h1 (isogeny_trans (height_of_mem_congruence v) g1), by rw [mul_assoc, ← mul_assoc k, e, adelic_map_mul α, mul_assoc, mul_assoc], mul_mem16 w g2⟩
theorem entry_bound_one_of_mem_levelSet (h : k ∈ levelCongruenceSet D p M) : densityProperty q 1 k := (congruentMod_iff_entry_bounds.1 h.2.1 q).entry_bound_one_of_close (norm_natCast_le_one5 q M) one_entries_norm_le_one
theorem one_mem_levelSet : 1 ∈ levelCongruenceSet D p M := ⟨mem_gen_of_mem_closure one_mem6, congruentMod_iff_entry_bounds.2 fun _ => entry_bound_sub_self (norm_nonneg _), congruent_one_zero_iff.2 fun _ => by
  rw [_root_.inv_one]; exact one_entries_norm_le_one⟩
theorem levelSet_mul_mem (h : a ∈ levelCongruenceSet D p M) (h' : b ∈ levelCongruenceSet D p M) : a * b ∈ levelCongruenceSet D p M :=
  ⟨gen_mul_mem h.1 h'.1, congruentMod_iff_entry_bounds.2 fun q => by
    simpa only [mul_one] using (congruentMod_iff_entry_bounds.1 h.2.1 q).computable_nat_mul (congruentMod_iff_entry_bounds.1 h'.2.1 q) (norm_nonneg _) (entry_bound_one_of_mem_levelSet h) one_entries_norm_le_one,
    congruent_one_zero_iff.2 fun q => by rw [Matrix.mul_inv_rev]; exact (congruent_one_zero_iff.1 h'.2.2 q).densityOne_mul (congruent_one_zero_iff.1 h.2.2 q)⟩
theorem padic_mem_levelSet_of_pPower {j : ℕ} (h : IsBoundedIsogeny D D (p ^ j) β) (e : normProduct.Eqv p 3 β 1) : auxWidth p β ∈ levelCongruenceSet D p 3 :=
  ⟨mem_gen_of_admissible h, by rw [← adelic_map_one]; exact congruentMod_of_eqv fact_prime e, congruent_one_zero_iff.2 fun q => by
    rw [padic_inv_eq_of_admissible h]; exact (entry_bound_of_admissible (admissible_inv h)).mono (by rw [Nat.cast_pow, norm_pow, hNormLeR fact_prime, one_pow, _root_.inv_one])⟩
variable (h3 : 3 < p)
include h3
theorem finiteness_branch_of_auxiliary_results : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three fact_prime).2 h3.ne
theorem exists_inv_in_closure (h : k ∈ approxClosure D p) : ∃ k' ∈ approxClosure D p, k * k' = 1 := by
  choose! γ v e using h
  have i : ∀ γ : IntGL D.n, auxWidth p (castMap2 γ) * auxWidth p (castMap2 γ⁻¹) = 1 := fun γ => by
    rw [← adelic_map_mul, show castMap2 γ * castMap2 γ⁻¹ = 1 from (cast_integral_matrix_inv_products γ).1, adelic_map_one]
  obtain ⟨k', e'⟩ := ultralimitFiltration fact_prime (fun M => auxWidth p (castMap2 (γ M)⁻¹)) fun M M' m c l => congruentMod_iff_entry_bounds.2 fun q =>
    entry_bound_inv_sub ((congruentMod_iff_entry_bounds.1 (e M (Nat.pos_of_dvd_of_pos l m) (c.coprime_dvd_left l)) q).trans ((congruentMod_iff_entry_bounds.1 (e M' m c) q).symm.mono
      (norm_natCast_le_of_dvd q l))) (norm_nonneg _) (mul_eq_one_comm.1 (i _)) (i _) (entry_bound_one_castInt _) (entry_bound_one_castInt _)
  have w : k' ∈ approxClosure D p := fun M m c => ⟨_, inv_mem (v M m c), e' M m c⟩
  exact ⟨k', w, (eq_of_congruent_all_levels fact_prime h3 fun M l => congruentMod_iff_entry_bounds.2 fun q => i (γ M) ▸ (congruentMod_iff_entry_bounds.1 (e M l.1 l.2.2) q).computable_nat_mul
    (congruentMod_iff_entry_bounds.1 (e' M l.1 l.2.2) q) (norm_nonneg _) (entry_bound_one_castInt _) (entry_bound_one_of_mem_closure w)).symm⟩
theorem levelSet_three_of_mem_closure (h : k ∈ approxClosure D p) : k ∈ levelCongruenceSet D p 3 :=
  let ⟨_, u, e⟩ := h 3 three_pos (finiteness_branch_of_auxiliary_results h3); let ⟨_, w, i⟩ := exists_inv_in_closure h3 h
  ⟨mem_gen_of_mem_closure h, congruentMod_iff_entry_bounds.2 fun q => (congruentMod_iff_entry_bounds.1 e q).symm.trans (congruentMod_iff_entry_bounds.1 (congruent_one_of_mem_congruence u fact_prime) q), congruent_one_zero_iff.2 fun _ => inv_eq_right_inv i ▸ entry_bound_one_of_mem_closure w⟩
theorem gen_mul_inv_and_inv_mem (h : a ∈ LinearGroup D p) : a * a⁻¹ = 1 ∧ a⁻¹ ∈ LinearGroup D p := by
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  obtain ⟨k', w, i⟩ := exists_inv_in_closure h3 h2
  rw [Matrix.mul_inv_rev, inv_eq_right_inv i, padic_inv_eq_of_admissible h1]
  exact ⟨by rw [mul_assoc, ← mul_assoc k, i, one_mul, padic_mul_inv_of_admissible h1], gen_mul_mem (mem_gen_of_mem_closure w) (mem_gen_of_admissible (admissible_inv h1))⟩
theorem gen_mul_inv (h : a ∈ LinearGroup D p) : a * a⁻¹ = 1 := (gen_mul_inv_and_inv_mem h3 h).1
theorem gen_inv_mul (h : a ∈ LinearGroup D p) : a⁻¹ * a = 1 := mul_eq_one_comm.1 (gen_mul_inv h3 h)
theorem levelSet_inv_mem (h : k ∈ levelCongruenceSet D p M) : k⁻¹ ∈ levelCongruenceSet D p M :=
  ⟨(gen_mul_inv_and_inv_mem h3 h.1).2, congruentMod_iff_entry_bounds.2 fun q => entry_bound_inv_sub (congruentMod_iff_entry_bounds.1 h.2.1 q) (norm_nonneg _) (gen_inv_mul h3 h.1) (mul_one 1) (congruent_one_zero_iff.1 h.2.2 q) one_entries_norm_le_one,
    congruent_one_zero_iff.2 fun _ => (inv_eq_left_inv (gen_mul_inv h3 h.1)).symm ▸ entry_bound_one_of_mem_levelSet h⟩
theorem binaryEquiv (v : hasCoprimePPowerFactorization D p) (h : a ∈ LinearGroup D p) : ∃ d α, Nat.Coprime d p ∧ IsBoundedIsogeny D D d α ∧ auxWidth p α * a ∈ levelCongruenceSet D p 3 := by
  obtain ⟨d, α, k, h1, rfl, h2⟩ := h
  obtain ⟨d', α', j, β, c, g1, g2, hComp10, rfl⟩ := v d α h1
  exact ⟨d', _, c, admissible_inv g1, by
    rw [adelic_map_mul, ← mul_assoc, ← mul_assoc, padic_inv_mul_of_admissible g1, one_mul]; exact levelSet_mul_mem (padic_mem_levelSet_of_pPower g2 hComp10) (levelSet_three_of_mem_closure h3 h2)⟩
omit h3 in
theorem exists_congruence_of_height (h : IsBoundedIsogeny D D d α) (c : d.Coprime p) (m : 0 < M) (hMem8 : M.Coprime p) (u : auxWidth p α ∈ levelCongruenceSet D p M) :
    ∃ γ ∈ D.level2 M, α = castMap2 γ := by
  have k : ∀ α : SquareMatrix D.n ℚ, (∃ A, queryKey A = (d : ℚ) • α) → (∀ q, densityProperty q 1 (auxWidth p α)) → ∃ A, queryKey A = α := fun α e i => by
    have := mem_all_valuation_iff_integral (d := 1) (α := α)
    simp only [Nat.cast_one, one_mul, one_smul] at this
    refine this.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => ?_
    by_cases z : l = p
    · obtain ⟨A, e⟩ := e
      have e' : α a b = Rat.divInt (A a b) d := by
        rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast h.1.ne'), mul_comm]; exact (congrFun₂ e a b).symm
      exact pl.ne_one (Nat.eq_one_of_dvd_coprimes c (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
    · exact not_dvd_den_of_norm_le_one (q := ⟨⟨l, pl⟩, z⟩) (i _ a b) ld
  obtain ⟨-, -, -, -, h4, h5⟩ := absoluteHeight_iff.1 h
  obtain ⟨A, e⟩ := k α h4 fun _ => entry_bound_one_of_mem_levelSet u
  obtain ⟨B, e'⟩ := k _ h5 fun q => padic_inv_eq_of_admissible (p := p) h ▸ congruent_one_zero_iff.1 u.2.2 q
  obtain ⟨γ, g, rfl⟩ := lift_exists h e e'
  exact ⟨γ, mem_principalCongruence_iff.2 ⟨g, sameValueAt_of_congr m hMem8 (by rw [e, castIntMatrix_one, adelic_map_one]; exact u.2.1)⟩, e.symm⟩

end PureShimura2.LatticeModel.K
