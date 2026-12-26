/- Reading edition
Uses raising operator strings in an sl2-triple to show that every eigenvalue of h on a
nonzero vector is an integer. It also shows that the Killing form value of h with itself
is a natural number plus four.
-/

import P.PureShimura.G.GaloisTwistedSplitGadgets

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT.A
open Matrix PureShimura2.L PureShimura2.Lie Complex Module
variable {n r : ℕ} {L : LieLattice2 n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}

section
variable {e f h g v : Vec2 n ℂ} {a s : ℂ}
theorem ad_pow_eigen_shift (hg : B L h g = a • g) (hWitness : B L h v = s • v) (k : ℕ) : B L h ((B L g ^ k) v) = (s + k * a) • (B L g ^ k) v := by
  induction k with
  | zero => simpa using hWitness
  | succ k ih => rw [pow_succ', End.mul_apply, map_log_jacobian_det, hg, ih, map_smul, map_smul, LinearMap.smul_apply]; push_cast; module
theorem exists_last_nonzero_pow (hg : B L h g = a • g) (hWitness : B L h v = s • v) (a0 : a ≠ 0) (v0 : v ≠ 0) :
    ∃ k : ℕ, (B L g ^ k) v ≠ 0 ∧ B L g ((B L g ^ k) v) = 0 := by
  by_contra! c
  have : ∀ k : ℕ, (B L g ^ k) v ≠ 0 := fun k => by
    induction k with
    | zero => exact v0
    | succ k ih => rw [pow_succ']; exact c k ih
  exact Set.infinite_of_injective_forall_mem (f := fun k : ℕ => s + k * a)
    (fun k l z => Nat.cast_injective (mul_right_cancel₀ a0 (add_left_cancel z))) (fun k => End.hasEigenvalue_of_hasEigenvector
      ⟨End.mem_eigenspace_iff.2 (ad_pow_eigen_shift hg hWitness k), this k⟩) (End.finite_hasEigenvalue (B L h))
variable (hEq6 : B L e f = h) (he : B L h e = (2 : ℂ) • e) (hf : B L h f = -(2 : ℂ) • f)
include hEq6 he hf
theorem eigenvalue_int_of_sl2 (hWitness : B L h v = s • v) (v0 : v ≠ 0) : ∃ k : ℤ, s = k := by
  obtain ⟨k, u0, u1⟩ := exists_last_nonzero_pow he hWitness two_ne_zero v0
  have hPowApply := ad_pow_eigen_shift he hWitness k
  generalize (B L e ^ k) v = u at *
  obtain ⟨l, hLSpec, hWidthBound⟩ := exists_last_nonzero_pow hf hPowApply (neg_ne_zero.2 two_ne_zero) u0
  have : ∀ l : ℕ, B L e (B L f ((B L f ^ l) u)) = ((l + 1) * (s + k * 2 - l)) • (B L f ^ l) u := fun l => by
    induction l with
    | zero => rw [map_log_jacobian_det, hEq6, pow_zero, End.one_apply, u1, hPowApply]; simp
    | succ l ih => rw [map_log_jacobian_det, hEq6, ad_pow_eigen_shift hf hPowApply, pow_succ', End.mul_apply, ih, map_smul]; push_cast; module
  have z := (smul_eq_zero.1 ((this l).symm.trans (by rw [hWidthBound, map_zero]))).resolve_right hLSpec
  exact ⟨l - k * 2, by push_cast; linear_combination (mul_eq_zero.1 z).resolve_left (Nat.cast_add_one_ne_zero l)⟩
theorem killing_self_eq_nat_add_four (e0 : e ≠ 0) : ∃ N : ℕ, h ⬝ᵥ killingMatrix2 L ℂ *ᵥ h = (N + 4 : ℕ) := by
  have ev : ∀ z, z ∈ (ad L ℂ h * ad L ℂ h).charpoly.roots ↔ ∃ x, x ≠ 0 ∧ B L h (B L h x) = z • x := fun z => by
    rw [Polynomial.mem_roots (charpoly_monic _).ne_zero, Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
    simp only [sub_mulVec, sub_eq_zero, scalar_apply, diagonal_const_mulVec, eq_comm, bracket_apply, mulVec_mulVec]
  obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem ((ev 4).2 ⟨e, e0, by rw [he, map_smul, he]; module⟩)
  obtain ⟨N, hN⟩ := multiset_sum_mem (S := AddMonoidHom.mrange (Nat.castAddMonoidHom ℂ)) R fun z m => by
    obtain ⟨x, x0, hx⟩ := (ev z).1 (hR ▸ Multiset.mem_cons_of_mem m)
    obtain ⟨s, rfl⟩ := IsAlgClosed.exists_eq_mul_self z
    obtain ⟨k, hk⟩ : ∃ k : ℤ, s * s = k * k := by
      by_cases c : B L h x + s • x = 0
      · exact (eigenvalue_int_of_sl2 hEq6 he hf (s := -s) (by rw [neg_smul, eq_neg_of_add_eq_zero_left c]) x0).imp fun k z => by
          rw [← z, neg_mul_neg]
      · exact (eigenvalue_int_of_sl2 hEq6 he hf (s := s) (by rw [map_add, hx, map_smul]; module) c).imp fun k z => by rw [z]
    exact ⟨k.natAbs * k.natAbs, by rw [hk, ← Int.cast_mul, ← Int.natAbs_mul_self]; exact (Int.cast_natCast _).symm⟩
  exact ⟨N, by rw [killing_eq_trace_ad_mul, trace_eq_sum_roots_charpoly, hR, Multiset.sum_cons, ← hN, add_comm]; simp⟩
end

section
variable {e f : Fin r → Vec2 n ℂ} {H : Submodule ℂ (Vec2 n ℂ)} {β : Vec2 n ℂ →ₗ[ℂ] Vec2 n ℂ →ₗ[ℂ] ℂ}
theorem generator_mem_inf (a : ∀ x ∈ H, ∀ i, B L x (e i) ∈ generatedLieSubmodule L e e ∧ B L x (f i) ∈ generatedLieSubmodule L f f) (b : ∀ i j, B L (f j) (e i) ∈ H) (j : Fin r) :
    f j ∈ translateWitt L (H ⊔ (generatedLieSubmodule L e e ⊔ generatedLieSubmodule L f f)) (H ⊔ (generatedLieSubmodule L e e ⊔ generatedLieSubmodule L f f)) ⊓ (H ⊔ (generatedLieSubmodule L e e ⊔ generatedLieSubmodule L f f)) := by
  have k : ∀ x ∈ generatedLieSubmodule L f f, x ∈ H ⊔ (generatedLieSubmodule L e e ⊔ generatedLieSubmodule L f f) := fun x m => Submodule.mem_sup_right (Submodule.mem_sup_right m)
  have sp : ∀ (v : Vec2 n ℂ) (P Q R : Submodule ℂ (Vec2 n ℂ)), (∀ x ∈ P, B L v x ∈ R) → (∀ x ∈ Q, B L v x ∈ R) →
      ∀ x ∈ P ⊔ Q, B L v x ∈ R := fun v P Q R u w x => sup_le (c := R.comap (B L v)) u w (x := x)
  have c : f j ∈ translateWitt L (generatedLieSubmodule L e e) (H ⊔ generatedLieSubmodule L e e) := mem_transporter_of_generators (fun v m => sp _ _ _ _ (fun x u => Submodule.mem_sup_right (by
      rw [bracket_antisymm]; exact neg_mem (mem_transporter_iff.1 (mem_transporter_of_generators generated_isSubalgebra fun i => ⟨(a x u i).1, (a x u i).1⟩) v m)))
    fun x u => Submodule.mem_sup_right (bracket_mem_generated m u)) fun i => ⟨Submodule.mem_sup_left (b i j), Submodule.mem_sup_left (b i j)⟩
  exact ⟨mem_transporter_iff.2 (sp _ _ _ _ (fun x u => k _ (by rw [bracket_antisymm]; exact neg_mem (a x u j).2))
    (sp _ _ _ _ (fun x u => sup_le_sup_left le_sup_left H (mem_transporter_iff.1 c x u)) fun x u => k _ (bracket_mem_generated (e_mem_generated j) u))), k _ (e_mem_generated j)⟩
variable (inv : ∀ x u v, β (B L x u) v = -β u (B L x v))
include inv
theorem cellsFromWires {ρ h : Vec2 n ℂ} (a : ∀ i, B L ρ (e i) = e i) (b : B L ρ h = 0) : generatedLieSubmodule L e e ≤ LinearMap.ker (β h) := by
  have m : ∀ i, e i ∈ ⨆ k : ℕ, End.eigenspace (B L ρ) (k + 1) := fun i =>
    Submodule.mem_iSup_of_mem 0 (End.mem_eigenspace_iff.2 (by simp [a]))
  have ind : ∀ R : Submodule ℂ (Vec2 n ℂ), (∀ (k : ℕ) x, B L ρ x = (k + 1 : ℂ) • x → x ∈ R) →
      ∀ x ∈ ⨆ k : ℕ, End.eigenspace (B L ρ) (k + 1), x ∈ R := fun R u x =>
    iSup_le (a := R) (fun k x v => u k x (End.mem_eigenspace_iff.1 v)) (x := x)
  have s : ∀ x ∈ ⨆ k : ℕ, End.eigenspace (B L ρ) (k + 1), ∀ y ∈ ⨆ k : ℕ, End.eigenspace (B L ρ) (k + 1),
      B L x y ∈ ⨆ k : ℕ, End.eigenspace (B L ρ) (k + 1) := fun x u => mem_transporter_iff.1 (ind _ (fun k x u => mem_transporter_iff.2 fun y v =>
    (Submodule.mem_comap (f := B L x)).1 (ind _ (fun l y v => Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem (k + l + 1 : ℕ)
      ((End.mem_eigenspace_iff (R := ℂ)).2 (by
    rw [map_log_jacobian_det, u, v, map_smul, map_smul, LinearMap.smul_apply]
    push_cast; module)))) y v)) x u)
  refine (standard_le s fun i => ⟨m i, m i⟩).trans
    (ind _ fun k x u => LinearMap.mem_ker.2 (mul_left_cancel₀ (Nat.cast_add_one_ne_zero k) ?_))
  · rw [← smul_eq_mul, ← map_smul, ← u, ← neg_inj, ← inv, b]; simp
theorem exists_const_smul_of_torsion_lifts {J : Vec2 n ℝ} (P : RationalSlTwoFrame L J E A ⊤) (hyPolar : ∀ x y, β x y = β y x) (ga : ∀ σ x, β x = 0 → β (S σ x) = 0) {o : Fin r}
    (z : β (B L (P.e o) (P.f o)) (B L (P.e o) (P.f o)) = 0) (x : Vec2 n ℂ) : β x = 0 := by
  have t := degree_blockSum_ge P
  have hMemTop : ∀ x, x ∈ degreeBlock (⊤ : RationalSubspace n) := fun x => mem_rationalSpan_iff_forall_functional.2 fun _ => trivial
  obtain ⟨d, d1, d2⟩ := P.isActiveSlot.1.pos
  have hb : ∀ i j, β (B L (P.e i) (P.f i)) (B L (P.e j) (P.f j)) = A i j * β (P.f i) (P.e i) := fun i j => by
    rw [inv, bracket_antisymm, t.he]; simp
  have hBetaVanishes := Set.eq_univ_iff_forall.1 (P.isActiveSlot.1.con {i | β (P.f i) (P.e i) = 0} ⟨o, by simpa [hb, t.two] using z⟩ fun i u j v => by
    have := d2.1.apply i j
    rw [star_trivial, mul_diagonal, mul_diagonal] at this
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 (left_ne_zero_of_mul (this.trans_ne (mul_ne_zero v (d1 j).ne'))))
      (by rw [← hb, hyPolar, hb, show β _ _ = 0 from u, mul_zero, mul_zero]))
  have dt : (A.det : ℂ) ≠ 0 := Int.cast_ne_zero.2 (left_ne_zero_of_mul ((det_mul A (diagonal d)).symm.trans_ne
    (mt exists_mulVec_eq_zero_iff.2 fun ⟨v, a, b⟩ => (d2.dotProduct_mulVec_pos a).ne' (by rw [b, dotProduct_zero]))))
  obtain ⟨y, hy⟩ : ∃ y : Fin r → ℂ, ∀ i, ∑ j, y j * A i j = 1 := ⟨fun j => (A.det : ℂ)⁻¹ * (A.adjugate *ᵥ 1) j, fun i => by
    have : ∑ j, A i j * (A.adjugate *ᵥ 1) j = A.det := (congrFun (mulVec_mulVec 1 A _) i).trans (by rw [mul_adjugate]; simp)
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [inv_mul_eq_one₀ dt, ← this]; push_cast; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _⟩
  let H := Submodule.span ℂ (Set.range fun i => B L (P.e i) (P.f i))
  have a : ∀ x ∈ H, ∀ i, B L x (P.e i) ∈ generatedLieSubmodule L P.e P.e ∧ B L x (P.f i) ∈ generatedLieSubmodule L P.f P.f := fun x u i =>
    ((Submodule.span_le (p := (generatedLieSubmodule L P.e P.e).comap ((B L).flip (P.e i)) ⊓ (generatedLieSubmodule L P.f P.f).comap ((B L).flip (P.f i)))).2
      (Set.range_subset_iff.2 fun j => ⟨Submodule.mem_comap.2 (by rw [LinearMap.flip_apply, t.he]; exact Submodule.smul_mem _ _ (e_mem_generated i)),
        Submodule.mem_comap.2 (by rw [LinearMap.flip_apply, t.basisThreePointLimit]; exact Submodule.smul_mem _ _ (e_mem_generated i))⟩) u :)
  have b : ∀ i j, B L (P.e j) (P.f i) ∈ H := fun i j => by
    obtain rfl | c := eq_or_ne j i
    exacts [Submodule.subset_span ⟨j, rfl⟩, Set.mem_of_eq_of_mem (t.hEq6 j i c) H.zero_mem]
  have hInfLieSub : ∀ T, Lie.Sub L (translateWitt L T T ⊓ T) := fun T x u y v => ⟨translate_transcendental le_rfl x u.1 y v.1, mem_transporter_iff.1 u.1 y v.2⟩
  have c : ∀ i, generatedLieSubmodule L P.e P.f ≤ LinearMap.ker (β (B L (P.e i) (P.f i))) := fun i => (standard_le (hInfLieSub (H ⊔ (generatedLieSubmodule L P.e P.e ⊔ generatedLieSubmodule L P.f P.f)))
    fun j => ⟨by rw [sup_comm (generatedLieSubmodule L P.e P.e)]; exact generator_mem_inf (fun x u i => (a x u i).symm) b j,
      generator_mem_inf a (fun i j => Set.mem_of_eq_of_mem (bracket_antisymm _ _) (H.neg_mem (b j i))) j⟩).trans (inf_le_right.trans (sup_le (Submodule.span_le.2
      (Set.range_subset_iff.2 fun j => (hb i j).trans (mul_eq_zero_of_right _ (hBetaVanishes i)))) (sup_le
      (cellsFromWires inv (ρ := ∑ j, y j • B L (P.e j) (P.f j)) (fun i => by simp [t.he, smul_smul, ← Finset.sum_smul, hy]) (by simp [t.logHeight2]))
      (cellsFromWires inv (ρ := -∑ j, y j • B L (P.e j) (P.f j)) (fun i => by simp [t.basisThreePointLimit, smul_smul, ← Finset.sum_smul, hy]) (by simp [t.logHeight2])))))
  refine gen P (W := LinearMap.ker β) (fun x _ y (v : β y = 0) => LinearMap.ext fun w => (inv x y w).trans (by simp [v]))
    (fun σ i => ga σ _ (LinearMap.ext fun w => ?_)) (hMemTop x)
  have := inv (P.e i) (B L (P.e i) (P.f i)) w
  rw [bracket_antisymm (P.e i) w, map_neg, show β _ _ = 0 from c i (defectIdeal P (hMemTop w) (e_mem_generated i)), bracket_antisymm, t.bracket_h_e_self] at this
  simpa using this
end

end PureShimura2.LT.A
