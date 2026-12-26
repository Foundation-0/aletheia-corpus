/- Reading edition
Combines compatible families of theta functions to bound the fixed set of a finite-index
system by that of a full-group system in the multiplied dimension.
-/

import P.Periods.G.GaloisCompatibilityOfThetaTranslates
import P.Periods.B.BlockDiagonalThetaSectionProducts

namespace PeriodLatticeRealization

open Transcendence.K Torsion5 Matrix

variable {g n : ℕ} {σ τ : RingAut ℂ} {u v : AddMonoid.End (RatTorsionQuotient g)} {F G H : V (Fin g) → ℂ}
  {a a' a'' : RatCharSpace (Fin g)}

private theorem HasLabelSymmetry.right (h : HasLabelSymmetry (v * u) n a a'') (k : HasLabelSymmetry u n a a') : HasLabelSymmetry v n a' a'' :=
  (congrArg v k).symm.trans h

private theorem HasLabelSymmetry.symm_of_mul_eq_one (h : HasLabelSymmetry v n a a') (one : u * v = 1) : HasLabelSymmetry u n a' a :=
  HasLabelSymmetry.right (one ▸ rfl) h

private theorem ConjugatesThetaValues.mul (h : ConjugatesThetaValues τ v G H) (k : ConjugatesThetaValues σ u F G) : ConjugatesThetaValues (τ * σ) (v * u) F H := by
  intro n n₀ a a'' ha p
  obtain ⟨a', q⟩ := exists_labelSymmetry_image u (mul_ne_zero two_ne_zero n₀) a
  rw [RingAut.mul_apply, k n n₀ a a' ha q, h n n₀ a' a'' (q.nsmul_mem_intLattice (by positivity) ha) (p.right q)]

private theorem ConjugatesThetaValues.inv_of_mul_eq_one (h : ConjugatesThetaValues σ u F G) (one : u * v = 1) : ConjugatesThetaValues σ⁻¹ v G F := fun n n₀ a a' ha p => by
  rw [← h n n₀ a' a (p.nsmul_mem_intLattice (by positivity) ha) (p.symm_of_mul_eq_one one)]
  exact σ.symm_apply_apply _

private theorem PreservesWeilPairing.mul (h : PreservesWeilPairing τ v) (k : PreservesWeilPairing σ u) : PreservesWeilPairing (τ * σ) (v * u) := by
  intro n n₀ a a'' b b'' ha hb p p'
  obtain ⟨a', q⟩ := exists_labelSymmetry_image u (mul_ne_zero two_ne_zero n₀) a
  obtain ⟨b', q'⟩ := exists_labelSymmetry_image u (mul_ne_zero two_ne_zero n₀) b
  rw [RingAut.mul_apply, k n n₀ a a' b b' ha hb q q', h n n₀ a' a'' b' b'' (q.nsmul_mem_intLattice (by positivity) ha)
    (q'.nsmul_mem_intLattice (by positivity) hb) (p.right q) (p'.right q')]

private theorem PreservesWeilPairing.inv_of_mul_eq_one (h : PreservesWeilPairing σ u) (one : u * v = 1) : PreservesWeilPairing σ⁻¹ v := by
  intro n n₀ a a' b b' ha hb p p'
  rw [← h n n₀ a' a b' b (p.nsmul_mem_intLattice (by positivity) ha) (p'.nsmul_mem_intLattice (by positivity) hb) (p.symm_of_mul_eq_one one) (p'.symm_of_mul_eq_one one)]
  exact σ.symm_apply_apply _

theorem PreservesWeilPairing.exists_two_sided_inverse2 (h : PreservesWeilPairing σ u) : ∃ v, u * v = 1 ∧ v * u = 1 := by
  have inj : Function.Injective u := (injective_iff_map_eq_zero u).2 fun y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, n₀, hn⟩ := RationalLattice.exists_int_matrix_multiple a
    have m₀ := mul_ne_zero two_ne_zero n₀
    obtain ⟨a', p⟩ := exists_labelSymmetry_image u m₀ a
    have k : ∀ x : RatCharSpace (Fin g), (2 * n) • (((2 * n : ℕ) : ℚ)⁻¹ • x : RatCharSpace (Fin g)) = x := fun x => by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m₀)]
    have mem : a' ∈ intLattice _ := by
      rw [← QuotientAddGroup.eq_zero_iff, ← k a', QuotientAddGroup.mk_nsmul, ← show _ = _ from p, ← map_nsmul,
        ← QuotientAddGroup.mk_nsmul, k, hy]
    have int : ∀ b ∈ intLattice _, hyPolar a b ∈ AddSubgroup.zmultiples 1 := fun b hb => by
      obtain ⟨b', q⟩ := exists_labelSymmetry_image u m₀ b
      obtain ⟨s, -, hs, -⟩ := RationalLattice.lattice_pairing_and_dot_integral mem (one_smul ℕ b' ▸ q.nsmul_mem_intLattice m₀ (nsmul_mem hb 1))
      have e := h n n₀ a a' b b' hn (nsmul_mem hb n) p q
      obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.1 (show ex ((hyPolar a b : ℚ) + (hyPolar a b : ℚ)) = 1 from σ.injective (by
        rw [ex_add2, map_mul, e, hs, ← ex_add2, ← two_mul, Rat.cast_intCast, ex_two_mul_int, map_one]))
      refine ⟨z, (zsmul_one z).trans (Rat.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_))⟩
      rw [Rat.cast_intCast]
      linear_combination -hz
    have unit : ∀ i, (Pi.single i 1 : Fin g → ℚ) ∈ AddSubgroup.pi Set.univ fun _ => AddSubgroup.zmultiples 1 :=
      fun i => AddSubgroup.single_mem_pi i _ |>.2 fun _ => AddSubgroup.mem_zmultiples 1
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨fun i _ => ?_, fun i _ => ?_⟩
    · simpa [hyPolar] using int (0, Pi.single i 1) ⟨zero_mem _, unit i⟩
    · simpa [hyPolar] using int (Pi.single i 1, 0) ⟨unit i, zero_mem _⟩
  have hSurjective : Function.Surjective u := fun y => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, n₀, hn⟩ := RationalLattice.exists_int_matrix_multiple a
    exact (((diagonalEqualizer.stepFiber.quotient_torsion_finite_and_card_le (g := g) n₀).1.injOn_iff_bijOn_of_mapsTo (f := u) fun y (hy : n • y = 0) =>
      show n • u y = 0 by rw [← map_nsmul, hy, map_zero]).1 inj.injOn).surjOn
        ((QuotientAddGroup.eq_zero_iff _).2 hn : n • (a : RatTorsionQuotient g) = 0) |>.imp fun _ => And.right
  let e := AddEquiv.ofBijective u ⟨inj, hSurjective⟩
  exact ⟨e.symm.toAddMonoidHom, AddMonoidHom.ext e.apply_symm_apply, AddMonoidHom.ext e.symm_apply_apply⟩

private theorem ex_finset_sum {I : Type} (s : Finset I) (x : I → ℚ) : ex (∑ i ∈ s, x i : ℚ) = ∏ i ∈ s, ex (x i) := by
  simp only [ex, Rat.cast_sum, Finset.mul_sum, Complex.exp_sum]

private theorem exists_product_theta_system_bound {h : ℕ} {I : Type} [Fintype I] [DecidableEq I] [MulAction (RingAut ℂ) I]
    (ε : Fin h ≃ Fin g × I) {Ω : I → Matrix (Fin g) (Fin g) ℂ} (hPos22 : ∀ i, CellAssignment (Ω i))
    (m : RingAut ℂ → I → AddMonoid.End (RatTorsionQuotient g)) (one : ∀ i, m 1 i = 1)
    (mul : ∀ σ τ i, m (σ * τ) i = m σ i * m τ (σ⁻¹ • i)) (pair : ∀ σ i, PreservesWeilPairing σ (m σ i))
    {F : I → V (Fin g) → ℂ} (F₀ : ∀ i, F i ≠ 0) (form : ∀ i, IsLatticeSection (Ω i) (intLattice _) (2 ^ 2) (F i))
    (conj : ∀ σ i, ∃ G, IsLatticeSection (Ω i) (intLattice _) (2 ^ 2) G ∧ ConjugatesThetaValues σ (m σ i) (F (σ⁻¹ • i)) G) :
    ∃ Y : ArithmeticThetaSystem h 1 ⊤,
      {y : I → RatTorsionQuotient g | ∀ σ i, m σ i (y (σ⁻¹ • i)) = y i}.encard ≤ Y.fix_target_keys.encard := by
  obtain ⟨Q, hQ⟩ := exists_quotient_blockComponent_equiv ε
  obtain ⟨A, hA⟩ : ∃ A : RingAut ℂ → AddMonoid.End (RatTorsionQuotient h), ∀ σ y i, Q (A σ y) i = m σ i (Q y (σ⁻¹ • i)) :=
    ⟨fun σ => Q.symm.toAddMonoidHom.comp ((AddMonoidHom.pi fun i => (m σ i).comp
      (Pi.evalAddMonoidHom (fun _ => RatTorsionQuotient g) (σ⁻¹ • i))).comp Q.toAddMonoidHom),
      fun σ y i => congrFun (Q.apply_symm_apply _) i⟩
  have hSymmetry : ∀ {σ n a a'}, HasLabelSymmetry (A σ) n a a' → ∀ i,
      HasLabelSymmetry (m σ i) n (blockComponent ε (σ⁻¹ • i) a) (blockComponent ε i a') := fun {σ n a a'} p i => by
    have := hA σ ((n : ℚ)⁻¹ • a : RatCharSpace (Fin h)) i
    rw [show _ = _ from p, hQ, hQ] at this
    exact this.symm
  have mem : ∀ {n : ℕ} {a}, n • a ∈ intLattice (Fin h) → ∀ i, n • blockComponent ε i a ∈ intLattice (Fin g) := fun k i =>
    ⟨fun _ _ => k.1 _ trivial, fun _ _ => k.2 _ trivial⟩
  choose G hG carry using conj
  refine ⟨⟨blockPeriodMatrix ε Ω, intLattice _, ⟨⟨fun σ => A σ, AddMonoidHom.ext fun y => Q.injective (funext fun i => ?_)⟩,
    fun σ τ => AddMonoidHom.ext fun y => Q.injective (funext fun i => ?_)⟩, cellAssignment_blockPeriodMatrix ε hPos22, one_ne_zero,
    le_rfl, fun l hl => nsmul_mem hl 1, fun σ a b => ?_, fun σ => ⟨2, two_ne_zero, _, prod_blockComponent_ne_zero ε F₀, _,
      isLatticeSection_prod_blockComponent ε form, isLatticeSection_prod_blockComponent ε (hG σ), fun a => ?_⟩⟩,
    Set.encard_le_encard_of_injOn (f := Q.symm) (fun y hy σ => Q.injective (funext fun i => ?_)) Q.symm.injective.injOn⟩
  · exact (hA 1 y i).trans (by rw [one, inv_one, one_smul]; rfl)
  · refine (hA (σ * τ) y i).trans (Eq.trans ?_ (hA σ (A τ y) i).symm)
    rw [hA, mul, _root_.mul_inv_rev, mul_smul]
    rfl
  · obtain ⟨n, n₀, ha⟩ := RationalLattice.exists_int_matrix_multiple a
    obtain ⟨k, k₀, hb⟩ := RationalLattice.exists_int_matrix_multiple b
    refine ⟨2 * (n * k), by positivity, fun a' b' p q => ?_⟩
    rw [ratSymp_eq_sum_blockComponent ε, ratSymp_eq_sum_blockComponent ε, ex_finset_sum, ex_finset_sum, map_prod, ← Equiv.prod_comp (MulAction.toPerm σ.1⁻¹)]
    exact Finset.prod_congr rfl fun i _ => pair σ i _ (by positivity) _ _ _ _
      (mem (mul_nsmul a n k ▸ nsmul_mem ha k) _) (mem (mul_smul n k b ▸ nsmul_mem hb n) _) (hSymmetry p i) (hSymmetry q i)
  · obtain ⟨n, n₀, ha⟩ := RationalLattice.exists_int_matrix_multiple a
    refine ⟨2 * n, by positivity, fun a' p => ?_⟩
    rw [map_prod, ← Equiv.prod_comp (MulAction.toPerm σ.1⁻¹)]
    exact Finset.prod_congr rfl fun i _ => carry σ i n n₀ _ _ (mem ha _) (hSymmetry p i)
  · exact (hA σ _ i).trans (by rw [Q.apply_symm_apply, hy])

theorem arithmetic_theta_index_reduction : FullGroupFixedClassReduction := by
  classical
  rintro g Γ ⟨Ω₀, L, α, s₀, k₀, le, ge, pairing, conjugate⟩ index
  obtain rfl : L = intLattice _ := le.antisymm fun l hl => one_smul ℕ l ▸ ge l hl
  set X : ArithmeticThetaSystem g 1 Γ := ⟨Ω₀, _, α, s₀, k₀, le, ge, pairing, conjugate⟩
  have := Subgroup.fintypeOfIndexNeZero index
  choose Ω u hPos22 pair coord using fun i : RingAut ℂ ⧸ Γ => exists_galois_conjugate_section s₀ i.out
  choose v right left using fun i => (pair i).exists_two_sided_inverse2
  have transport : ∀ i F, IsLatticeSection Ω₀ (intLattice _) (2 ^ 2) F →
      ∃ G, IsLatticeSection (Ω i) (intLattice _) (2 ^ 2) G ∧ ConjugatesThetaValues i.out (u i) F G := fun i F hF => by
    obtain ⟨c, -, rfl, -⟩ := X.exists_coord_expansion two_ne_zero even_two hF
    choose G hG carry using fun b : LayeredIndex (Fin g) (2 * 1) => coord i (hpq2 b) (TwistedTheta.nsmul_torsion_rep_mem two_ne_zero b)
    refine ⟨∑ b, i.out (c b) • G b, (latticeSectionSpace _ _ _).sum_mem fun b _ => (latticeSectionSpace _ _ _).smul_mem _ (hG b),
      fun n n₀ a a' ha p => ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun b _ => congrArg _ (carry b n n₀ a a' ha p)
  let γ (σ : RingAut ℂ) (i : RingAut ℂ ⧸ Γ) : Γ := ⟨i.out⁻¹ * (σ * (σ⁻¹ • i).out), QuotientGroup.eq.1 (by
    rw [← smul_eq_mul, MulAction.Quotient.coe_smul_out, smul_inv_smul, QuotientGroup.out_eq'])⟩
  have split : ∀ σ i, i.out * ((γ σ i).1 * (σ⁻¹ • i).out⁻¹) = σ := fun σ i => by simp [γ, mul_assoc]
  obtain ⟨ρ, hρ, -⟩ := X.exists_galois_action two_ne_zero even_two
  have base : IsLatticeSection Ω₀ (intLattice _) (2 ^ 2) (scaledTranslatedTheta Ω₀ 2 0) :=
    X.scaled_theta_is_lattice_section even_two fun l _ => ⟨0, by simp [hyPolar]⟩
  choose F form carry using fun i => transport i _ base
  obtain ⟨Y, hY⟩ := exists_product_theta_system_bound (finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr
    (Finite.equivFinOfCardEq Γ.index_eq_card.symm).symm)) hPos22 (fun σ i => u i * (α (γ σ i) * v (σ⁻¹ • i)))
    (fun i => by rw [show γ 1 i = 1 from Subtype.ext (by simp [γ]), map_one, one_mul, inv_one, one_smul, right])
    (fun σ τ i => by
      rw [show γ (σ * τ) i = γ σ i * γ τ (σ⁻¹ • i) from Subtype.ext (by simp [γ, mul_assoc, mul_smul]), map_mul,
        mul_assoc (u i), mul_assoc (α _) (v _), ← mul_assoc (v _), left, one_mul, _root_.mul_inv_rev, mul_smul,
        mul_assoc])
    (fun σ i => (congrArg (PreservesWeilPairing · _) (split σ i)).mp ((pair i).mul (PreservesWeilPairing.mul
      (fun _ n₀ _ _ _ _ => X.galois_exp_symp n₀) ((pair _).inv_of_mul_eq_one (right _)))))
    (fun i z => scaled_theta_translate_ne_zero s₀ two_ne_zero 0 (eq_zero_of_vanish_on_rational_points s₀ base.1 fun a => by
      obtain ⟨n, n₀, ha⟩ := RationalLattice.exists_int_matrix_multiple a
      obtain ⟨a', p⟩ := exists_labelSymmetry_image (u i) (mul_ne_zero two_ne_zero n₀) a
      exact (map_eq_zero i.out).1 ((carry i n n₀ a a' ha p).trans (congrFun z _)))) form fun σ i =>
    (transport i _ (ρ (γ σ i) ⟨_, base⟩).2).imp fun G k => ⟨k.1, (congrArg (ConjugatesThetaValues · _ _ _) (split σ i)).mp
      (k.2.mul (ConjugatesThetaValues.mul (fun _ n₀ _ _ => X.conj_eval_of_section (ρ (γ σ i) ⟨_, base⟩).2 (hρ _ _) n₀)
        ((carry _).inv_of_mul_eq_one (right _))))⟩
  refine ⟨Y, le_trans ?_ hY⟩
  refine Set.encard_le_encard_of_injOn (f := fun y i => u i y) (fun y hy σ i => congrArg (u i)
    ((congrArg (α _) (DFunLike.congr_fun (left _) y)).trans (hy _))) fun x _ y _ e => ?_
  exact (DFunLike.congr_fun (left default) x).symm.trans ((congrArg (v default) (congrFun e default)).trans
    (DFunLike.congr_fun (left default) y))

end PeriodLatticeRealization
