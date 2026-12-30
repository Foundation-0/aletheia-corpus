import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Statement

open Filter
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.WittJets AbcFoundations.JetTheory AbcNumberFields.DegreeFree

namespace OrbitCongrAll

section Witt
variable {A : Type} [CommRing A]

private def augment (A : Type) [CommRing A] : IntMonoidRing A →ₐ[ℤ] A := MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem augment_bracket (t : A) : augment A (br t) = t := by simp [augment, br]

private theorem addHom_ext_bracket {B : Type} [AddCommGroup B] (f g : IntMonoidRing A →+ B) (h : ∀ t, f (br t) = g (br t))
    (χ : IntMonoidRing A) : f χ = g χ := by
  induction χ using MonoidAlgebra.induction_on with
  | of t => exact h t
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul z _ hx => rw [map_zsmul, map_zsmul, hx]

private def bracketQuot (A : Type) [CommRing A] : A →+ IntMonoidRing A ⧸ idl A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (br t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact iota_mem_augmentationIdeal s t

private theorem mem_ideal_of_augmentation_eq_zero {χ : IntMonoidRing A} (h : augment A χ = 0) : χ ∈ idl A := by
  have key : Ideal.Quotient.mk (idl A) χ = bracketQuot A (augment A χ) :=
    addHom_ext_bracket (Ideal.Quotient.mk (idl A) : IntMonoidRing A →+ IntMonoidRing A ⧸ idl A)
      ((bracketQuot A).comp (augment A : IntMonoidRing A →+ A)) (fun t => by
        change Ideal.Quotient.mk (idl A) (br t) = bracketQuot A (augment A (br t))
        rw [augment_bracket]
        rfl) χ
  rw [← Ideal.Quotient.eq_zero_iff_mem, key, h, map_zero]

variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]

omit [Fact p.Prime] [PerfectRing A p] in
private theorem natCast_mem_augmentationIdeal₂ : (p : IntMonoidRing A) ∈ idl A :=
  mem_ideal_of_augmentation_eq_zero (by rw [map_natCast, CharP.cast_eq_zero])

private theorem augmentationIdeal_le_sq_sup₂ : idl A ≤ idl A * idl A ⊔ Ideal.span {(p : IntMonoidRing A)} := by
  have hp : p.Prime := Fact.out
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (br a) (br b)
  obtain ⟨v, hv⟩ := exists_add_pow_prime_eq hp (io a b) (br (a + b))
  have hsum : io a b + br (a + b) = br a + br b := by rw [io, sub_add_cancel]
  have key : io (frobenius A p a) (frobenius A p b) =
      io a b ^ p + p * (io a b * br (a + b) * v - br a * br b * u) := by
    rw [io, ← map_add]
    simp only [frobenius_def, bracket_pow₂]
    rw [hsum] at hv
    linear_combination hv - hu
  rw [key]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [← sq]
  exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (iota_mem_augmentationIdeal a b) p)

private theorem augmentationIdeal_le_pow_sup₂ (n : ℕ) : idl A ≤ idl A ^ n ⊔ Ideal.span {(p : IntMonoidRing A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (augmentationIdeal_le_sq_sup₂ p).trans (sup_le ((Ideal.mul_mono_left ih).trans ?_) le_sup_right)
    rw [Ideal.sup_mul, pow_succ]
    exact sup_le_sup_left Ideal.mul_le_left _

omit [CharP A p] [PerfectRing A p] in
private theorem theta_coeff_zero (χ : IntMonoidRing A) : (theta p A χ).coeff 0 = augment A χ :=
  addHom_ext_bracket ((WittVector.constantCoeff : WittVector p A →+* A).toAddMonoidHom.comp
    (theta p A : IntMonoidRing A →+ WittVector p A)) (augment A : IntMonoidRing A →+ A) (fun t => by
      change (theta p A (br t)).coeff 0 = augment A (br t)
      rw [theta_bracket_eq_teichmuller, augment_bracket, WittVector.teichmuller_coeff_zero]) χ

private theorem dvd_theta_of_mem {n : ℕ} {χ : IntMonoidRing A} (h : χ ∈ idl A ^ n) :
    (p : WittVector p A) ^ n ∣ theta p A χ := by
  have h₁ : (idl A).map (theta p A) ≤ Ideal.span {(p : WittVector p A)} := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, t, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero, theta_coeff_zero]
    simp [io, augment_bracket]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono h₁ n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

theorem mem_of_dvd_theta {n : ℕ} {χ : IntMonoidRing A} (h : (p : WittVector p A) ^ n ∣ theta p A χ) :
    χ ∈ idl A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hχ : χ ∈ idl A := by
      refine mem_ideal_of_augmentation_eq_zero ?_
      rw [← theta_coeff_zero p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero, Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (augmentationIdeal_le_pow_sup₂ p (n + 1) hχ)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_add, dvd_add_right (dvd_theta_of_mem p ha), map_mul, map_natCast] at h
    obtain ⟨w, hw⟩ := h
    have hψ : theta p A ψ = (p : WittVector p A) ^ n * w := by
      refine sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ ?_)
      linear_combination hw
    refine add_mem ha ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul (ih ⟨w, hψ⟩) (natCast_mem_augmentationIdeal₂ p)

end Witt

section Swap
variable {p m : ℕ}

def swapIndicesAut (a b : ℕ) : FinitaryGLZModPow p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun l hl => by
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]⟩

theorem swapIndicesAut_apply (a b : ℕ) (v : AA p m) (l : ℕ) : (swapIndicesAut a b : FinitaryGLZModPow p m).1 v l = v (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ v l = _
  rw [Finsupp.equivMapDomain_apply, Equiv.symm_swap]

theorem swapIndicesAut_basisVector (a b l : ℕ) : (swapIndicesAut a b : FinitaryGLZModPow p m).1 (eA l) = eA (Equiv.swap a b l) := by
  change Finsupp.equivMapDomain _ _ = _
  rw [Finsupp.equivMapDomain_single]

variable {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb

theorem swap_eq_zero_iff (l : ℕ) : Equiv.swap a b l = 0 ↔ l = 0 := by
  constructor
  · intro h
    by_contra hl
    rcases eq_or_ne l a with rfl | h₁
    · rw [Equiv.swap_apply_left] at h; exact hb h
    rcases eq_or_ne l b with rfl | h₂
    · rw [Equiv.swap_apply_right] at h; exact ha h
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂] at h; exact hl h
  · rintro rfl
    exact Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm

theorem swapIndicesAut_zero (v : AA p m) : (swapIndicesAut a b : FinitaryGLZModPow p m).1 v 0 = v 0 := by
  rw [swapIndicesAut_apply, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]

theorem swapIndicesAut_basisVector_zero : (swapIndicesAut a b : FinitaryGLZModPow p m).1 (eA 0) = eA 0 := by
  rw [swapIndicesAut_basisVector, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]

theorem swapIndicesAut_mul_shear (u : AA p m) :
    swapIndicesAut a b * basisShear 0 u = basisShear 0 ((swapIndicesAut a b : FinitaryGLZModPow p m).1 u) * swapIndicesAut a b := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  rw [Subgroup.coe_mul, Subgroup.coe_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply]
  have e : (swapIndicesAut a b : FinitaryGLZModPow p m).1 (u.erase 0) = ((swapIndicesAut a b : FinitaryGLZModPow p m).1 u).erase 0 := by
    ext l
    rw [swapIndicesAut_apply, Finsupp.erase_apply, Finsupp.erase_apply, swapIndicesAut_apply]
    by_cases hl : l = 0
    · rw [ite_eq_left hl, ite_eq_left ((swap_eq_zero_iff ha hb l).2 hl)]
    · rw [ite_eq_right hl, ite_eq_right (mt (swap_eq_zero_iff ha hb l).1 hl)]
  rw [basisShear_apply, basisShear_apply, map_add, map_smul, e, swapIndicesAut_zero ha hb]

theorem grMap_swapIndicesAut : GrMap (swapIndicesAut a b : FinitaryGLZModPow p m) (Finsupp.single 0 1) (Finsupp.single 0 1) := fun c => by
  have e : (swapIndicesAut a b : FinitaryGLZModPow p m).1.toLinearMap =
      Finsupp.lmapDomain (ZMod (p ^ (m + 1))) (ZMod (p ^ (m + 1))) (Equiv.swap a b) := by
    refine Finsupp.lhom_ext fun l r => ?_
    change Finsupp.equivMapDomain _ _ = _
    rw [Finsupp.equivMapDomain_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [mv, onW, e, Finsupp.lmapDomain_supported]
  congr 1
  ext l
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [← hk]
    by_cases h : k = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (mt (swap_eq_zero_iff ha hb k).1 h)]
  · intro hl
    refine ⟨Equiv.swap a b l, ?_, Equiv.swap_apply_self _ _ _⟩
    rw [← hl]
    by_cases h : l = 0
    · rw [h, Equiv.swap_apply_of_ne_of_ne ha.symm hb.symm]
    · rw [Finsupp.single_eq_of_ne (mt (swap_eq_zero_iff ha hb l).1 h), Finsupp.single_eq_of_ne h]
end Swap

section Move
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ) {ι : Type} {a b : ℕ}
  (ha : a ≠ 0) (hb : b ≠ 0)
include ha hb

theorem a_swapIndicesAut_mul_gam (u : AA p m) (D : ℕ) (t : Kb p) :
    X.a (swapIndicesAut a b) * X.gam 0 u D t = X.gam 0 ((swapIndicesAut a b : FinitaryGLZModPow p m).1 u) D t * X.a (swapIndicesAut a b) := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [ExactModuleSystem.gam_zero, ExactModuleSystem.gam_zero, mul_one, one_mul]
  · have c := WordInduction.commute_tor X (grMap_swapIndicesAut (p := p) (m := m) ha hb) D t
    have hS : X.a (swapIndicesAut a b) * X.a (basisShear 0 u) = X.a (basisShear 0 ((swapIndicesAut a b : FinitaryGLZModPow p m).1 u)) * X.a (swapIndicesAut a b) := by
      rw [← map_mul, ← map_mul, swapIndicesAut_mul_shear ha hb]
    rw [ExactModuleSystem.gam, ExactModuleSystem.gam, dite_eq_right t.ne_zero, dite_eq_right t.ne_zero, Units.mk0_val, map_inv]
    set A := X.a (swapIndicesAut a b)
    set T := ofUnit ((X.nl 0).tor p D t)
    have cT : A * T = T * A := c.eq
    have cTi : A * T⁻¹ = T⁻¹ * A := c.inv_right.eq
    calc A * (T⁻¹ * X.a (basisShear 0 u) * T) = (A * T⁻¹) * X.a (basisShear 0 u) * T := by simp only [mul_assoc]
      _ = T⁻¹ * (A * X.a (basisShear 0 u)) * T := by rw [cTi]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (basisShear 0 ((swapIndicesAut a b : FinitaryGLZModPow p m).1 u)) * (A * T) := by rw [hS]; simp only [mul_assoc]
      _ = T⁻¹ * X.a (basisShear 0 ((swapIndicesAut a b : FinitaryGLZModPow p m).1 u)) * T * A := by rw [cT]; simp only [mul_assoc]

theorem act_swapIndicesAut_mul_wordMap (D : ℕ) (w : List (AA p m × Kb p)) :
    X.a (swapIndicesAut a b) * X.gw D w =
      X.gw D (w.map fun l => ((swapIndicesAut a b : FinitaryGLZModPow p m).1 l.1, l.2)) * X.a (swapIndicesAut a b) := by
  induction w with
  | nil => simp [ExactModuleSystem.gw]
  | cons l w ih =>
    simp only [ExactModuleSystem.gw, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, a_swapIndicesAut_mul_gam X ha hb, mul_assoc, ih, mul_assoc]

theorem a_swapIndicesAut_zeta : X.a (swapIndicesAut a b) • X.ζ (sp (eA 0)) = X.ζ (sp (eA 0)) := by
  rw [X.a_zeta _ (isAdmissibleModule_span _), map_span_singleton₂, swapIndicesAut_basisVector_zero ha hb]

theorem swapIndicesAut_smul_wordPoint (w : WittWord p m ι) (D : ℕ) (i : ι) :
    X.a (swapIndicesAut a b) • X.pf w D i = X.pf (w.map fun l => ((swapIndicesAut a b : FinitaryGLZModPow p m).1 l.1, l.2)) D i := by
  rw [ExactModuleSystem.pf, ExactModuleSystem.pf, ExactModuleSystem.pw, ExactModuleSystem.pw, ← mul_smul, act_swapIndicesAut_mul_wordMap X ha hb, mul_smul, a_swapIndicesAut_zeta X ha hb]
  simp [WittWord.at, List.map_map, Function.comp_def]

omit ha hb in
theorem fs_map_swapIndicesAut (w : WittWord p m ι) :
    fs (w.map fun l => ((swapIndicesAut a b : FinitaryGLZModPow p m).1 l.1, l.2)) =
      Finsupp.mapRange.addMonoidHom (swapIndicesAut a b : FinitaryGLZModPow p m).1.toLinearMap.toAddMonoidHom (fs w) := by
  induction w with
  | nil => simp [fs]
  | cons l w ih =>
    rw [List.map_cons, fs_cons, fs_cons, ih, map_add, Finsupp.mapRange.addMonoidHom_apply,
      Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
    rfl

theorem act_swapIndicesAut_sumPoint_sim (x : FormalSum p m ι) :
    Sim p (fun D i => X.a (swapIndicesAut a b) • X.px x D i)
      (X.px (Finsupp.mapRange.addMonoidHom (swapIndicesAut a b : FinitaryGLZModPow p m).1.toLinearMap.toAddMonoidHom x)) :=
  (Sim.of_eq fun D i => by rw [ExactModuleSystem.px, swapIndicesAut_smul_wordPoint X ha hb]).trans
    ((X.wordProduct_sim_formalSumProduct _).trans (Sim.of_eq fun D i => by rw [fs_map_swapIndicesAut, fs_wd]))
end Move

theorem sumPoint_sim_zero_of_mem_augmentation_pow {p m : ℕ} [Fact p.Prime] {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ) {ι : Type} {a : ℕ}
    (ha : a ≠ 0) {δ : IntMonoidRing (ι → Kb p)} (hδ : δ ∈ idl (ι → Kb p) ^ (m + 1)) :
    Sim p (X.px (sm δ (eA a))) (X.px (0 : FormalSum p m ι)) := by
  have hm : Finsupp.mapRange.addMonoidHom (swapIndicesAut 1 a : FinitaryGLZModPow p m).1.toLinearMap.toAddMonoidHom (sm δ (eA 1)) =
      sm δ (eA a) := by
    ext1 t
    rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply, formalSmul_apply, formalSmul_apply]
    change (swapIndicesAut 1 a : FinitaryGLZModPow p m).1 (δ.coeff t • eA 1) = _
    rw [map_zsmul, swapIndicesAut_basisVector, Equiv.swap_apply_left]
  have h₁ := (X.px_sm_sim_of_sub_mem_ideal_pow (χ := δ) (χ' := 0) (by rwa [sub_zero])).smul fun _ _ => X.a (swapIndicesAut 1 a)
  rw [formalSmul_zero] at h₁
  have h₂ := act_swapIndicesAut_sumPoint_sim X one_ne_zero ha (sm δ (eA 1))
  rw [hm] at h₂
  refine h₂.symm.trans (h₁.trans (Sim.of_eq fun D i => ?_))
  rw [ExactModuleSystem.formalPoint_zero, a_swapIndicesAut_zeta X one_ne_zero ha]

section Words
variable {p m : ℕ} [Fact p.Prime]

def rootFamily (p : ℕ) [Fact p.Prime] : Kb p →+* (ℕ → Kb p) :=
  RingHom.pi fun i => ((iterateFrobeniusEquiv (Kb p) p i).symm : Kb p ≃+* Kb p).toRingHom

def familyWord (u : List (AA p m × Kb p)) : WittWord p m ℕ := u.map fun l => (l.1, rootFamily p l.2)

theorem wordPoint_rootWord_eq_familyWord {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ) (D : ℕ) (u : List (AA p m × Kb p)) :
    X.pw D (rootWord D u) = X.pf (familyWord u) D D := by
  simp only [ExactModuleSystem.pf, WittWord.at, familyWord, rootWord, List.map_map, Function.comp_def]
  rfl

def nameSum (a : ℕ) (u : List (AA p m × Kb p)) : IntMonoidRing (ℕ → Kb p) :=
  (u.map fun l => (((l.1 a).val : ℕ) : ℤ) • br (rootFamily p l.2)).sum

theorem sum_val_smul_basis (S : Finset ℕ) (w : AA p m) (hS : ∀ a, w a ≠ 0 → a ∈ S) :
    ∑ a ∈ S, (((w a).val : ℕ) : ℤ) • (eA a : AA p m) = w := by
  ext k
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k ∈ S
  · rw [Finset.sum_eq_single k (fun a _ hak => by rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hak),
      smul_zero]) (fun h => absurd hk h), Finsupp.smul_apply, Finsupp.single_eq_same]
    simp
  · rw [Finset.sum_eq_zero fun a ha => by
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun e => hk (by rw [e]; exact ha)), smul_zero]]
    by_contra h
    exact hk (hS k (Ne.symm h))

theorem fs_familyWord (S : Finset ℕ) (u : List (AA p m × Kb p)) (hS : ∀ l ∈ u, ∀ a, l.1 a ≠ 0 → a ∈ S) :
    fs (familyWord u) = ∑ a ∈ S, sm (nameSum a u) (eA a) := by
  induction u with
  | nil => simp [familyWord, fs, nameSum, formalSmul_zero]
  | cons l u ih =>
    have e : familyWord (l :: u) = (l.1, rootFamily p l.2) :: familyWord u := rfl
    rw [e, fs_cons, ih fun l' hl' => hS l' (List.mem_cons_of_mem _ hl')]
    simp only [nameSum, List.map_cons, List.sum_cons, formalSmul_add, Finset.sum_add_distrib, sm_zsmul_br_eq_single]
    rw [← Finsupp.single_finsetSum, sum_val_smul_basis S l.1 (hS l List.mem_cons_self)]

theorem theta_nameSum (a : ℕ) (u : List (AA p m × Kb p)) :
    theta p (ℕ → Kb p) (nameSum a u) = WittVector.map (rootFamily p) (wordVec u a) := by
  induction u with
  | nil => simp [nameSum, wordVec]
  | cons l u ih =>
    have e : wordVec (l :: u) = WittVector.teichmuller p l.2 • liftVec l.1 + wordVec u := by
      simp [wordVec]
    simp only [nameSum, List.map_cons, List.sum_cons, map_add] at ih ⊢
    rw [ih, e, Finsupp.add_apply, map_add, map_zsmul, theta_bracket_eq_teichmuller, Finsupp.smul_apply, liftVec, Finsupp.mapRange_apply,
      smul_eq_mul, map_mul, WittVector.map_teichmuller, map_natCast, zsmul_eq_mul, Int.cast_natCast, mul_comm]
end Words

private theorem perfectRing_family (p : ℕ) [Fact p.Prime] : PerfectRing (ℕ → Kb p) p :=
  ⟨(PerfectRing.bijective_frobenius (R := Kb p) (p := p)).comp_left⟩

theorem nameSum_sub_mem {p m : ℕ} [Fact p.Prime] {u u' : List (AA p m × Kb p)}
    (h : (wordVec u).Congr (m + 1) (wordVec u')) (a : ℕ) :
    nameSum a u - nameSum a u' ∈ idl (ℕ → Kb p) ^ (m + 1) := by
  have := perfectRing_family p
  refine mem_of_dvd_theta p ?_
  obtain ⟨c, hc⟩ := h a
  refine ⟨WittVector.map (rootFamily p) c, ?_⟩
  rw [map_sub, theta_nameSum, theta_nameSum, ← map_sub, hc, map_mul, map_pow, map_natCast]

section Absorb
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ) {ι : Type}

theorem sumPoint_add_sim_of_mem_augmentation_pow (z : FormalSum p m ι) {a : ℕ} (ha : a ≠ 0) {δ : IntMonoidRing (ι → Kb p)}
    (hδ : δ ∈ idl (ι → Kb p) ^ (m + 1)) : Sim p (X.px (z + sm δ (eA a))) (X.px z) :=
  (X.gx_smul_px_sim_px_add z _).symm.trans (((sumPoint_sim_zero_of_mem_augmentation_pow X ha hδ).smul fun D i => X.gx z D i).trans
    ((X.gx_smul_px_sim_px_add z 0).trans (Sim.of_eq fun D i => by rw [add_zero])))

theorem sumPoint_add_sum_sim_of_mem_augmentation_pow (z : FormalSum p m ι) (S : Finset ℕ) (δ : ℕ → IntMonoidRing (ι → Kb p))
    (h : ∀ a ∈ S, a ≠ 0 ∧ δ a ∈ idl (ι → Kb p) ^ (m + 1)) :
    Sim p (X.px (z + ∑ a ∈ S, sm (δ a) (eA a))) (X.px z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Sim.refl _
  | insert b S hb ih =>
    rw [Finset.sum_insert hb, add_comm (sm _ _), ← add_assoc]
    obtain ⟨h₀, h₁⟩ := h b (Finset.mem_insert_self _ _)
    exact (sumPoint_add_sim_of_mem_augmentation_pow X _ h₀ h₁).trans (ih fun a ha => h a (Finset.mem_insert_of_mem ha))
end Absorb

end OrbitCongrAll

open OrbitCongrAll in
theorem orbitCongrAll : OrbitCongrAll := by
  classical
  intro p _ m Ω κ X _ u u' hu hu' hc
  set S := ((u ++ u').toFinset.biUnion fun l => l.1.support).erase 0
  have hS : ∀ v : List (AA p m × Kb p), (∀ l ∈ v, l.1 0 = 0) → (∀ l ∈ v, l ∈ u ++ u') →
      ∀ l ∈ v, ∀ a, l.1 a ≠ 0 → a ∈ S := fun v h0 hv l hl a ha =>
    Finset.mem_erase.2 ⟨fun e => ha (e ▸ h0 l hl),
      Finset.mem_biUnion.2 ⟨l, List.mem_toFinset.2 (hv l hl), Finsupp.mem_support_iff.2 ha⟩⟩
  have e : fs (familyWord u) = fs (familyWord u') + ∑ a ∈ S, sm (nameSum a u - nameSum a u') (eA a) := by
    rw [fs_familyWord S u (hS u hu fun l hl => List.mem_append_left _ hl),
      fs_familyWord S u' (hS u' hu' fun l hl => List.mem_append_right _ hl), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sub_eq_add_neg, formalSmul_add, formalSmul_neg]
    abel
  have near := sumPoint_add_sum_sim_of_mem_augmentation_pow X (fs (familyWord u')) S _ fun a ha =>
    ⟨Finset.ne_of_mem_erase ha, nameSum_sub_mem hc a⟩
  rw [← e] at near
  obtain ⟨c, hc⟩ := ((X.wordProduct_sim_formalSumProduct _).trans near).trans (X.wordProduct_sim_formalSumProduct _).symm
  exact ⟨c, hc.mono fun D hD => by rw [wordPoint_rootWord_eq_familyWord, wordPoint_rootWord_eq_familyWord]; exact hD D⟩

end AbcNumberFields.DegreeFree.Continued
