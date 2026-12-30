module

public import AbcConjecture.Foundations.WittJets.LevelOperators.BaseRelation
import AbcConjecture.Foundations.WittJets.LevelOperators.WeightClosure.InductionStep

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone AbcFoundations.JetTheory
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} (X : ExactModuleSystem m Ω κ) {ι : Type}

private def polynomialEquivNames (p m : ℕ) : (ZMod (p ^ (m + 1)))[X] ≃ₗ[ZMod (p ^ (m + 1))] AA p m := (basisMonomials _).repr

omit [Fact p.Prime] in
private theorem polynomialEquivNames_X_pow (l : ℕ) : polynomialEquivNames p m (Polynomial.X ^ l) = eA l := by
  rw [← monomial_one_right_eq_X_pow]
  exact (basisMonomials _).repr_self l

omit [Fact p.Prime] in
private theorem polynomialEquivNames_X_mul (f : (ZMod (p ^ (m + 1)))[X]) :
    polynomialEquivNames p m (Polynomial.X * f) = renameBasis p m (· + 1) (polynomialEquivNames p m f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add, map_add, map_add, map_add, hf, hg]
  | monomial l c =>
    simp only [← smul_X_eq_monomial, mul_smul_comm, ← pow_succ', _root_.map_smul, polynomialEquivNames_X_pow, rename_eA]

private def augmentationIdeal₂ (p m : ℕ) : Ideal (ZMod (p ^ (m + 1)))[X] :=
  Ideal.span {Polynomial.X - 1, (p : (ZMod (p ^ (m + 1)))[X])}

omit [Fact p.Prime] in
private theorem X_sub_one_mem : Polynomial.X - 1 ∈ augmentationIdeal₂ p m := Ideal.subset_span (by simp)

omit [Fact p.Prime] in
private theorem p_mem : (p : (ZMod (p ^ (m + 1)))[X]) ∈ augmentationIdeal₂ p m := Ideal.subset_span (by simp)

omit [Fact p.Prime] in
private theorem pow_sub_one_mem : Polynomial.X ^ p ^ m - 1 ∈ augmentationIdeal₂ p m ^ (m + 1) := by
  simpa using SModEq.sub_mem.1 (SModEq.pow_pow_add_one p_mem (SModEq.sub_mem.2 X_sub_one_mem) m)

omit [Fact p.Prime] in
private theorem eval_one_of_mem {f : (ZMod (p ^ (m + 1)))[X]} (h : f ∈ augmentationIdeal₂ p m ^ (m + 1)) : f.eval 1 = 0 := by
  have le : (augmentationIdeal₂ p m).map (evalRingHom 1) ≤ Ideal.span {(p : ZMod (p ^ (m + 1)))} := by
    rw [augmentationIdeal₂, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, rfl | rfl, rfl⟩ <;> simp
  have hm := Ideal.mem_map_of_mem (evalRingHom 1) h
  rw [Ideal.map_pow] at hm
  have h0 := Ideal.pow_right_mono le (m + 1) hm
  rwa [Ideal.span_singleton_pow, ← Nat.cast_pow, ZMod.natCast_self, Ideal.span_singleton_zero, Ideal.mem_bot] at h0

private theorem exists_formalWord (n : ℕ) {f : (ZMod (p ^ (m + 1)))[X]} (hf : f ∈ augmentationIdeal₂ p m ^ n) :
    ∃ G : Sm p m, X.IsFineForWeight Nat.cast G ∧ polynomialEquivNames p m f ∈ G ∧ ∀ v ∈ G, (polynomialEquivNames p m).symm v ∈ augmentationIdeal₂ p m ^ n := by
  induction n generalizing f with
  | zero =>
    exact ⟨_, .isFineForWeight_coordSpan_finset (polynomialEquivNames p m f).support, (Finsupp.mem_supported _ _).2 subset_rfl, fun _ _ => by simp⟩
  | succ n ih =>
    have hX : ∀ g, (renameBasis p m (· + 1) - LinearMap.id : AA p m →ₗ[_] _) (polynomialEquivNames p m g) =
        polynomialEquivNames p m ((Polynomial.X - 1) * g) := fun g => by
      rw [sub_mul, one_mul, map_sub, polynomialEquivNames_X_mul]; rfl
    have hp : ∀ g, ((p : ZMod (p ^ (m + 1))) • LinearMap.id (R := ZMod (p ^ (m + 1)))) (polynomialEquivNames p m g) =
        polynomialEquivNames p m (p * g) := fun g => by
      rw [← nsmul_eq_mul, map_nsmul, LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul]
    rw [pow_succ' (augmentationIdeal₂ p m)] at hf
    conv at hf => enter [1, 1]; rw [augmentationIdeal₂, Ideal.span_insert]
    rw [Ideal.sup_mul] at hf
    obtain ⟨_, h₁, _, h₂, rfl⟩ := Submodule.mem_sup.1 hf
    obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.1 h₁
    obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 h₂
    obtain ⟨G, hG, yG, GI⟩ := ih hy
    obtain ⟨G', hG', zG, GI'⟩ := ih hz
    have sub : ∀ v ∈ G ⊔ G', (polynomialEquivNames p m).symm v ∈ augmentationIdeal₂ p m ^ n := fun v hv => by
      obtain ⟨u, hu, u', hu', rfl⟩ := Submodule.mem_sup.1 hv
      exact map_add (polynomialEquivNames p m).symm u u' ▸ add_mem (GI u hu) (GI' u' hu')
    refine ⟨_, (hG.sup hG').step, ?_, fun v hv => ?_⟩
    · rw [map_add, ← hX, ← hp]
      exact Submodule.add_mem_sup ⟨_, Submodule.mem_sup_left yG, rfl⟩ ⟨_, Submodule.mem_sup_right zG, rfl⟩
    · obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
      rw [← (polynomialEquivNames p m).apply_symm_apply u, ← (polynomialEquivNames p m).apply_symm_apply u', hX, hp, ← map_add,
        LinearEquiv.symm_apply_apply, pow_succ' (augmentationIdeal₂ p m)]
      exact add_mem (Ideal.mul_mem_mul X_sub_one_mem (sub u hu)) (Ideal.mul_mem_mul p_mem (sub u' hu'))

private theorem formalWord_line : X.IsFineForWeight Nat.cast (sp (eA (p ^ m) - eA 0)) := by
  have hq : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h0 : (polynomialEquivNames p m).symm (eA 0) = 1 := by rw [← polynomialEquivNames_X_pow, LinearEquiv.symm_apply_apply, pow_zero]
  have h1 : (polynomialEquivNames p m).symm (eA (p ^ m)) = Polynomial.X ^ p ^ m := by
    rw [← polynomialEquivNames_X_pow, LinearEquiv.symm_apply_apply]
  obtain ⟨G, hG, mem, sub⟩ := exists_formalWord X (m + 1) pow_sub_one_mem
  rw [← h0, ← h1, ← map_sub, LinearEquiv.apply_symm_apply] at mem
  convert hG.cut {p ^ m, 0}
  refine le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2
    ⟨mem, sub_mem (eA_mem_onS_of_mem (by simp)) (eA_mem_onS_of_mem (by simp))⟩) fun v hv => ?_
  obtain ⟨hv, hs⟩ := hv
  rw [onS, Finsupp.supported_eq_span_single, Set.image_pair] at hs
  obtain ⟨b, c, rfl⟩ := Submodule.mem_span_pair.1 hs
  have e : b + c = 0 := by
    have h := eval_one_of_mem (sub _ hv)
    rw [map_add, _root_.map_smul, _root_.map_smul, h0, h1] at h
    simpa using h
  exact Submodule.mem_span_singleton.2 ⟨b, by rw [eq_neg_of_add_eq_zero_right e, smul_sub, neg_smul, sub_eq_add_neg]⟩

theorem ExactModuleSystem.moduleWeightFixedProperty_single_line {a : ℕ} {v : AA p m} (h : v a = 1) : X.ModuleWeightFixedProperty (Finsupp.single a 1) (sp v) := by
  have hq : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h₁ : X.ModuleWeightFixedProperty (Finsupp.single (p ^ m) 1) (sp (eA (p ^ m) - eA 0)) := by
    refine .of_smul m ((formalWord_line X).2 _ ((Submodule.span_singleton_le_iff_mem _ _).2 (sub_mem ?_ ?_)))
    · exact eA_mem_onS_of_mem (by simp)
    · exact eA_mem_onS_of_mem (by simp [hq.symm])
  let f : AA p m →ₗ[ZMod (p ^ (m + 1))] AA p m :=
    (Finsupp.lapply (p ^ m)).smulRight (eA a) - (Finsupp.lapply 0).smulRight (v.erase a)
  have f_apply : ∀ u, f u = u (p ^ m) • eA a - u 0 • v.erase a := fun _ => rfl
  have hf : Grd f (Finsupp.single (p ^ m) (1 : ℤ)) (Finsupp.single a (1 : ℤ)) := fun l => by
    rw [f_apply]
    by_cases hl : l = p ^ m
    · subst hl
      simpa [hq.symm] using eA_mem_onS_of_mem (show a ∈ {l' | Finsupp.single a (1 : ℤ) l' = 1} by simp)
    · refine mem_coordSpan_iff.2 fun l' hl' => ?_
      have : l' = a := by
        by_contra hne
        exact hl' (by simp [hl, hne])
      simp [this, Finsupp.single_eq_of_ne' hl]
  have e : f (eA (p ^ m) - eA 0) = v := by
    rw [f_apply]
    conv_rhs => rw [← Finsupp.single_add_erase a v, h]
    simp [hq.symm]
  have key := ((IsFineForWeight.totalWeight_of_finsupp_weight (Submodule.fg_span_singleton _) h₁).map hf).auxiliary_fact
  rwa [Submodule.map_span, Set.image_singleton, e] at key

end AbcFoundations.WittJets
