module

public import AbcConjecture.Foundations.WittJets.LengthDimension.ConjugateTranslation
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Calculus

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary.PolyFamilies
open FiniteLengthSystem PP

section Act
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {b a : M.Sub Unit} (h : b ≤ a)

def sqHom : keepAlg b a →ₐ[K] (M.subquotientSystem b a h).toPP.defEnd := (exists_subquotient_endomorphism h).choose

open Classical in
def act (f : M.toPP.defEnd) : (M.subquotientSystem b a h).toPP.defEnd := if hf : f ∈ keepAlg b a then sqHom h ⟨f, hf⟩ else 0

variable {h} {f g : M.toPP.defEnd}

theorem act_eq (hf : f ∈ keepAlg b a) : act h f = sqHom h ⟨f, hf⟩ := dite_eq_left hf

theorem act_one : act h 1 = 1 := (act_eq (one_mem _)).trans (map_one (sqHom h))

theorem act_zero : act h 0 = 0 := (act_eq (zero_mem _)).trans (map_zero (sqHom h))

theorem act_mul (hf : f ∈ keepAlg b a) (hg : g ∈ keepAlg b a) : act h (f * g) = act h f * act h g := by
  rw [act_eq hf, act_eq hg, act_eq (mul_mem hf hg), ← map_mul]
  rfl

theorem act_add (hf : f ∈ keepAlg b a) (hg : g ∈ keepAlg b a) : act h (f + g) = act h f + act h g := by
  rw [act_eq hf, act_eq hg, act_eq (add_mem hf hg), ← map_add]
  rfl

theorem act_smul (r : K) (hf : f ∈ keepAlg b a) : act h (r • f) = r • act h f := by
  rw [act_eq hf, act_eq (Subalgebra.smul_mem _ hf r), ← map_smul]
  rfl

theorem act_sum {ι : Type} (s : Finset ι) {F : ι → M.toPP.defEnd} (hF : ∀ i ∈ s, F i ∈ keepAlg b a) :
    act h (∑ i ∈ s, F i) = ∑ i ∈ s, act h (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using act_zero
  | insert i s hi ih =>
    have hs : ∀ k ∈ s, F k ∈ keepAlg b a := fun k hk => hF k (Finset.mem_insert_of_mem hk)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, act_add (hF i (Finset.mem_insert_self i s)) (sum_mem hs), ih hs]

theorem mapEnd_act (hf : f ∈ keepAlg b a) {S : M.Sub Unit} (hS : S ≤ a) :
    (subquotientRestrict h Unit S).mapEnd (act h f) = subquotientRestrict h Unit (S.mapEnd f) := by
  rw [act_eq hf]
  exact (exists_subquotient_endomorphism h).choose_spec.1 ⟨f, hf⟩ S hS

def actUnit (u : M.toPP.defEndˣ) (hu : u.1 ∈ keepAlg b a) (hu' : u⁻¹.1 ∈ keepAlg b a) :
    (M.subquotientSystem b a h).toPP.defEndˣ :=
  Units.mk (act h u.1) (act h u⁻¹.1) (by rw [← act_mul hu hu', Units.mul_inv, act_one])
    (by rw [← act_mul hu' hu, Units.inv_mul, act_one])

variable (h)
theorem res_le_iff {S T : M.Sub Unit} : subquotientRestrict h Unit S ≤ subquotientRestrict h Unit T ↔ S ⊓ a ≤ T ⊓ a ⊔ b := by
  rw [subquotientRestrict_le_iff, Sub.pow_unit, Sub.pow_unit]

theorem res_top : subquotientRestrict h Unit a = ⊤ := by
  rw [← subquotientRestrict_top h Unit]
  exact le_antisymm ((subquotientRestrict h Unit).mono le_top) ((res_le_iff h).2 (by simp))

theorem res_trace (S : M.Sub Unit) : subquotientRestrict h Unit (S ⊓ a ⊔ b) = subquotientRestrict h Unit S :=
  le_antisymm ((res_le_iff h).2 inf_le_left)
    ((res_le_iff h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right)))

theorem length_subquotientRestrict₂ (S : M.Sub Unit) : lg (subquotientRestrict h Unit S) = lg (S ⊓ a) - lg (S ⊓ b) := by
  rw [length_subquotientRestrict, Sub.pow_unit, Sub.pow_unit]
end Act

section Poly
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

theorem coeff_mem {A : Type} [Ring A] [Algebra (PrimeFieldClosure₂ p) A] (T : WittPolynomials.Mon (blockDepth₂ j) →₀ A) (V : Submodule (PrimeFieldClosure₂ p) A)
    (h : ∀ ξ : WittPolynomials.Pt p B (PrimeFieldClosure₂ p), pv T ξ ∈ V) (I : WittPolynomials.Mon (blockDepth₂ j)) : T I ∈ V :=
  (Submodule.span_le.2 (Set.range_subset_iff.2 h)) (coeff_mem_span T I)

omit [Fintype B] [DecidableEq B] in
theorem polyValue_sum {A ι : Type} [Ring A] [Algebra (PrimeFieldClosure₂ p) A] (s : Finset ι) (T : ι → WittPolynomials.Mon (blockDepth₂ j) →₀ A)
    (ξ : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) : pv (∑ i ∈ s, T i) ξ = ∑ i ∈ s, pv (T i) ξ :=
  (Finsupp.sum_finsetSum_index (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _).symm

omit [Fintype B] [DecidableEq B] in
theorem familyValue_mapRange_act {M : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)} {b a : M.Sub Unit} (h : b ≤ a) (T : WittPolynomials.Mon (blockDepth₂ j) →₀ M.toPP.defEnd)
    (hT : ∀ I, T I ∈ keepAlg b a) (ξ : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) :
    pv (T.mapRange (act h) act_zero) ξ = act h (pv T ξ) := by
  rw [pv, WittPolynomials.val, Finsupp.sum_mapRange_index fun _ => smul_zero _, pv, WittPolynomials.val, Finsupp.sum, Finsupp.sum,
    act_sum _ fun I _ => Subalgebra.smul_mem _ (hT I) _]
  exact Finset.sum_congr rfl fun I _ => (act_smul _ (hT I)).symm

theorem mul_coeff_mul_eq_of_polyValue_eq {A : Type} [Ring A] [Algebra (PrimeFieldClosure₂ p) A] {T T' : WittPolynomials.Mon (blockDepth₂ j) →₀ A} {x y : A}
    (h : ∀ ξ : WittPolynomials.Pt p B (PrimeFieldClosure₂ p), x * pv T ξ * y = pv T' ξ) (I : WittPolynomials.Mon (blockDepth₂ j)) : x * T I * y = T' I := by
  have h0 : x * 0 * y = 0 := by rw [mul_zero, zero_mul]
  have zero : T.mapRange (fun t => x * t * y) h0 - T' = 0 := eq_zero_of_val (p := p) _ fun ξ => by
    rw [Finsupp.sum_sub_index fun _ _ _ => smul_sub _ _ _, Finsupp.sum_mapRange_index fun _ => smul_zero _,
      sub_eq_zero]
    refine Eq.trans ?_ (h ξ)
    rw [pv, WittPolynomials.val, Finsupp.sum, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun J _ => by rw [mul_smul_comm, smul_mul_assoc]
  simpa only [Finsupp.mapRange_apply] using DFunLike.congr_fun (sub_eq_zero.1 zero) I

theorem exists_poly {M : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)} {ι : Type} (G : Grd M ι) (F : WittPolynomials.Pt p B (PrimeFieldClosure₂ p) → M.toPP.defEnd)
    (Q : WittPolynomials.Mon (blockDepth₂ j) → ι → ι → Prop)
    (hF : ∀ h h', ∃ co : WittPolynomials.Mon (blockDepth₂ j) →₀ M.toPP.defEnd, (∀ I ∈ co.support, Q I h h') ∧
      ∀ ξ, G.π h' * F ξ * G.π h = pv co ξ) :
    ∃ co : WittPolynomials.Mon (blockDepth₂ j) →₀ M.toPP.defEnd, (∀ ξ, F ξ = pv co ξ) ∧
      ∀ I h h', G.π h' * co I * G.π h ≠ 0 → Q I h h' := by
  choose co supp val using hF
  have total : ∑ h ∈ G.π.support, G.π h = 1 := G.total
  have eq : ∀ ξ, F ξ = pv (∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, co h h') ξ := fun ξ => by
    simp only [polyValue_sum, ← val, ← Finset.mul_sum, ← Finset.sum_mul, total, one_mul, mul_one]
  refine ⟨_, eq, fun I h h' ne => supp h h' I (Finsupp.mem_support_iff.2 ?_)⟩
  rwa [← mul_coeff_mul_eq_of_polyValue_eq (fun ξ => by rw [← eq, val]) I]
end Poly

end AbcFoundations.WittJets.AutomorphicFormDictionary.PolyFamilies
