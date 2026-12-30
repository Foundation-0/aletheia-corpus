module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.WittTaylor.Basic

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.WittTaylor
open MvPolynomial WittJetsTheory

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] [DecidableEq ι]

theorem tw_add (a b : Mon dep) : tw p (a + b) = tw p a + tw p b :=
  funext fun _ => map_add _ a b

theorem tw_zero : tw p (0 : Mon dep) = 0 :=
  funext fun _ => map_zero _

theorem tw_single (v : Var dep) (l : ι) :
    tw p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 :=
  WtAux.weight_single_one _ v

variable (p dep K) in
def grading (l : ι) : Fil (O (O K dep) dep) where
  F x :=
    { carrier := {G | ∀ I, ∀ a ∈ (G.coeff I).support, ((tw p a l + tw p I l : ℕ) : ℤ) = x}
      zero_mem' := fun I a ha => by simp at ha
      add_mem' := fun {G H} hG hH I a ha => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        exacts [hG I a h, hH I a h]
      neg_mem' := fun {G} hG I a ha => hG I a (by simpa using ha) }
  one := by
    intro I a ha
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [← C_1] at ha
      rw [WtAux.mem_support_C ha, tw_zero]
      simp
    · simp at ha
  mul := by
    intro x y G H hG hH I a ha
    rw [coeff_mul] at ha
    obtain ⟨⟨I₁, I₂⟩, hI, ha'⟩ := Finset.mem_biUnion.mp (support_sum ha)
    obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha')
    have hI' : I₁ + I₂ = I := by simpa using hI
    rw [← hG I₁ a₁ h₁, ← hH I₂ a₂ h₂, ← hI', tw_add, tw_add]
    simp only [Pi.add_apply]
    push_cast
    ring

theorem monomial_mem_grading (l : ι) (I a : Mon dep) (c : K) :
    (monomial I (monomial a c) : O (O K dep) dep) ∈ (grading p dep K l).F (tw p a l + tw p I l : ℕ) := by
  intro I' a' ha
  rw [coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  · simp at ha

variable [Fact p.Prime]

theorem cop_X_mem_grading (l : ι) (v : Var dep) :
    cop p dep K (X v) ∈ (grading p dep K l).F ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ) := by
  have hdeg : ∀ t : Var dep, ((tw p (Finsupp.single t 1) l : ℕ) : ℤ) =
      (if t.1.1 = l then 1 else 0) * (p : ℤ) ^ t.1.2 := by
    intro t
    rw [tw_single]
    split_ifs <;> simp
  have hw : ComponentsInFiltration (grading p dep K l) (if v.1.1 = l then 1 else 0) v.1.2
      (WittVector.map (C : O K dep →+* O (O K dep) dep) (uni p dep K v.1.1)) := by
    intro i hi
    have hi' : i < dep v.1.1 := lt_of_le_of_lt hi v.2
    have h := monomial_mem_grading (p := p) l 0 (Finsupp.single (mkVar _ i hi') 1) (1 : K)
    rw [tw_zero, Pi.zero_apply, add_zero, hdeg] at h
    rw [WittVector.map_coeff, uni_coeff_mkVar hi']
    exact h
  have he : ComponentsInFiltration (grading p dep K l) (if v.1.1 = l then 1 else 0) v.1.2 (uni p dep (O K dep) v.1.1) := by
    intro i hi
    have hi' : i < dep v.1.1 := lt_of_le_of_lt hi v.2
    have h := monomial_mem_grading (p := p) l (Finsupp.single (mkVar _ i hi') 1) 0 (1 : K)
    rw [tw_zero, Pi.zero_apply, zero_add, hdeg] at h
    rw [uni_coeff_mkVar hi']
    exact h
  have h := (hw.add he) v.1.2 le_rfl
  rw [cop_X]
  convert h using 2
  split_ifs <;> simp

theorem cop_monomial_mem_grading (l : ι) (b : Mon dep) (c : K) :
    cop p dep K (monomial b c) ∈ (grading p dep K l).F (tw p b l) := by
  have hC : ∀ c : K, algebraMap K (O (O K dep) dep) c ∈ (grading p dep K l).F 0 := fun c => by
    have h := monomial_mem_grading (p := p) l (0 : Mon dep) 0 c
    rw [tw_zero] at h
    exact h
  rw [aeval_unique (cop p dep K)]
  refine Fil.aeval_eq _ hC (fun v => ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ)) _ _ _
    (fun v _ => cop_X_mem_grading l v) fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact weight_cast b

theorem tw_cop {I a : Mon dep} {Q : O K dep} (ha : a ∈ ((cop p dep K Q).coeff I).support) :
    ∃ b ∈ Q.support, tw p b = tw p a + tw p I := by
  rw [Q.as_sum, map_sum, coeff_sum] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  refine ⟨b, hb, funext fun l => ?_⟩
  exact_mod_cast (cop_monomial_mem_grading l b _ I a hab).symm

end AbcFoundations.WittJets.WittPolynomials.WittTaylor
