import AbcConjecture.NumberFields.Effective.Homogenization.StatementLaws

noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial WittJetsTheory

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n k : ℕ) (τ : ι → ℝ)

def tMonLe (N : ℤ) : Set (Mon (fun _ : Tw' ι φ s => n)) :=
  {a | (wtN p n k τ a : ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = tT ∧ 0 < v.1.2}

def tWeightFil : Fil (O K (fun _ : Tw' ι φ s => n)) where
  F N := (restrictSupport K (tMonLe (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    classical
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
    intro a ha
    have h0 : a = 0 := by
      by_contra h
      exact (mem_support_iff.1 ha) (by rw [coeff_one, if_neg (Ne.symm h)])
    subst h0
    refine ⟨by simp [wtN], fun v hv => absurd rfl hv⟩
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff] at ha hb ⊢
    intro c hc
    obtain ⟨d, hd, e, he, rfl⟩ := support_mul_add hc
    obtain ⟨hd1, hd2⟩ := ha hd
    obtain ⟨he1, he2⟩ := hb he
    refine ⟨?_, fun v hv => ?_⟩
    · have : wtN p n k τ (d + e) = wtN p n k τ d + wtN p n k τ e := by
        unfold wtN; exact map_add _ d e
      rw [this]; push_cast; exact add_le_add hd1 he1
    · rw [Finsupp.add_apply] at hv
      by_cases h : d v = 0
      · exact he2 v (by rw [h, zero_add] at hv; exact hv)
      · exact hd2 v h

variable {p K n k τ}

theorem mem_tWeightFil {N : ℤ} {x : O K (fun _ : Tw' ι φ s => n)} :
    x ∈ (tWeightFil p K n k τ).F N ↔ ∀ a ∈ x.support, a ∈ tMonLe (ι := ι) (φ := φ) (s := s) p n k τ N := by
  show x ∈ (restrictSupport K _).toAddSubgroup ↔ _
  rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
  exact ⟨fun h a ha => h ha, fun h a ha => h a ha⟩

theorem tWeightFil_monotone : Monotone (tWeightFil (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy z hz
  rw [mem_tWeightFil] at hz ⊢
  intro a ha
  exact ⟨(hz a ha).1.trans hxy, (hz a ha).2⟩

theorem intCast_components_tWeight_zero (m : ℕ) (c : ℤ) :
    ComponentsInFiltration (tWeightFil (ι := ι) (φ := φ) (s := s) p K n k τ) 0 m (c : WittVector p (O K (fun _ : Tw' ι φ s => n))) := by
  have e : (c : WittVector p (O K (fun _ : Tw' ι φ s => n))) = cst p ℤ _ (c : WittVector p ℤ) := by
    rw [WittJetsTheory.cst, map_intCast]
  classical
  rw [e]
  refine ComponentsInFiltration.cst (fun d => ?_) _
  rw [mem_tWeightFil]
  intro a ha
  have hC : algebraMap ℤ (O K (fun _ : Tw' ι φ s => n)) d = C (d : K) := by
    rw [eq_intCast, ← map_intCast (C : K →+* O K (fun _ : Tw' ι φ s => n)) d]
  rw [hC] at ha
  have h0 : a = 0 := by
    by_contra h
    exact (mem_support_iff.1 ha) (by rw [coeff_C, if_neg (Ne.symm h)])
  subst h0
  exact ⟨by simp [wtN], fun v hv => absurd rfl hv⟩

theorem nu_components_tWeight (m : ℕ) : ComponentsInFiltration (tWeightFil (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m (nuH p K n) := by
  classical
  intro j _
  rw [nuH, WittVector.coeff_mk]
  split_ifs with h
  · rw [mem_tWeightFil]
    intro a ha
    have ha' : Finsupp.single (⟨(tT, j), h.2⟩ : Var (fun _ : Tw' ι φ s => n)) 1 = a := by
      by_contra hne
      exact (mem_support_iff.1 ha) (by erw [coeff_X', if_neg hne])
    subst ha'
    refine ⟨?_, fun v hv => ?_⟩
    · unfold wtN
      erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [omN, tT]
    · erw [Finsupp.single_apply] at hv
      split_ifs at hv with hv'
      · subst hv'; exact ⟨rfl, h.1⟩
      · exact absurd rfl hv
  · exact zero_mem _

theorem inverseSeries_component_mem_weightFiltration (m kk : ℕ) :
    ComponentsInFiltration (tWeightFil (ι := ι) (φ := φ) (s := s) p K n k τ) ((n - 1 : ℕ) : ℤ) m (bK p K n kk) := by
  unfold bK
  refine ComponentsInFiltration.sum fun i hi => ?_
  have hi' : (i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
    have := Finset.mem_range.1 hi; omega
  have hpow := ((nu_components_tWeight (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k) (τ := τ) m).pow i).mono
    tWeightFil_monotone (δ := ((n - 1 : ℕ) : ℤ)) (by simpa using hi')
  exact ((intCast_components_tWeight_zero m _).mul hpow).of_eq (zero_add _)

end

theorem bLaws : InverseSeriesLaws := by
  intro ι φ _ _ n s k τ p _ K _ kk j hj
  have h := inverseSeries_component_mem_weightFiltration (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k) (τ := τ) j kk j le_rfl
  rw [mem_tWeightFil] at h
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · unfold weightLeSubmodule
    rw [mem_restrictSupport_iff]
    intro a ha
    have h1 := (h a ha).1
    show wtN p n k τ a ≤ (n - 1) * p ^ j
    exact_mod_cast h1
  · rw [mem_restrictSupport_iff]
    intro a ha
    exact (h a ha).2

end AbcNumberFields.E.Homog
