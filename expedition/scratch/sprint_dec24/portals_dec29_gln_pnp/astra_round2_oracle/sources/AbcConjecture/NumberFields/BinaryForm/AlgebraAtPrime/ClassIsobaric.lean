module
public import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.TaylorExpansion

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm.AlgebraAtPrime
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.BinaryForm

namespace ClassIsobaric

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (p m) in
private def wPar (v : Var (constDepth 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem uni_isobaric_filLe (σ : ℤ) (t : Fin 3) :
    WittJetsTheory.ComponentsInFiltration (WittJetsTheory.filLe K fun v => σ * wPar p m v) (if t = 1 then 0 else σ) m (uni p (constDepth 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < constDepth 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : Var (constDepth 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (uni p (constDepth 3 (m + 1)) K t).coeff j = X w := by
    rw [uni, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * wPar p m w := by
    by_cases ht : t = 1 <;> simp [wPar, w, ht]
  rw [hc, hw]
  exact WittJetsTheory.X_mem_filLe (R := K) (fun v => σ * wPar p m v) w

private theorem map_C_isobaric_zero (σ : ℤ) (θ : WittVector p K) :
    WittJetsTheory.ComponentsInFiltration (WittJetsTheory.filLe K fun v => σ * wPar p m v) 0 m (WittVector.map (C : K →+* O K (constDepth 3 (m + 1))) θ) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact WittJetsTheory.C_mem_filLe _ _

private theorem framePoint_isobaric (σ : ℤ) (θ : WittVector p K) (e : ℕ) (i : Fin 2) :
    WittJetsTheory.ComponentsInFiltration (WittJetsTheory.filLe K fun v => σ * wPar p m v) σ m (framePoint p K m θ e i) := by
  have h0 := uni_isobaric_filLe (p := p) (K := K) (m := m) σ 0
  have h1 := uni_isobaric_filLe (p := p) (K := K) (m := m) σ 1
  have h2 := uni_isobaric_filLe (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hθ := ((map_C_isobaric_zero σ θ).mul h0).of_eq (zero_add σ)
  have hl := ((h1.pow e).mul h2).of_eq (δ := σ) (by ring)
  fin_cases i
  · exact h0
  · exact hθ.add hl

private theorem weight_ev_monomial {θ : WittVector p K} {e : ℕ} {a : Mon (constDepth 2 (m + 1))} {c : K}
    {b : Mon (constDepth 3 (m + 1))} (hb : b ∈ (ev K _ (framePoint p K m θ e) (monomial a c)).support) :
    Finsupp.weight (wPar p m) b = ∑ i, (tw p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (wPar p m) b ≤ σ * ∑ i, (tw p a i : ℤ) := by
    intro σ
    have hev : ev K _ (framePoint p K m θ e) (monomial a c) ∈
        (WittJetsTheory.filLe K fun v => σ * wPar p m v).F (σ * ∑ i, (tw p a i : ℤ)) := by
      refine ev_mem_fil (K := K) (dep := constDepth 2 (m + 1)) (WittJetsTheory.filLe K fun v => σ * wPar p m v) (WittJetsTheory.filLe_mono _)
        (fun c => ?_) (z := framePoint p K m θ e) (g := fun _ => σ) (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact WittJetsTheory.C_mem_filLe _ c
      · exact framePoint_isobaric σ θ e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := WittJetsTheory.mem_filLe.1 hev b hb
    have hσ : Finsupp.weight (fun v => σ * wPar p m v) b = σ * Finsupp.weight (wPar p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

omit [Fact p.Prime] in
private theorem weight_levelWeight (a : Mon (constDepth 2 (m + 1))) :
    Finsupp.weight (levelWeight p (constDepth 2 (m + 1))) a = ∑ i, tw p a i := by
  induction a using Finsupp.induction_linear with
  | zero => simp [tw]
  | add a b ha hb =>
    rw [map_add, ha, hb, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp [tw]
  | single v k =>
    rw [Finsupp.weight_single, Finset.sum_eq_single v.1.1]
    · simp [tw, levelWeight, Finsupp.weight_single]
    · intro i _ hi
      simp [tw, Finsupp.weight_single, Ne.symm hi]
    · simp

private theorem weight_of_mem_ev_D {θ : WittVector p K} {e : ℕ} {I : Mon (constDepth 2 (m + 1))}
    {P : O K (constDepth 2 (m + 1))} {b : Mon (constDepth 3 (m + 1))}
    (hb : b ∈ (ev K _ (framePoint p K m θ e) (D p K I P)).support) :
    ∃ a ∈ P.support, (Finsupp.weight (levelWeight p (constDepth 2 (m + 1))) a : ℤ) =
      Finsupp.weight (wPar p m) b + Finsupp.weight (levelWeight p (constDepth 2 (m + 1))) I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, htw⟩ := tw_D ha'
  refine ⟨a, ha, ?_⟩
  rw [weight_ev_monomial hb', weight_levelWeight, weight_levelWeight, htw]
  simp [Finset.sum_add_distrib]

private theorem frameOrd_part {θ : WittVector p K} {e : ℕ} {g : ℝ} {P P' : O K (constDepth 2 (m + 1))} {N : ℕ}
    (h : P + P' ∈ frameOrd p K m θ e g)
    (hP : ∀ a ∈ P.support, Finsupp.weight (levelWeight p (constDepth 2 (m + 1))) a = N)
    (hP' : ∀ a ∈ P'.support, Finsupp.weight (levelWeight p (constDepth 2 (m + 1))) a ≠ N) :
    P ∈ frameOrd p K m θ e g := by
  simp only [frameOrd, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.coe_comp, Function.comp_apply,
    AlgHom.toLinearMap_apply] at h ⊢
  intro I
  have hI : ∀ b ∈ (ev K _ (framePoint p K m θ e) (D p K I (P + P'))).support,
      g - ((e : ℝ) + m + 1) * deg p 1 I ≤ (b (u0 m) : ℝ) / (p : ℝ) ^ m := h I
  show ∀ b ∈ (ev K _ (framePoint p K m θ e) (D p K I P)).support,
    g - ((e : ℝ) + m + 1) * deg p 1 I ≤ (b (u0 m) : ℝ) / (p : ℝ) ^ m
  intro b hb
  refine hI b ?_
  have hb' : b ∉ (ev K _ (framePoint p K m θ e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := weight_of_mem_ev_D hb
    obtain ⟨a', ha', hd'⟩ := weight_of_mem_ev_D hb'
    refine hP' a' ha' ?_
    have := hP a ha
    omega
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

end ClassIsobaric

open ClassIsobaric in
theorem classIsobaric : ClassIsobaric := by
  intro p _ K _ m q θ R l T s P N h
  classical
  set P₁ := weightedHomogeneousComponent (levelWeight p (constDepth 2 (m + 1))) N P
  have hc : ∀ a, P₁.coeff a =
      if Finsupp.weight (levelWeight p (constDepth 2 (m + 1))) a = N then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, Finsupp.weight (levelWeight p (constDepth 2 (m + 1))) a = N ∧ a ∈ P.support :=
    fun a ha => by
      rw [mem_support_iff, hc] at ha
      simpa using ha
  have hrest : ∀ a ∈ (P - P₁).support, Finsupp.weight (levelWeight p (constDepth 2 (m + 1))) a ≠ N := fun a ha hw => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hw, sub_self] at ha
    exact ha rfl
  simp only [formClass, Submodule.mem_inf, Submodule.mem_iInf] at h ⊢
  refine ⟨mem_dLe.2 fun a ha => mem_dLe.1 h.1 a (hsupp a ha).2, fun v e he her => ?_⟩
  refine frameOrd_part (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) hrest
  rw [add_sub_cancel]
  exact h.2 v e he her

end AbcNumberFields.BinaryForm.AlgebraAtPrime
