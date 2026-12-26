/- Reading edition
Builds chart embeddings and an extended polynomial system adjoining eliminated variables,
proves size bounds and that tangent data plus nonvanishing partial derivatives give a
regular system, then proves the elimination step.
-/

import P.Vojta.S.ScaledTangentGeneratorsAndPlaceBounds
import P.Vojta.E.EndpointWeightAndGermBasicsPart2

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial
open ArithmeticCore.UniformSelection.PolyNorms (Small2 coeffNatAbsSum5)
open ArithmeticCore.V.Vojta (IsTangentData IsRegularSystemAt)
open ArithmeticCore.V.Main7.SubstMap (subst)
open Fintype (card)

namespace VariableEliminationStep

section GermSection

theorem boundedStructure_zero {α : Type} {X b : ℕ} : Small2 X b (0 : MvPolynomial α ℤ) :=
  ⟨by simp, by simp [coeffNatAbsSum5]⟩

theorem poly_bound_rename_of_injective {α β : Type} {f : α → β} (hf : Function.Injective f) {X b : ℕ} {P : MvPolynomial α ℤ}
    (h : Small2 X b P) : Small2 X b (rename f P) := by
  classical
  have hn : coeffNatAbsSum5 (rename f P) = coeffNatAbsSum5 P := by
    unfold coeffNatAbsSum5
    rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
    simp [coeff_rename_mapDomain f hf]
  exact ⟨(totalDegree_rename_le f P).trans h.1, hn.trans_le h.2⟩

theorem subst_rename_inr {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial ι ℤ) :
    subst p (rename Sum.inr Q) = map (algebraMap ℤ F) Q := by
  unfold subst
  rw [aeval_rename, Sum.elim_comp_inr]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X q k hq => simp only [map_mul, hq, aeval_X, map_X]

theorem sum_mul_aeval_pderiv_rename {α β F : Type} [Fintype α] [Fintype β] [DecidableEq β] [CommRing F] {f : α → β}
    (hf : Function.Injective f) (u x : β → F) (P : MvPolynomial α ℤ) :
    ∑ l, u l * aeval x (pderiv l (rename f P)) = ∑ o, u (f o) * aeval (x ∘ f) (pderiv o P) := by
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun l hl => ?_) (fun o => ?_)
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
    intro hl'
    obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 (vars_rename f P hl')
    exact hl ⟨o, rfl⟩
  · rw [pderiv_rename hf, aeval_rename]

theorem derivation_aeval_eq_sum_pderiv8 {ι K : Type} [Fintype ι] [Field K] [CharZero K] (d : Derivation ℚ K K) (y : ι → K)
    (Q : MvPolynomial ι ℤ) : d (aeval y Q) = ∑ l, aeval y (pderiv l Q) * d (y l) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hx : ∀ l, aeval y (pderiv l (p * X i)) = (if i = l then aeval y p else 0) + y i * aeval y (pderiv l p) := by
      intro l
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs with h <;> simp [smul_eq_mul]
    simp only [hx, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring

end GermSection

section System
variable {σ : Type} {s r : ℕ} (e : Fin s ↪ σ)

def chart2 (i : σ) (o : Option (Fin s)) : σ ⊕ Fin r := .inl (o.elim i e)

theorem chart_none (i : σ) : chart2 (r := r) e i none = .inl i := rfl

theorem chart_some (i : σ) (j : Fin s) : chart2 (r := r) e i (some j) = .inl (e j) := rfl

theorem chart_injective {i : σ} (hi : i ∉ Set.range e) : Function.Injective (chart2 (r := r) e i) := by
  rintro (_ | j) (_ | j') h <;> simp only [chart2, Option.elim, Sum.inl.injEq] at h
  · rfl
  · exact absurd ⟨j', h.symm⟩ hi
  · exact absurd ⟨j, h⟩ hi
  · rw [e.injective h]

def eliminatedVars : Finset (σ ⊕ Fin r) := Finset.univ.map (e.trans (Function.Embedding.inl))

theorem mem_eliminatedVars_iff {i : σ} : (.inl i : σ ⊕ Fin r) ∈ eliminatedVars e ↔ i ∈ Set.range e := by
  simp [eliminatedVars]

theorem inr_not_mem_eliminatedVars (k : Fin r) : (.inr k : σ ⊕ Fin r) ∉ eliminatedVars e := by
  simp [eliminatedVars]

def eliminatedVarsEquiv : Fin s ≃ eliminatedVars (r := r) e :=
  Equiv.ofBijective (fun i => ⟨.inl (e i), (mem_eliminatedVars_iff e).2 ⟨i, rfl⟩⟩)
    ⟨fun i i' h => e.injective (Sum.inl_injective (congrArg Subtype.val h)), fun ⟨l, hl⟩ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hl
      exact ⟨i, rfl⟩⟩

open Classical in
def jacobianMatrix (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) :
    σ ⊕ Fin r → MvPolynomial (σ ⊕ Fin r) ℤ :=
  Sum.elim (fun i => if i ∈ Set.range e then 0 else rename (chart2 e i) (P i)) ρ

theorem jacobianMatrix_inl (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) {i : σ}
    (hi : i ∉ Set.range e) : jacobianMatrix e ρ P (.inl i) = rename (chart2 e i) (P i) := by
  simp [jacobianMatrix, hi]

theorem jacobianMatrix_inr (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (k : Fin r) :
    jacobianMatrix e ρ P (.inr k) = ρ k := rfl

theorem small_jacobianMatrix {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {P : σ → MvPolynomial (Option (Fin s)) ℤ} {X b : ℕ}
    (hρ : ∀ k, Small2 X b (ρ k)) (hP : ∀ i ∉ Set.range e, Small2 X b (P i)) (l : σ ⊕ Fin r) :
    Small2 X b (jacobianMatrix e ρ P l) := by
  classical
  rcases l with i | k
  · by_cases hi : i ∈ Set.range e
    · simp only [jacobianMatrix, Sum.elim_inl, hi, if_true]
      exact boundedStructure_zero
    · rw [jacobianMatrix_inl e ρ P hi]
      exact poly_bound_rename_of_injective (chart_injective e hi) (hP i hi)
  · exact hρ k

end System

section Tangent
variable {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] {s r : ℕ} {e : Fin s ↪ σ}
  {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {P : σ → MvPolynomial (Option (Fin s)) ℤ} {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F}

theorem tangent_eq_zero_of_chart_equations (hT : IsTangentData ρ x V)
    (hP : ∀ i ∉ Set.range e, aeval (x ∘ chart2 e i) (pderiv none (P i)) ≠ 0) (u : σ ⊕ Fin r → F)
    (he : ∀ j, u (.inl (e j)) = 0)
    (hu : ∀ i ∉ Set.range e, ∑ o, u (chart2 e i o) * aeval (x ∘ chart2 e i) (pderiv o (P i)) = 0)
    (hρ : ∀ k, ∑ l, u l * aeval x (pderiv l (ρ k)) = 0) : u = 0 := by
  have hl : ∀ i, u (.inl i) = 0 := by
    intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      exact he j
    · have h := hu i hi
      rw [Fintype.sum_option] at h
      simp only [chart_none, chart_some, he, zero_mul, Finset.sum_const_zero, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_right (hP i hi)
  have hr : (fun k => u (.inr k)) = 0 := by
    have hM : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 := hT.2.1
    refine Matrix.eq_zero_of_mulVec_eq_zero hM (funext fun k => ?_)
    have h := hρ k
    rw [Fintype.sum_sum_type] at h
    simp only [hl, zero_mul, Finset.sum_const_zero, zero_add] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  funext l
  rcases l with l | l
  · exact hl l
  · exact congrFun hr l

theorem regularSystem_of_tangent_and_charts (hT : IsTangentData ρ x V)
    (hP : ∀ i ∉ Set.range e, aeval (x ∘ chart2 e i) (P i) = 0 ∧ aeval (x ∘ chart2 e i) (pderiv none (P i)) ≠ 0) :
    IsRegularSystemAt (eliminatedVars e) (fun l => map (algebraMap ℤ F) (jacobianMatrix e ρ P l)) x := by
  refine ⟨?_, fun v hVMem hVSpec => tangent_eq_zero_of_chart_equations hT (fun i hi => (hP i hi).2) v
    (fun j => hVMem _ ((mem_eliminatedVars_iff e).2 ⟨j, rfl⟩)) (fun i hi => ?_) (fun k => ?_)⟩
  · rintro (i | k) hl
    · have hi : i ∉ Set.range e := fun h => hl ((mem_eliminatedVars_iff e).2 h)
      rw [aeval_map_algebraMap, jacobianMatrix_inl e ρ P hi, aeval_rename]
      exact (hP i hi).1
    · rw [aeval_map_algebraMap, jacobianMatrix_inr]
      exact hT.1 k
  · have h := hVSpec (.inl i) fun h => hi ((mem_eliminatedVars_iff e).1 h)
    simp only [pderiv_map, aeval_map_algebraMap, jacobianMatrix_inl e ρ P hi] at h
    rwa [sum_mul_aeval_pderiv_rename (chart_injective e hi)] at h
  · have h := hVSpec (.inr k) (inr_not_mem_eliminatedVars e k)
    simpa only [pderiv_map, aeval_map_algebraMap, jacobianMatrix_inr] using h

theorem tangent_derivative_sum_zero (hT : IsTangentData ρ x V) (b : σ → F) (k : Fin r) :
    ∑ l, (∑ t, b t * V t l) * aeval x (pderiv l (ρ k)) = 0 := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hT.2.2.2, mul_zero, Finset.sum_const_zero]

end Tangent

theorem locallyRealizable_weaken {F : Type} [Field F] (𝒢 : Germ F) {a X L : ℕ} (h : 𝒢.Admissible4 a X L 3) :
    𝒢.Admissible4 a X (L + endpointCutWeight a 1) 2 := by
  have h1 : endpointCutWeight a 1 ≤ endpointCutWeight a 2 := endpointCutWeight_mono_right a (by norm_num)
  have h2 : 2 * endpointCutWeight a 2 ≤ endpointCutWeight a 3 := two_mul_endpointCutWeight_le_succ a 2
  refine ⟨h.1, h.2.1.trans (Nat.le_add_right _ _), h.2.2.1, fun H hH hs => h.2.2.2 H hH ?_⟩
  exact small_mono10 (by have := h.2.2.1; omega) le_rfl (size_mono10 (by omega)) hs

end VariableEliminationStep

open VariableEliminationStep in
theorem variable_elimination_step : VariableEliminationStep := by
  intro hreg hGroupHomExt hLiesOver F σ _ _ _ _ a X L r s e ρ P x V A hσ hSigmaSpec hX hx hρ hT hTSpec hA1 hP
  have hP' : ∀ i ∉ Set.range e, Small2 X (size L) (P i) ∧ aeval (x ∘ chart2 e i) (P i) = 0 ∧
      aeval (x ∘ chart2 e i) (pderiv none (P i)) ≠ 0 ∧
      ∀ k, ∑ o, aeval (x ∘ chart2 e i) (pderiv o (P i)) * A k (chart2 e i o) = 0 := hP
  obtain ⟨groupSystem, hs₀, -⟩ := hGroupHomExt.2
  haveI : IsEmpty (Fin groupSystem.s) := by rw [hs₀]; infer_instance
  have hcard : card (σ ⊕ Fin r) ≤ a := by simpa [Fintype.card_sum] using hσ
  obtain ⟨𝒢, ε, ξ, e', hξ, -, hT', hXiSpec⟩ := hLiesOver ℚ F groupSystem a X L Empty (σ ⊕ Fin r) Empty.elim (eliminatedVars e)
    (fun l => rename Sum.inr (jacobianMatrix e ρ P l)) x (by omega) hSigmaSpec hX
    (by simpa using le_two_pow_of_le2 hcard) (fun k => k.elim)
    (fun l => poly_bound_rename_of_injective Sum.inr_injective (small_jacobianMatrix e hρ (fun i hi => (hP' i hi).1) l))
    (by
      simp only [subst_rename_inr]
      exact regularSystem_of_tangent_and_charts hT fun i hi => ⟨(hP' i hi).2.1, (hP' i hi).2.2.1⟩)
  have hAevalZero : ∀ i ∉ Set.range e, aeval (ξ ∘ chart2 e i) (P i) = 0 := fun i hi => by
    have h := hXiSpec (.inl i) fun h => hi ((mem_eliminatedVars_iff e).1 h)
    rwa [aeval_rename, Sum.elim_comp_inr, jacobianMatrix_inl e ρ P hi, aeval_rename] at h
  have hzρ : ∀ k, aeval ξ (ρ k) = 0 := fun k => by
    have h := hXiSpec (.inr k) (inr_not_mem_eliminatedVars e k)
    rwa [aeval_rename, Sum.elim_comp_inr, jacobianMatrix_inr] at h
  let j : Fin s ≃ Fin 𝒢.s := (eliminatedVarsEquiv e).trans ((Equiv.emptySum (Fin groupSystem.s) _).symm.trans e')
  have hj : ∀ i, 𝒢.T (j i) = ξ (.inl (e i)) := fun i => hT' (eliminatedVarsEquiv e i)
  refine ⟨𝒢, j, ξ, ⟨hcard, fun l => ⟨(hξ l).1, by rw [(hξ l).2]; exact hx l⟩⟩, funext fun l => (hξ l).2,
    funext fun i => (hj i).symm, hzρ, fun hIMem i => ?_⟩
  have hR := hreg F 𝒢 a X (L + endpointCutWeight a 1)
  have hDerivMem : ∀ l, 𝒢.D (j i) (ξ l) ∈ 𝒢.z.A := fun l =>
    (hR.2.2.2.2.2.1 (ξ l) (𝒢.D (j i)) (locallyRealizable_weaken 𝒢 hIMem) (hξ l).1 fun i' => (hR.2.1 hX).1.2 (j i) i').1
  have hmem : ∀ l, ξ l ∈ 𝒢.z.A := fun l => (hξ l).1.1
  have hdiff : ∀ {ι : Type} [Fintype ι] (f : ι → σ ⊕ Fin r) (Q : MvPolynomial ι ℤ), aeval (ξ ∘ f) Q = 0 →
      ∑ o, 𝒢.z.val (𝒢.D (j i) (ξ (f o))) * aeval (x ∘ f) (pderiv o Q) = 0 := by
    intro ι _ f Q hQ
    have hy : ∀ o, (ξ ∘ f) o ∈ 𝒢.z.A := fun o => hmem (f o)
    have hxf : 𝒢.z.val ∘ (ξ ∘ f) = x ∘ f := funext fun o => (hξ (f o)).2
    have hTermMem : ∀ o, aeval (ξ ∘ f) (pderiv o Q) * 𝒢.D (j i) ((ξ ∘ f) o) ∈ 𝒢.z.A := fun o =>
      𝒢.z.A.mul_mem (aeval_mem_and_val_aeval12 𝒢.z _ hy _).1 (hDerivMem (f o))
    have h0 : 𝒢.z.val (𝒢.D (j i) (aeval (ξ ∘ f) Q)) = 0 := by rw [hQ, map_zero, val_zero2]
    rw [derivation_aeval_eq_sum_pderiv8, (sum_mem_and_val_sum5 𝒢.z Finset.univ _ fun o _ => hTermMem o).2] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [mem_and_val_mul 𝒢.z (aeval_mem_and_val_aeval12 𝒢.z _ hy _).1 (show 𝒢.D (j i) ((ξ ∘ f) o) ∈ 𝒢.z.A from hDerivMem (f o)),
      (aeval_mem_and_val_aeval12 𝒢.z _ hy _).2, hxf, mul_comm]
    rfl
  have hRowExpand : ∀ l, A i l = ∑ t, A i (.inl t) * V t l := fun l => by
    simpa [Matrix.mul_apply] using congrFun (congrFun hTSpec i) l
  have hu := tangent_eq_zero_of_chart_equations hT (fun i' hi => (hP' i' hi).2.2.1)
    (fun l => 𝒢.z.val (𝒢.D (j i) (ξ l)) - A i l) (fun j' => ?_) (fun i' hi => ?_) (fun k => ?_)
  · funext l
    exact sub_eq_zero.1 (congrFun hu l)
  · rw [← hj, 𝒢.dual, show A i (.inl (e j')) = (1 : Matrix (Fin s) (Fin s) F) i j' from congrFun (congrFun hA1 i) j']
    by_cases h : i = j'
    · subst h
      simp [val_one2]
    · simp [h, val_zero2]
  · simp only [sub_mul, Finset.sum_sub_distrib, hdiff (chart2 e i') (P i') (hAevalZero i' hi), zero_sub, neg_eq_zero]
    exact (Finset.sum_congr rfl fun o _ => mul_comm _ _).trans ((hP' i' hi).2.2.2 i)
  · have hA : ∑ l, A i l * aeval x (pderiv l (ρ k)) = 0 :=
      (Finset.sum_congr rfl fun l _ => by rw [hRowExpand l]).trans (tangent_derivative_sum_zero hT _ k)
    simp only [sub_mul, Finset.sum_sub_distrib, hA, sub_zero]
    exact hdiff id (ρ k) (hzρ k)

end ArithmeticCore.V.AtlasAssembly
