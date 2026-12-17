/- Reading edition
Establishes closure and derivative bounds for powers of generated function spaces and
constructs a tangent vector field detecting nonsingularity after replacing one equation.
-/

import Mathlib
import P.AdditionalResults.P.PfaffianCountingProofFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PfaffianCounting.A

open Submodule Matrix

noncomputable section

variable {ι κ : Type} {L L' : List (hasGraphSizeBound ι)} {α D D' : ℕ} {f g : hasGraphSizeBound ι}

theorem one_mem_span : 1 ∈ W L := subset_span (.inl (.inl rfl))
theorem coord_mem_span2 (i : ι) : (fun x => x i) ∈ W L := subset_span (.inl (.inr ⟨i, rfl⟩))
theorem mem_span_of_mem_list (h : f ∈ L) : f ∈ W L := subset_span (.inr h)
theorem span_le_of_generators_mem {V : Submodule ℝ (hasGraphSizeBound ι)} (h1 : 1 ∈ V) (h2 : ∀ i, (fun x => x i) ∈ V) (h3 : ∀ f ∈ L, f ∈ V) : W L ≤ V :=
  span_le.2 (by rintro _ ((rfl | ⟨i, rfl⟩) | h); exacts [h1, h2 i, h3 _ h])
theorem up (h : D ≤ D') : W L ^ D ≤ W L ^ D' := pow_le_pow_right' (one_le.2 one_mem_span) h
theorem sub2 (h : L ⊆ L') : W L ^ D ≤ W L' ^ D := pow_le_pow_left' (span_le_of_generators_mem one_mem_span coord_mem_span2 fun _ hf => mem_span_of_mem_list (h hf)) D
theorem const_mem_pow (c : ℝ) : (fun _ => c) ∈ W L ^ D := up D.zero_le ((pow_zero (W L)).ge (algebraMap_mem c))
theorem mul_mem_pow_add3 (hf : f ∈ W L ^ D) (hg : g ∈ W L ^ D') : f * g ∈ W L ^ (D + D') := pow_add (W L) D D' ▸ mul_mem_mul hf hg

def pre (T : (κ → ℝ) → ι → ℝ) : hasGraphSizeBound ι →ₐ[ℝ] hasGraphSizeBound κ := AlgHom.pi fun x => Pi.evalAlgHom ℝ _ (T x)

theorem pull_mem_span_pow (e : ι → κ) (h : f ∈ W L ^ D) : pull e f ∈ W (L.map (pull e)) ^ D :=
  have h1 : W L ≤ comap (pre (· ∘ e)).toLinearMap (W (L.map (pull e))) :=
    span_le_of_generators_mem one_mem_span (fun i => coord_mem_span2 (e i)) fun _ hf => mem_span_of_mem_list (List.mem_map_of_mem hf)
  ((Submodule.map_pow (W L) (pre (· ∘ e)) D).trans_le (pow_le_pow_left' (map_le_iff_le_comap.2 h1) D))
    (mem_map_of_mem h)

variable [Fintype ι] [DecidableEq ι]

theorem sum_mul_partial_eq_fderiv (f : hasGraphSizeBound ι) (x ξ : ι → ℝ) : ∑ j, ξ j * partialDeriv j f x = fderiv ℝ f x ξ := by
  conv_rhs => rw [pi_eq_sum_univ' ξ, map_sum]
  simp only [map_smul, smul_eq_mul, partialDeriv]

theorem is_pfaffian_chain_map_pull [Fintype κ] [DecidableEq κ] (e : ι → κ) : ∀ {L : List (hasGraphSizeBound ι)}, IsPfaffianChain α L → IsPfaffianChain α (L.map (pull e))
  | [], _ => trivial
  | φ :: L, ⟨h1, h2, h3⟩ => by
    let T := (LinearMap.funLeft ℝ ℝ e).toContinuousLinearMap
    refine ⟨is_pfaffian_chain_map_pull e h1, fun k => (h2 k).comp T.contDiff, fun k => ?_⟩
    rw [← List.map_cons]
    refine Set.mem_of_eq_of_mem (funext fun x => ?_)
      (sum_mem fun j (_ : j ∈ Finset.univ) => smul_mem _ (T (Pi.single k 1) j) (pull_mem_span_pow e (h3 j)))
    rw [Finset.sum_apply]
    exact (DFunLike.congr_fun (((h2 1).differentiable one_ne_zero _).hasFDerivAt.comp x T.hasFDerivAt).fderiv _).trans
      (sum_mul_partial_eq_fderiv φ _ _).symm

omit [DecidableEq ι] in
theorem Condition.d (h : Condition f) (x : ι → ℝ) : DifferentiableAt ℝ f x := (h 1).differentiable one_ne_zero x
theorem partial_add (hf : Condition f) (hg : Condition g) (j : ι) : partialDeriv j (f + g) = partialDeriv j f + partialDeriv j g :=
  funext fun x => DFunLike.congr_fun (fderiv_add (Condition.d hf x) (Condition.d hg x)) _
theorem partial_mul (hf : Condition f) (hg : Condition g) (j : ι) : partialDeriv j (f * g) = f * partialDeriv j g + g * partialDeriv j f :=
  funext fun x => DFunLike.congr_fun (fderiv_mul (Condition.d hf x) (Condition.d hg x)) _
omit [Fintype ι] in
theorem partial_const (c : ℝ) (j : ι) : partialDeriv j (fun _ => c) = 0 := funext fun x => by simp [partialDeriv]

theorem bounded_partials (h : HasBoundedPartials α L) (hf : f ∈ W L ^ D) : Condition f ∧ ∀ j, partialDeriv j f ∈ W L ^ (D + α) := by
  have h1 : ∀ g ∈ W L, Condition g ∧ ∀ j, partialDeriv j g ∈ W L ^ α := fun g hg => by
    induction hg using span_induction with
    | mem g hg =>
      obtain (rfl | ⟨i, rfl⟩) | hg := hg
      exacts [⟨fun _ => contDiff_const, fun j => (partial_const 1 j).symm ▸ zero_mem _⟩, ⟨fun _ => contDiff_apply .., fun j =>
        Set.mem_of_eq_of_mem (funext fun x => DFunLike.congr_fun (hasFDerivAt_apply i x).fderiv _) (const_mem_pow _)⟩, h g hg]
    | zero => exact ⟨fun _ => contDiff_const, fun j => (partial_const 0 j).symm ▸ zero_mem _⟩
    | add x y _ _ a b => exact ⟨fun k => (a.1 k).add (b.1 k), fun j => partial_add a.1 b.1 j ▸ add_mem (a.2 j) (b.2 j)⟩
    | smul c x _ a => exact ⟨fun k => (a.1 k).const_smul c, fun j => Set.mem_of_eq_of_mem
        (funext fun y => DFunLike.congr_fun (fderiv_const_smul (Condition.d a.1 y) c) _) (smul_mem _ c (a.2 j))⟩
  induction hf using Submodule.pow_induction_on_left' with
  | algebraMap c => exact ⟨fun _ => contDiff_const, fun j => (partial_const c j).symm ▸ zero_mem _⟩
  | add x y i _ _ a b => exact ⟨fun k => (a.1 k).add (b.1 k), fun j => partial_add a.1 b.1 j ▸ add_mem (a.2 j) (b.2 j)⟩
  | mem_mul m hm i x hx a => exact ⟨fun k => ((h1 m hm).1 k).mul (a.1 k), fun j => partial_mul (h1 m hm).1 a.1 j ▸ add_mem
      (up (by omega) (mul_mem_pow_add3 ((pow_one (W L)).ge hm) (a.2 j))) (up (by omega) (mul_mem_pow_add3 hx ((h1 m hm).2 j)))⟩

theorem exists_tangent_vector_field (h : HasBoundedPartials α L) (H : ι → hasGraphSizeBound ι) (a : ι) (hH : ∀ i, i ≠ a → H i ∈ W L ^ D) : ∃ v : ι → hasGraphSizeBound ι,
    (∀ j, v j ∈ W L ^ (Fintype.card ι * (D + α))) ∧ (∀ i, i ≠ a → coordWeight v (H i) = 0) ∧
      ∀ f x, (weightedSimplex (Function.update H a f) x ↔ coordWeight v f x ≠ 0) := by
  let M : Matrix ι ι (hasGraphSizeBound ι) := of fun i j => partialDeriv j (H i)
  have e : ∀ f, coordWeight (Mᵀ.adjugate a) f = (M.updateRow a fun j => partialDeriv j f).det := fun f =>
    (congrFun (cramer_eq_adjugate_mulVec Mᵀ _) a).symm.trans (cramer_transpose_apply ..)
  refine ⟨Mᵀ.adjugate a, fun j => ?_, fun i hi => (e _).trans (det_updateRow_eq_zero hi), fun f x => ?_⟩
  · rw [← adjugate_transpose, transpose_apply, adjugate_apply, det_apply]
    refine sum_mem fun σ _ => zsmul_mem (up (by simp) (SetLike.prod_mem_graded (fun n => W L ^ n)
      (fun _ => D + α) _ fun i _ => ?_)) _
    rw [updateRow_apply, Pi.single_apply]
    split_ifs with h1
    exacts [const_mem_pow 1, const_mem_pow 0, (bounded_partials h (hH _ h1)).2 i]
  rw [e, ← Pi.evalRingHom_apply (fun _ => ℝ) x (det _), RingHom.map_det, Ne, ← exists_mulVec_eq_zero_iff, not_exists]
  refine forall_congr' fun ξ => ?_
  rw [not_and', not_not, funext_iff (f := _ *ᵥ _)]
  refine imp_congr_left (forall_congr' fun i => Eq.congr_left ((sum_mul_partial_eq_fderiv ..).symm.trans
    (Finset.sum_congr rfl fun j _ => ?_)))
  by_cases h1 : i = a <;> simp [updateRow_apply, h1, M, mul_comm]

theorem function_span_algebra : ThetaAlgebraicityFromTorsion := by
  refine ⟨fun ι _ _ L α D => ⟨fun _ => up, fun _ => ⟨sub2 (List.subset_append_left ..), sub2 (List.subset_append_right ..)⟩,
    fun _ e _ => pull_mem_span_pow e, fun φ f hf => ?_, fun G hG => ?_, fun v f x => (Finset.sum_apply ..).trans (sum_mul_partial_eq_fderiv ..),
    fun h => ⟨?_, fun _ h' => ?_, fun L' h' => ?_, fun _ _ _ e => is_pfaffian_chain_map_pull e h⟩, fun h => ⟨fun _ => bounded_partials h, exists_tangent_vector_field h⟩⟩,
    fun A B P Q r h ⟨a, ha⟩ => ?_, fun a b x y => ⟨?_, fun h h' => ?_, fun h => ?_⟩⟩
  · obtain ⟨f', h1, rfl⟩ := ((pow_le_pow_left' (span_le_of_generators_mem (L := φ :: L) (V := map _ _) ⟨1, one_mem_span, rfl⟩
      (fun i => ⟨_, coord_mem_span2 (some i), rfl⟩)
      (List.forall_mem_cons.2 ⟨⟨_, coord_mem_span2 none, rfl⟩, fun g hg => ⟨_, mem_span_of_mem_list (List.mem_map_of_mem hg), rfl⟩⟩)) D).trans_eq
        (Submodule.map_pow (W (L.map (pull some))) (pre fun x o => o.elim (φ x) x) D).symm) hf
    exact ⟨f', h1, fun _ => rfl⟩
  · exact Set.mem_of_eq_of_mem (funext fun x => by simp [MvPolynomial.eval_eq]) (sum_mem fun d (hd : d ∈ G.support) =>
      smul_mem _ (G.coeff d) (up ((MvPolynomial.le_totalDegree hd).trans hG) (SetLike.prod_mem_graded (fun n => W L ^ n)
        d _ fun i (_ : i ∈ d.support) => pow_mem_pow _ (coord_mem_span2 i) _)))
  · induction L with
    | nil => exact List.forall_mem_nil _
    | cons φ L ih => exact List.forall_mem_cons.2 ⟨h.2, fun g hg => ⟨(ih h.1 g hg).1, fun j =>
        sub2 (List.subset_cons_self ..) ((ih h.1 g hg).2 j)⟩⟩
  · induction L with
    | nil => trivial
    | cons φ L ih => exact ⟨ih h.1, h.2.1, fun j => up h' (h.2.2 j)⟩
  · induction L with
    | nil => exact h'
    | cons φ L ih => exact ⟨ih h.1, h.2.1, fun j => sub2 (List.cons_subset_cons φ (List.subset_append_left L L')) (h.2.2 j)⟩
  · classical
    obtain ⟨b, hb, hm⟩ := Q.exists_max_image (fun b => (P.filter (r · b)).card) ((h a ha).imp fun _ h => h.1)
    refine ⟨b, hb, _, ⟨Finset.filter_subset _ _, ?_⟩, fun a ha => (Finset.mem_filter.1 ha).2⟩
    exact_mod_cast (Finset.card_le_card fun a ha => Finset.mem_biUnion.2 ((h a ha).imp fun b h =>
      ⟨h.1, Finset.mem_filter.2 ⟨ha, h.2⟩⟩)).trans (Finset.card_biUnion_le_card_mul _ _ _ hm)
  · induction a with
    | zero => rw [Nat.zero_add]; rfl
    | succ a ih => rw [Nat.succ_add]; exact congrArg (2 ^ ·) ih
  · refine (monotone_nat_of_le_succ (f := (slotDegree · x)) (fun _ => Nat.lt_two_pow_self.le) h).trans ?_
    clear h
    induction b with
    | zero => exact h'
    | succ b ih => exact Nat.pow_le_pow_right two_pos ih
  · induction x, h using Nat.le_induction with
    | base => norm_num
    | succ x h ih =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      refine le_trans ?_ (Nat.mul_le_mul_right 2 ih)
      ring_nf; omega

end

end PfaffianCounting.A
