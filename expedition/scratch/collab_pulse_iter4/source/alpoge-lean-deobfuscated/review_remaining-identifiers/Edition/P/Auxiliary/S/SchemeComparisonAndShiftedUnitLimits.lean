/- Reading edition
Establishes comparison and column replacement bounds for standard schemes and uses
Gaussian hinge estimates to prove convergence under adjoining increasingly shifted
identity columns.
-/

module
public import P.Auxiliary.R.RealizationUpperRays
public import P.Auxiliary.G.GaussianHingeBounds

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory

variable {N : Type} [SizedIndex N] {Q : PartitionPath N → Prop} {J f : Functional N} {Δ : ℕ → Functional N}
  {ρ κ ρ' κ' : Type}

namespace PathScheme
def joinShiftedUnit [DecidableEq ρ] (s : PathScheme N ρ κ) (φ : ℝ) : PathScheme N ρ (κ ⊕ ρ) :=
  ⟨fromCols s.v 1, Sum.elim s.x fun _ => PartitionPath.zeroPath, Sum.elim s.β fun _ => -φ⟩
def shiftedPair (x : PartitionPath N) (β : ℝ) (x' : PartitionPath N) (β' : ℝ) : PathScheme N Unit Bool :=
  ⟨of fun _ _ => 1, fun b => if b then x' else x, fun b => if b then β' else β⟩

private def appendDuplicateColumn (s : PathScheme N ρ κ) (i : κ) (x' : PartitionPath N) (β' : ℝ) : PathScheme N ρ (κ ⊕ Unit) :=
  ⟨fromCols s.v (of fun j _ => s.v j i), Sum.elim s.x fun _ => x', Sum.elim s.β fun _ => β'⟩

theorem admissible_append_identity [DecidableEq ρ] {s : PathScheme N ρ κ} (hz : Q PartitionPath.zeroPath) (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    (s.joinShiftedUnit φ).IsStandard Q :=
  ⟨fun i => Sum.rec hx (fun _ => hz) i, fun j => ⟨.inr j, fun j' => by simp [joinShiftedUnit, Matrix.one_apply]⟩⟩
theorem admissible_weighted_pair {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) : (shiftedPair x β x' β').IsStandard Q :=
  ⟨fun b => by cases b <;> simp [shiftedPair, hx, hx'], fun _ => ⟨false, fun _ => by simp [shiftedPair]⟩⟩
private theorem is_standard_pair {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (pairOfPaths x x' ϑ).IsStandard Q :=
  ⟨fun b => by cases b <;> simp [pairOfPaths, hx, hx'], fun _ => ⟨false, fun _ => by simp [pairOfPaths]⟩⟩
theorem isStandard_diagonal [DecidableEq ρ] {x : ρ → PartitionPath N} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (diagonal x β).IsStandard Q :=
  ⟨hx, fun j => ⟨j, fun j' => by simp [diagonal, Matrix.one_apply]⟩⟩
theorem IsStandard.glueWith [DecidableEq ρ] [DecidableEq ρ'] {s : PathScheme N ρ κ} {s' : PathScheme N ρ' κ'} (h : s.IsStandard Q)
    (h' : ∀ i, Q (s'.x i)) {u : Matrix ρ κ' ℤ}
    (hu : ∀ j, ∃ i, (∀ j', s'.v j' i = if j' = j then 1 else 0) ∧ ∀ k, u k i = 0) : (s.glueWith u s').IsStandard Q := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · exact Sum.rec h.1 h' i
  · rcases j with j | j
    · obtain ⟨i, hi⟩ := h.2 j
      exact ⟨.inl i, fun j' => by rcases j' with j' | j' <;> simp [PathScheme.glueWith, hi]⟩
    · obtain ⟨i, hi, hu0⟩ := hu j
      exact ⟨.inr i, fun j' => by rcases j' with j' | j' <;> simp [PathScheme.glueWith, hi, hu0]⟩
theorem IsStandard.directSum [DecidableEq ρ] [DecidableEq ρ'] {s : PathScheme N ρ κ} {s' : PathScheme N ρ' κ'} (h : s.IsStandard Q)
    (h' : s'.IsStandard Q) : (s.directSum s').IsStandard Q :=
  h.glueWith h'.1 fun j => let ⟨i, hi⟩ := h'.2 j; ⟨i, hi, fun _ => rfl⟩
end PathScheme

namespace IsAdmissibleFunctional
variable (h : IsAdmissibleFunctional Q f) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include h

theorem height_le_of_column_map {s : PathScheme N ρ κ} {s' : PathScheme N ρ' κ'} (hs : s.IsStandard Q) (hs' : s'.IsStandard Q) (e : ρ' ≃ ρ)
    (c : κ' → κ) (hWitness : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i ≤ s.β (c i)) : f s' ≤ f s := by
  classical
  refine h.mono s s' ((1 : Matrix ρ ρ ℤ).submatrix e (Equiv.refl ρ))
    ((1 : Matrix ρ ρ ℤ).submatrix (Equiv.refl ρ) e) (of fun k i => if c i = k then 1 else 0) hs hs'
        ?_ ?_ ?_ ?_
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one]; exact Matrix.submatrix_one_equiv _
  · ext j i; simp [Matrix.mul_apply, Matrix.one_apply, hWitness]
  · intro k i hq
    obtain rfl : c i = k := by by_contra hNonzero; simp [hNonzero] at hq
    exact ⟨(hx i).symm, hβ i⟩

theorem height_eq_of_reindex {s : PathScheme N ρ κ} {s' : PathScheme N ρ' κ'} (hs : s.IsStandard Q) (hs' : s'.IsStandard Q) (e : ρ' ≃ ρ)
    (c : κ' ≃ κ) (hWitness : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i = s.β (c i)) : f s' = f s :=
  le_antisymm (h.height_le_of_column_map hs hs' e c hWitness hx fun i => (hβ i).le)
    (h.height_le_of_column_map hs' hs e.symm c.symm (fun j i => by simpa using (hWitness (e.symm j) (c.symm i)).symm)
      (fun i => by simpa using (hx (c.symm i)).symm) fun i => by simpa using (hβ (c.symm i)).ge)

theorem weighted_pair_eq_tower_add {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (PathScheme.shiftedPair x β x' β') = f (PathScheme.pairOfPaths x x' (β' - β)) + β := by
  have e : PathScheme.shiftedPair x β x' β' = (PathScheme.pairOfPaths x x' (β' - β)).withShifts fun i => (PathScheme.pairOfPaths x x' (β' - β)).β i
      + β := by
    simp only [PathScheme.shiftedPair, PathScheme.pairOfPaths, PathScheme.withShifts]
    congr 1
    funext b
    cases b <;> simp
  rw [e, h.raise _ β (PathScheme.is_standard_pair hx hx' _)]
  simp

theorem weighted_pair_comm {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (PathScheme.shiftedPair x β x' β') = f (PathScheme.shiftedPair x' β' x β) :=
  h.height_eq_of_reindex (PathScheme.admissible_weighted_pair hx' hx β' β) (PathScheme.admissible_weighted_pair hx hx' β β') (Equiv.refl Unit)
    (Function.Involutive.toPerm _ Bool.not_not) (fun _ _ => rfl) (fun b => by cases b <;> rfl)
    fun b => by cases b <;> rfl

theorem weighted_pair_self {x : PartitionPath N} (hx : Q x) (β : ℝ) : f (PathScheme.shiftedPair x β x β) = β := by
  have hd : (PathScheme.diagonal (fun _ : Unit => x) fun _ => β).IsStandard Q := PathScheme.isStandard_diagonal (fun _ => hx) _
  have ht := PathScheme.admissible_weighted_pair hx hx β β
  have hDiagEval : f (PathScheme.diagonal (fun _ : Unit => x) fun _ => β) = β := by rw [h.diag _ _ fun _ => hx]; simp
  refine (le_antisymm ?_ ?_).trans hDiagEval
  · exact h.height_le_of_column_map hd ht (Equiv.refl Unit) (fun _ => ()) (fun _ _ => by simp [PathScheme.shiftedPair, PathScheme.diagonal])
      (fun _ => by simp [PathScheme.shiftedPair, PathScheme.diagonal]) fun _ => by simp [PathScheme.shiftedPair, PathScheme.diagonal]
  · exact h.height_le_of_column_map ht hd (Equiv.refl Unit) (fun _ => false) (fun _ _ => by simp [PathScheme.shiftedPair, PathScheme.diagonal])
      (fun _ => by simp [PathScheme.shiftedPair, PathScheme.diagonal]) fun _ => by simp [PathScheme.shiftedPair, PathScheme.diagonal]

theorem height_update_le {s : PathScheme N ρ κ} (hs : s.IsStandard Q) [DecidableEq κ] (i : κ) {x' : PartitionPath N} (hx' : Q x') (β' : ℝ) :
    f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ + s.β i ≤
      f s + f (PathScheme.shiftedPair (s.x i) (s.β i) x' β') := by
  have hS : (s.appendDuplicateColumn i x' β').IsStandard Q :=
    ⟨fun c => Sum.rec hs.1 (fun _ => hx') c, fun j =>
      let ⟨k, hk⟩ := hs.2 j; ⟨.inl k, by simpa [PathScheme.appendDuplicateColumn] using hk⟩⟩
  have h1 : f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ ≤ f (s.appendDuplicateColumn i x' β') := by
    refine h.height_le_of_column_map hS ⟨fun c => ?_, hs.2⟩ (Equiv.refl ρ) (fun k => if k = i then .inr () else
        .inl k)
      (fun j k => ?_) (fun k => ?_) (fun k => ?_)
    · by_cases hc : c = i <;> simp [hc, hx', hs.1 c]
    all_goals by_cases hk : k = i <;> simp [PathScheme.appendDuplicateColumn, hk]
  set D : PathScheme N Unit Unit := PathScheme.diagonal (fun _ => s.x i) fun _ => s.β i with hD
  set T := PathScheme.shiftedPair (s.x i) (s.β i) x' β' with hT
  set u : Matrix Unit (κ ⊕ Unit) ℤ := of fun _ c => Sum.elim (fun _ => 0) (fun _ => 1) c with hu
  set c0 : Matrix ρ Unit ℤ := of fun j _ => s.v j i with hc0
  set q : Matrix (Bool ⊕ κ) (Unit ⊕ (κ ⊕ Unit)) ℤ := of fun a b => Sum.elim
    (fun _ => (if a = .inl false then 1 else 0) - if a = .inr i then 1 else 0)
    (Sum.elim (fun k => if a = .inr k then 1 else 0) fun _ => if a = .inl true then 1 else 0) b with
        hq
  have hDStandard : D.IsStandard Q := PathScheme.isStandard_diagonal (fun _ => hs.1 i) _
  have hTQ : T.IsStandard Q := PathScheme.admissible_weighted_pair (hs.1 i) hx' _ _
  have hB : (D.glueWith u (s.appendDuplicateColumn i x' β')).IsStandard Q := hDStandard.glueWith hS.1 fun j =>
    let ⟨k, hk⟩ := hs.2 j; ⟨.inl k, by simpa [PathScheme.appendDuplicateColumn] using hk, fun _ => by simp [hu]⟩
  have hfD : f D = s.β i := by rw [hD, h.diag _ _ fun _ => hs.1 i]; simp
  have h2 := h.sum_le_glue D u _ hDStandard hS hB
  have h3 := h.add D _ hDStandard hS
  have h4 := h.add T s hTQ hs
  have h5 : f (D.glueWith u (s.appendDuplicateColumn i x' β')) ≤ f (T.directSum s) := by
    refine h.mono (T.directSum s) _ (fromBlocks 1 0 c0 1) (fromBlocks 1 0 (-c0) 1) q (hTQ.directSum hs) hB
      (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply]) ?_ ?_
    · ext r b
      rcases r with r | r <;> rcases b with b | b | b <;>
        simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, hq, hc0, hu, hD, hT,
            PathScheme.directSum, PathScheme.glueWith, PathScheme.diagonal,
          PathScheme.shiftedPair, PathScheme.appendDuplicateColumn]
    · intro a b hab
      rcases a with (⟨⟩ | ⟨⟩) | k <;> rcases b with ⟨⟩ | k' | ⟨⟩ <;>
        simp [hq, hD, hT, PathScheme.directSum, PathScheme.glueWith, PathScheme.diagonal, PathScheme.shiftedPair, PathScheme.appendDuplicateColumn] at hab ⊢
      all_goals subst hab; simp
  linarith

theorem height_replace_columns_le {s : PathScheme N ρ κ} (hs : s.IsStandard Q) {x' : κ → PartitionPath N} (hx' : ∀ i, Q (x' i)) (β' : κ → ℝ) :
    f ⟨s.v, x', β'⟩ ≤ f s + ∑ i, (f (PathScheme.shiftedPair (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := by
  classical
  suffices H : ∀ A : Finset κ, f ⟨s.v, fun i => if i ∈ A then x' i else s.x i,
      fun i => if i ∈ A then β' i else s.β i⟩ ≤ f s + ∑ i ∈ A, (f (PathScheme.shiftedPair (s.x i) (s.β i) (x' i)
          (β' i)) - s.β i) by
    simpa using H Finset.univ
  intro A
  refine Finset.induction_on A ?_ ?_
  · simp
  · intro a A ha ih
    set updatedState : PathScheme N ρ κ := ⟨s.v, fun i => if i ∈ A then x' i else s.x i, fun i => if i ∈ A then β' i
        else s.β i⟩
      with hsA
    have hWitness : updatedState.IsStandard Q := ⟨fun i => by simp only [hsA]; split_ifs; exacts [hx' i, hs.1 i], hs.2⟩
    have key := h.height_update_le hWitness a (hx' a) (β' a)
    rw [show updatedState.x a = s.x a by simp [hsA, ha], show updatedState.β a = s.β a by simp [hsA, ha]] at key
    have affine_height_linear_forms_le_add_const : (⟨s.v, fun i => if i ∈ insert a A then x' i else s.x i,
        fun i => if i ∈ insert a A then β' i else s.β i⟩ : PathScheme N ρ κ) =
        ⟨updatedState.v, Function.update updatedState.x a (x' a), Function.update updatedState.β a (β' a)⟩ := by
      simp only [hsA, PathScheme.mk.injEq, true_and]
      constructor <;> funext j <;> by_cases hj : j = a <;> simp [hj]
    rw [affine_height_linear_forms_le_add_const, Finset.sum_insert ha]
    linarith

theorem height_le_append_identity {s : PathScheme N ρ κ} (hz : Q PartitionPath.zeroPath) (hs : s.IsStandard Q) (φ : ℝ) : f s ≤ f (s.joinShiftedUnit φ) :=
  h.height_le_of_column_map (PathScheme.admissible_append_identity hz hs.1 φ) hs (Equiv.refl ρ) Sum.inl (fun _ _ => by simp [PathScheme.joinShiftedUnit])
    (fun _ => rfl) fun _ => le_rfl
end IsAdmissibleFunctional

section Model
variable [DecidableEq N] (hQ : ChainClosure Q)
include hQ

theorem ChainClosure.tower_zero_bounds (hp : ∀ I x x' ϑ, Q x → Q x' → PartitionPath.ComparableOn I x x' →
      f (PathScheme.pairOfPaths x x' ϑ) ≤ ϑ + gaussianHinge (PartitionPath.quantileDist I x x') ϑ) {x : PartitionPath N} (hx : Q x) (ϑ : ℝ) :
    f (PathScheme.pairOfPaths x PartitionPath.zeroPath ϑ) - ϑ ≤ gaussianHinge x.norm ϑ ∧
      f (PathScheme.pairOfPaths PartitionPath.zeroPath x ϑ) - ϑ ≤ gaussianHinge x.norm ϑ := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hd : PartitionPath.quantileDist I x PartitionPath.zeroPath = x.norm := hI.dist_zero_eq_norm
  have hd' : PartitionPath.quantileDist I PartitionPath.zeroPath x = x.norm := by
    rw [← hd]; unfold PartitionPath.quantileDist; congr 1
    exact intervalIntegral.integral_congr fun t _ => by ring
  constructor
  · have := hp I x PartitionPath.zeroPath ϑ hx hQ.zero hI.compatible_zero2
    rw [hd] at this; linarith
  · have := hp I PartitionPath.zeroPath x ϑ hQ.zero hx hI.compatible_zero2.symm
    rw [hd'] at this; linarith

variable (h : IsPartitionModel Q J Δ) (hf : NestedPowerBound Q J f)
include h hf
omit hQ in
theorem NestedPowerBound.tower_height_le (I : Finset N) (x x' : PartitionPath N) (ϑ : ℝ) (hx : Q x) (hx' : Q x') (hc : PartitionPath.ComparableOn I x x') :
    f (PathScheme.pairOfPaths x x' ϑ) ≤ ϑ + gaussianHinge (PartitionPath.quantileDist I x x') ϑ :=
  (hf.le _ (PathScheme.is_standard_pair hx hx' ϑ)).trans_eq (h.pair I x x' ϑ hx hx' hc)

theorem NestedPowerBound.tower_zero_bounds {x : PartitionPath N} (hx : Q x) (ϑ : ℝ) :
    f (PathScheme.pairOfPaths x PartitionPath.zeroPath ϑ) - ϑ ≤ gaussianHinge x.norm ϑ ∧
      f (PathScheme.pairOfPaths PartitionPath.zeroPath x ϑ) - ϑ ≤ gaussianHinge x.norm ϑ :=
  hQ.tower_zero_bounds (fun I _ _ ϑ hx hx' hc => NestedPowerBound.tower_height_le h hf I _ _ ϑ hx hx' hc) hx ϑ

theorem NestedPowerBound.tendsto_append_identity_height [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : PathScheme N ρ κ} (hs : s.IsStandard Q) :
    Tendsto (fun φ => f (s.joinShiftedUnit φ)) atTop (𝓝 (f s)) := by
  classical
  choose k hk using hs.2
  set D : PathScheme N ρ (κ ⊕ ρ) := ⟨fromCols s.v 1, Sum.elim s.x (s.x ∘ k), Sum.elim s.β (s.β ∘ k)⟩ with
      hD
  have hDStandard : D.IsStandard Q :=
    ⟨fun c => Sum.rec hs.1 (fun c => hs.1 (k c)) c, fun j => ⟨.inr j, fun j' => by simp [hD, Matrix.one_apply]⟩⟩
  have hDf : f D ≤ f s := hf.additionLawsExistIff.height_le_of_column_map hs hDStandard (Equiv.refl ρ) (Sum.elim id k)
    (fun j c => by rcases c with c | c <;> simp [hD, hk, Matrix.one_apply])
    (fun c => by rcases c with c | c <;> rfl) fun c => by rcases c with c | c <;> exact le_rfl
  have hShiftBound : ∀ φ, f (s.joinShiftedUnit φ) ≤ f s + ∑ j, gaussianHinge (s.x (k j)).norm (s.β (k j) - -φ) := by
    intro φ
    have hr := hf.additionLawsExistIff.height_replace_columns_le hDStandard (x' := Sum.elim s.x fun _ => PartitionPath.zeroPath)
      (fun c => Sum.rec hs.1 (fun _ => hQ.zero) c) (Sum.elim s.β fun _ => -φ)
    have h1 : ∀ j, f (PathScheme.shiftedPair (s.x (k j)) (s.β (k j)) PartitionPath.zeroPath (-φ)) - s.β (k j) ≤
        gaussianHinge (s.x (k j)).norm (s.β (k j) - -φ) := fun j => by
      rw [hf.additionLawsExistIff.weighted_pair_comm (hs.1 _) hQ.zero, hf.additionLawsExistIff.weighted_pair_eq_tower_add hQ.zero (hs.1 _)]
      have := (NestedPowerBound.tower_zero_bounds hQ h hf (hs.1 (k j)) (s.β (k j) - -φ)).2
      linarith
    have hsum : ∑ c : κ ⊕ ρ, (f (PathScheme.shiftedPair (D.x c) (D.β c) (Sum.elim s.x (fun _ => PartitionPath.zeroPath) c)
        (Sum.elim s.β (fun _ => -φ) c)) - D.β c) ≤ ∑ j, gaussianHinge (s.x (k j)).norm (s.β (k j) -
            -φ) := by
      simpa [Fintype.sum_sum_type, hD, hf.additionLawsExistIff.weighted_pair_self (hs.1 _)] using Finset.sum_le_sum fun j _ => h1 j
    exact hr.trans (by linarith)
  have affine_height_linear_forms_le_add_const : Tendsto (fun φ => f s + ∑ j, gaussianHinge (s.x (k j)).norm (s.β (k j) - -φ)) atTop
      (𝓝 (f s)) := by
    simpa using tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun j _ =>
      (tendsto_gaussianHinge_atTop _).comp (tendsto_atTop_add_const_left atTop (s.β (k j)) tendsto_id))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds affine_height_linear_forms_le_add_const
    (fun φ => hf.additionLawsExistIff.height_le_append_identity hQ.zero hs φ) hShiftBound
end Model

end AuxiliaryTheory
