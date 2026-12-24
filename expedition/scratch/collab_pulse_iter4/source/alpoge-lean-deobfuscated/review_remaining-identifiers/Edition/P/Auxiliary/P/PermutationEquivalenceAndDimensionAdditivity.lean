/- Reading edition
Defines equivalence of submodule families up to coordinate permutation, proves
commutativity, associativity and replication identities for block sums, and shows
dimension is additive under stacking, replication and injective integer maps.
-/

module
public import P.Auxiliary.S.SubobjectMembershipCharacterizations

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace ArithmeticModel
namespace ConeFamilies
variable {A : ArithmeticModel} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def EquivariantBasisChanges (S : A.M.Sub ι) (S' : A.M.Sub κ) : Prop := ∃ e : ι ≃ κ, perm_matrix e S = S'

theorem reindex_eq_of_mem_iff {S : A.M.Sub ι} {S' : A.M.Sub κ} (e : ι ≃ κ)
    (h : ∀ x : κ → A.M.W, (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1) : perm_matrix e S = S' := by
  refine sub_ext fun x => ?_
  rw [mem_reindex]
  exact h x

theorem mem_iff_of_reindex_eq {S : A.M.Sub ι} {S' : A.M.Sub κ} {e : ι ≃ κ} (h : perm_matrix e S = S') (x : κ → A.M.W) :
    (fun i => x (e i)) ∈ S.1 ↔ x ∈ S'.1 := by
  subst h
  exact (mem_reindex e S x).symm

theorem EquivariantBasisChanges.refl2 (S : A.M.Sub ι) : EquivariantBasisChanges S S := ⟨Equiv.refl ι, reindex_eq_of_mem_iff _ fun _ => Iff.rfl⟩

theorem EquivariantBasisChanges.symm {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : EquivariantBasisChanges S S') : EquivariantBasisChanges S' S := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, reindex_eq_of_mem_iff _ fun x => ?_⟩
  have key := mem_iff_of_reindex_eq he (fun k => x (e.symm k))
  simp only [Equiv.symm_apply_apply] at key
  exact key.symm

theorem EquivariantBasisChanges.trans {S : A.M.Sub ι} {S' : A.M.Sub κ} {S'' : A.M.Sub μ} (h : EquivariantBasisChanges S S') (h' : EquivariantBasisChanges S' S'') :
    EquivariantBasisChanges S S'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  exact ⟨e.trans f, reindex_eq_of_mem_iff _ fun x => (mem_iff_of_reindex_eq he fun k => x (f k)).trans (mem_iff_of_reindex_eq hf x)⟩

theorem EquivariantBasisChanges.blockSum2 {S : A.M.Sub ι} {S' : A.M.Sub κ} {T : A.M.Sub μ} {T' : A.M.Sub ν} (h : EquivariantBasisChanges S S') (h' : EquivariantBasisChanges T T') :
    EquivariantBasisChanges (blockSum2 S T) (blockSum2 S' T') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  refine ⟨e.sumCongr f, reindex_eq_of_mem_iff _ fun x => ?_⟩
  simp only [mem_blockSum, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
  exact and_congr (mem_iff_of_reindex_eq he fun k => x (.inl k)) (mem_iff_of_reindex_eq hf fun k => x (.inr k))

theorem EquivariantBasisChanges.replicate2 {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : EquivariantBasisChanges S S') (n : ℕ) : EquivariantBasisChanges (replicate2 n S) (replicate2 n S') := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.prodCongr (Equiv.refl _), reindex_eq_of_mem_iff _ fun x => ?_⟩
  simp only [mem_pi2, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
  exact forall_congr' fun j => mem_iff_of_reindex_eq he fun k => x (k, j)

theorem blockSum_comm_reindex (S : A.M.Sub ι) (T : A.M.Sub κ) : EquivariantBasisChanges (blockSum2 S T) (blockSum2 T S) := ⟨Equiv.sumComm ι κ, reindex_eq_of_mem_iff _ fun x => by simp [mem_blockSum, and_comm]⟩

theorem blockSum_assoc_reindex (S : A.M.Sub ι) (T : A.M.Sub κ) (V : A.M.Sub μ) :
    EquivariantBasisChanges (blockSum2 (blockSum2 S T) V) (blockSum2 S (blockSum2 T V)) := ⟨Equiv.sumAssoc ι κ μ, reindex_eq_of_mem_iff _ fun x => by simp [mem_blockSum, and_assoc]⟩

theorem blockSum_empty_right_reindex [IsEmpty κ] (S : A.M.Sub ι) (T : A.M.Sub κ) : EquivariantBasisChanges (blockSum2 S T) S := by
  refine ⟨Equiv.sumEmpty ι κ, reindex_eq_of_mem_iff _ fun x => ?_⟩
  have h0 : (fun k : κ => x (Equiv.sumEmpty ι κ (.inr k))) = 0 := funext fun k => isEmptyElim k
  rw [mem_blockSum, h0]
  simp only [Equiv.sumEmpty_apply_inl]
  exact and_iff_left T.1.zero_mem

theorem copies_blockSum_reindex (n : ℕ) (S : A.M.Sub ι) (T : A.M.Sub κ) :
    EquivariantBasisChanges (replicate2 n (blockSum2 S T)) (blockSum2 (replicate2 n S) (replicate2 n T)) := ⟨Equiv.sumProdDistrib ι κ (Fin n), reindex_eq_of_mem_iff _ fun x => by
  simp [replicate2, mem_pi2, mem_blockSum, forall_and]⟩

theorem copies_sigmaTensor (n : ℕ) (U : ι → A.M.Sub Unit) :
    replicate2 n (LocalModels.productSub U) = LocalModels.productSub fun p : ι × Fin n => U p.1 := by
  refine sub_ext fun x => ?_
  simp only [replicate2, mem_pi2, mem_sigmaTensor_iff, Prod.forall]
  exact forall_comm

theorem copies_copies_reindex (m n : ℕ) (S : A.M.Sub ι) : EquivariantBasisChanges (replicate2 m (replicate2 n S)) (replicate2 (n * m) S) := by
  refine ⟨(Equiv.prodAssoc ι (Fin n) (Fin m)).trans ((Equiv.refl ι).prodCongr finProdFinEquiv),
    reindex_eq_of_mem_iff _ fun x => ?_⟩
  simp only [replicate2, mem_pi2, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.refl_apply]
  constructor
  · intro hx k
    have hk := hx (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
    simp only [Prod.mk.eta, Equiv.apply_symm_apply] at hk
    exact hk
  · intro hx j j'
    exact hx _

def sumProdFinSuccEquiv (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (.inl p.1) (fun j => .inr (p.1, j)) p.2
  left_inv := by rintro (i | ⟨i, j⟩) <;> simp
  right_inv := by
    rintro ⟨i, j⟩
    induction j using Fin.cases <;> simp

theorem reindex_blockSum_stack_succ {n : ℕ} (S : Fin (n + 1) → A.M.Sub ι) :
    perm_matrix (sumProdFinSuccEquiv ι n) (blockSum2 (S 0) (SubmoduleModel.Sub.stack fun j : Fin n => S j.succ)) = SubmoduleModel.Sub.stack S := by
  refine sub_ext fun x => ?_
  simp only [mem_reindex, mem_blockSum, mem_pi2, Fin.forall_fin_succ (P := fun j => (fun i => x (i, j)) ∈ (S j).1)]
  rfl

theorem blockSum_copies_reindex_succ (n : ℕ) (S : A.M.Sub ι) : EquivariantBasisChanges (blockSum2 S (replicate2 n S)) (replicate2 (n + 1) S) := ⟨sumProdFinSuccEquiv ι n, reindex_blockSum_stack_succ fun _ => S⟩

theorem mass_map_of_injective {t : Matrix κ ι ℚ} (ht : Function.Injective (act2 A.M.W t)) (S : A.M.Sub ι) :
    FiniteRankModel.size2 (SubmoduleModel.Sub.map t S : A.M.Sub κ) = FiniteRankModel.size2 S := by
  have hk : SubmoduleModel.Sub.comap2 t (⊥ : A.M.Sub κ) = ⊥ := sub_ext fun x => by
    rw [mem_comap2, mem_bot2, mem_bot2]
    exact ⟨fun hx => ht (hx.trans (map_zero _).symm), fun hx => hx ▸ map_zero _⟩
  rw [FiniteRankModel.dim_eq_map_add_ker t S, hk, inf_bot_eq, FiniteRankModel.dim_bot, add_zero]

theorem EquivariantBasisChanges.mass_eq {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : EquivariantBasisChanges S S') : FiniteRankModel.size2 S = FiniteRankModel.size2 S' := by
  obtain ⟨e, rfl⟩ := h
  refine (mass_map_of_injective (fun x y hxy => ?_) S).symm
  rw [arithmeticAction_permMatrix, arithmeticAction_permMatrix] at hxy
  funext i
  simpa using congrFun hxy (e i)

theorem mass_eq_zero_of_isEmpty [IsEmpty ι] (S : A.M.Sub ι) : FiniteRankModel.size2 S = 0 := by
  have hS : S = ⊥ := sub_ext fun x => by
    have hx : x = 0 := funext fun i => isEmptyElim i
    subst hx
    exact iff_of_true S.1.zero_mem (⊥ : A.M.Sub ι).1.zero_mem
  rw [hS, FiniteRankModel.dim_bot]

theorem mass_stack {n : ℕ} (S : Fin n → A.M.Sub ι) :
    FiniteRankModel.size2 (SubmoduleModel.Sub.stack S : A.M.Sub (ι × Fin n)) = ∑ j, FiniteRankModel.size2 (S j) := FiniteRankModel.dim_prod S

theorem mass_copies (n : ℕ) (S : A.M.Sub ι) : FiniteRankModel.size2 (replicate2 n S) = n * FiniteRankModel.size2 S := by
  rw [replicate2, FiniteRankModel.dim_prod]
  simp

theorem rank_sigmaTensor (U : ι → A.M.Sub Unit) : FiniteRankModel.size2 (LocalModels.productSub U) = ∑ j, FiniteRankModel.size2 (U j) := by
  rw [sigmaTensor_eq_perm_stack, ← EquivariantBasisChanges.mass_eq ⟨Equiv.uniqueProd ι Unit, rfl⟩, FiniteRankModel.dim_prod]

theorem mass_flat_add_mass_complement (S : A.M.Sub (ι ⊕ κ)) : FiniteRankModel.size2 (flat S) + FiniteRankModel.size2 (sharp_inequalities_and_all_degrees S) = FiniteRankModel.size2 S := by
  have hInfEqMap : S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ (projLeft ι κ)) ⊥ = SubmoduleModel.Sub.map (intMatrixCast ℚ (inclRight ι κ)) (flat S) := by
    refine sub_ext fun x => ?_
    rw [mem_inf2, mem_comap2, arithmeticAction_fstProjection, mem_bot2, mem_map2]
    constructor
    · rintro ⟨hx, h0⟩
      have hx' : Sum.elim (fun _ => 0) (fun k => x (.inr k)) = x := by
        funext z
        cases z with
        | inl i => exact (congrFun h0 i).symm
        | inr k => rfl
      refine ⟨fun k => x (.inr k), ?_, ?_⟩
      · rw [mem_flat, hx']
        exact hx
      · rw [arithmeticAction_sndInclusion, hx']
    · rintro ⟨y, hy, rfl⟩
      rw [mem_flat] at hy
      rw [arithmeticAction_sndInclusion]
      exact ⟨hy, rfl⟩
  have hinj : Function.Injective (act2 A.M.W (intMatrixCast ℚ (inclRight ι κ))) := fun y y' hEq => by
    rw [arithmeticAction_sndInclusion, arithmeticAction_sndInclusion] at hEq
    funext k
    exact congrFun hEq (.inr k)
  rw [FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ (projLeft ι κ)) S, hInfEqMap, mass_map_of_injective hinj, add_comm]

omit [Fintype κ] in
theorem arithmeticAction_mul_apply (s : Matrix κ μ ℚ) (t : Matrix μ ι ℚ) (x : ι → A.M.W) :
    act2 A.M.W (s * t) x = act2 A.M.W s (act2 A.M.W t x) := AuxiliaryTheory.arithmeticAction_mul_apply s t x

theorem injective_cast_arithmeticAction {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (act2 A.M.W (intMatrixCast ℚ g)) := by
  classical
  have hq : ∀ u : ι → ℚ, (intMatrixCast ℚ g).mulVec u = 0 → u = 0 := by
    intro u hu
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) Finset.univ u
    choose z hz using fun i => hb i (Finset.mem_univ i)
    have hMulVecZero : g.mulVec z = 0 := by
      funext k
      have hk := congrFun hu k
      apply Int.cast_injective (α := ℚ)
      simp only [Matrix.mulVec, dotProduct, intMatrixCast, Matrix.map_apply, Pi.zero_apply] at hk ⊢
      push_cast
      simp only [algebraMap_int_eq, eq_intCast] at hz
      simp only [hz, zsmul_eq_mul]
      rw [← mul_zero ((b : ℤ) : ℚ), ← hk, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hZZero : z = 0 := hg (hMulVecZero.trans (Matrix.mulVec_zero g).symm)
    funext i
    have hi := hz i
    rw [hZZero, Pi.zero_apply, map_zero, zsmul_eq_mul] at hi
    have hBNeZero : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
    exact (mul_eq_zero.mp hi.symm).resolve_left hBNeZero
  have hinj : Function.Injective (Matrix.toLin' (intMatrixCast ℚ g)) := fun v w hvw => by
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply] at hvw
    exact sub_eq_zero.mp (hq _ (by rw [Matrix.mulVec_sub, hvw, sub_self]))
  obtain ⟨h, hh⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hinj)
  have hs : LinearMap.toMatrix' h * intMatrixCast ℚ g = 1 := by
    rw [← LinearMap.toMatrix'_toLin' (intMatrixCast ℚ g), ← LinearMap.toMatrix'_comp, hh, LinearMap.toMatrix'_id]
  intro x y hxy
  have key := congrArg (act2 A.M.W (LinearMap.toMatrix' h)) hxy
  rwa [← AuxiliaryTheory.arithmeticAction_mul_apply, ← AuxiliaryTheory.arithmeticAction_mul_apply, hs, AuxiliaryTheory.arithmeticAction_one_apply, AuxiliaryTheory.arithmeticAction_one_apply] at key

theorem mass_intMap_of_injective {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (S : A.M.Sub ι) :
    FiniteRankModel.size2 (mapIntMatrix g S) = FiniteRankModel.size2 S := mass_map_of_injective (injective_cast_arithmeticAction hg) S

theorem binEntropy_mass_nonneg (U : A.M.Sub Unit) : 0 ≤ Real.binEntropy (FiniteRankModel.size2 U) := by
  have h0 : 0 ≤ FiniteRankModel.size2 U := ENNReal.toReal_nonneg
  refine Real.binEntropy_nonneg h0 ((FiniteRankModel.dim_strictMono.monotone (le_top : U ≤ ⊤)).trans ?_)
  rw [FiniteRankModel.dim_top, A.mass]
  simp

end ConeFamilies
end ArithmeticModel
end AuxiliaryTheory
