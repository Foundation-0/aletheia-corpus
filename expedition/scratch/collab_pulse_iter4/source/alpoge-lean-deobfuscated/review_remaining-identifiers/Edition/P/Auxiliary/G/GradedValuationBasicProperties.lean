/- Reading edition
Proves monotonicity, nonnegativity, additivity over outer products and tensor powers,
log-cardinality bounds for sums, and existence of ultrafilter limits for graded valuations
of families.
-/

module

public import P.Auxiliary.O.OuterProductsAndReachability

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GradedValuationTheory
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable (ψ : GradedValuation P B G)


private theorem push_ne_zero3 {T : StructuralData B Z W V X} (h : V → V') (hT : T ≠ 0) : T.push h ≠ 0 := by
  obtain ⟨z, w, x, hx⟩ := graded_ne_zero_iff.1 hT
  exact graded_ne_zero_iff.2 ⟨z, w, fun _ => x, hx⟩

theorem val_mono_of_ne_zero {S : StructuralData B Z' W' V' X'} {T : StructuralData B Z W V X} {y' : V' → P} {y : V → P}
    (h : LocallyRestricts S y' T y) (h0 : S ≠ 0) : ψ.val S y' ≤ ψ.val T y := by
  classical
  rcases h with h | ⟨f, κ, c, K, hK, rfl⟩
  · exact absurd h h0
  have hs : weightedGradeMap f κ c T ≠ 0 := fun e => h0 (by rw [e, applyGradedKernel_zero])
  obtain ⟨-, -, x₀, -⟩ := graded_ne_zero_iff.1 hs
  obtain ⟨s, α, β, L, hα, hβ, hL⟩ := hK.exists_finite_label_factorization x₀
  subst hα hβ
  exact (ψ.push α _ h0).symm.trans_le
    ((ψ.res _ (by exact ⟨L, fun _ _ x => hL _ x⟩) (push_ne_zero3 α h0)).trans
    ((ψ.push β _ hs).trans_le (ψ.step _ (weightedGradeMap_forwardStep f κ c T) hs)))

def scalarFamily (B : Type) (c : ℚ) : StructuralData B Unit Unit Empty fun _ => Unit := StructuralData.trivialGrading B fun _ => c

theorem val_scalarFamily (c : ℚ) (y : Empty → P) : ψ.val (scalarFamily B c) y = 0 :=
  ψ.preservesRelation2 _ y fun u => u.elim

theorem scalar_entry_restricts (T : StructuralData B Z W V X) (y : V → P) (y₀ : Empty → P) (z w x) :
    LocallyRestricts (scalarFamily B (T z w x)) y₀ T y := by
  classical
  refine LocallyRestricts.trans (LocallyRestricts.reindex_pullback (Equiv.refl _) id (g := fun _ => x) (fun _ _ _ _ => rfl)
    fun _ _ _ => ?_)
    (LocallyRestricts.weightedContraction (fun b _ => w b) fun b a => if a = z b then 1 else 0)
  simp [scalarFamily, StructuralData.trivialGrading, StructuralData.weightedContraction, prod_ite_zero, ← funext_iff]

open Classical in
def singleEntry (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) : StructuralData B Z W V X :=
  fun z w x => if (z, w, x) = i then c else 0

theorem eq_sum_single_entries (T : StructuralData B Z W V X) : T = ∑ i, singleEntry i (T i.1 i.2.1 i.2.2) := by
  funext z w x
  simp [singleEntry, Finset.sum_apply]

theorem single_entry_restricts_scalar (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) (y : V → P) (y₀ : Empty → P) :
    LocallyRestricts (singleEntry i c) y (scalarFamily B c) y₀ := by
  classical
  refine Or.inr ⟨fun b _ => i.1 b, fun _ _ _ => (), fun b _ a => if a = i.2.1 b then 1 else 0,
    fun a _ => ∏ v, if a v = i.2.2 v then 1 else 0,
    Loc.abelianProd univ fun v _ => DependsOnlyOnLabel.compare_of_coordinate_dependence (p := y v) fun a a' _ _ ha _ => by simp only [ha v rfl], ?_⟩
  funext z w x
  obtain ⟨z₀, w₀, x₀⟩ := i
  simp only [singleEntry, applyGradedKernel, applyKernel, weightedGradeMap, scalarFamily, StructuralData.trivialGrading, Fintype.sum_unique,
    prod_ite_zero, prod_const_one,
    mem_univ, forall_const, Prod.mk.injEq]
  simp only [← funext_iff]
  split_ifs <;> simp_all [eq_comm]

theorem nonneg2 (T : StructuralData B Z W V X) (y : V → P) : 0 ≤ ψ.val T y := by
  by_cases hT : T = 0
  · rw [hT, ψ.zero]
  obtain ⟨z, w, x, hx⟩ := graded_ne_zero_iff.1 hT
  simpa [val_scalarFamily] using val_mono_of_ne_zero ψ (scalar_entry_restricts T y (fun e => e.elim) z w x)
    (trivialGrading_ne_zero_iff.2 (Function.ne_iff.2 ⟨fun e => e.elim, hx⟩))

theorem val_mono2 {S : StructuralData B Z' W' V' X'} {T : StructuralData B Z W V X} {y' : V' → P} {y : V → P}
    (h : LocallyRestricts S y' T y) :
    ψ.val S y' ≤ ψ.val T y := by
  by_cases hS : S = 0
  · rw [hS, ψ.zero]
    exact nonneg2 ψ T y
  · exact val_mono_of_ne_zero ψ h hS

theorem val_eq_of_mutual_local_restrictions {S : StructuralData B Z' W' V' X'} {T : StructuralData B Z W V X} {y' : V' → P} {y : V → P}
    (h : LocallyRestricts S y' T y) (h' : LocallyRestricts T y S y') : ψ.val S y' = ψ.val T y :=
  le_antisymm (val_mono2 ψ h) (val_mono2 ψ h')

theorem height_le_pow_mul_sum (T : StructuralData B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (StructuralData.trivialGrading B (T.weightedContraction u θ)) y ≤ ψ.val T y :=
  val_mono2 ψ (LocallyRestricts.weightedContraction u θ)

theorem exp_val_sum_le {ι : Type} (t : Finset ι) (T : ι → StructuralData B Z W V X) (y : V → P) {e : ℝ}
    (he : 0 ≤ e)
    (h : ∀ i ∈ t, T i ≠ 0 → Real.exp (ψ.val (T i) y / G) ≤ e) (h0 : ∑ i ∈ t, T i ≠ 0) :
    Real.exp (ψ.val (∑ i ∈ t, T i) y / G) ≤ t.card * e := by
  classical
  induction t using Finset.induction_on with
  | empty => simp at h0
  | insert a s ha ih =>
    have ih := fun h0 => ih (fun i hi => h i (mem_insert_of_mem hi)) h0
    rw [sum_insert ha] at h0 ⊢
    rw [card_insert_of_notMem ha, Nat.cast_succ]
    by_cases hA : T a = 0
    · rw [hA, zero_add] at h0 ⊢
      linarith [ih h0]
    by_cases hR : ∑ i ∈ s, T i = 0
    · rw [hR, add_zero]
      linarith [h a (mem_insert_self a s) hA, mul_nonneg s.card.cast_nonneg he]
    linarith [ψ.add y hA hR h0, h a (mem_insert_self a s) hA, ih hR]

theorem val_sum_le_log_card (hG : 0 < G) {ι : Type} [Fintype ι] (T : ι → StructuralData B Z W V X) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → ψ.val (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    ψ.val (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have := exp_val_sum_le ψ univ T y (Real.exp_pos (s / G)).le
    (fun i _ hi => Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h i hi) hG.le)) h0
  rw [card_univ, ← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hG, add_mul,
    div_mul_cancel₀ s hG.ne'] at this
  linarith

theorem val_le_of_label_map (hG : 0 < G) (T : StructuralData B Z W V X) (y : V → P) :
    ψ.val T y ≤ G * Real.log (Fintype.card ((B → Z) × (B → W) × (∀ v, X v))) := by
  by_cases hT : T = 0
  · rw [hT, ψ.zero]
    exact mul_nonneg hG.le (Real.log_natCast_nonneg _)
  rw [eq_sum_single_entries T] at hT ⊢
  simpa using val_sum_le_log_card ψ hG _ y (s := 0)
    (fun i _ => (val_mono2 ψ (single_entry_restricts_scalar i _ y fun e => e.elim)).trans (val_scalarFamily ψ _ _).le) hT

theorem tensor_ne_zero {Y : V → Type} {S : StructuralData B Z W V X} {T : StructuralData B Z' W' V Y}
    (hS : S ≠ 0) (hT : T ≠ 0) : S.tensor2 T ≠ 0 := by
  obtain ⟨z, w, x, hx⟩ := graded_ne_zero_iff.1 hS
  obtain ⟨z', w', x', hx'⟩ := graded_ne_zero_iff.1 hT
  exact graded_ne_zero_iff.2 ⟨fun b => (z b, z' b), fun b => (w b, w' b), fun v => (x v, x' v),
    mul_ne_zero hx hx'⟩

theorem tensor_restricts_outerProduct {Y : V → Type} [∀ v, Fintype (Y v)] (S : StructuralData B Z W V X) (T : StructuralData B Z' W' V Y)
    (y : V → P) :
    LocallyRestricts (S.tensor2 T) y (gradedOuterProduct S T) (Sum.elim y y) :=
  LocallyRestricts.reindex_pullback (Equiv.refl _) id (g := fun a => exists_pow_eval_lower_bound (fun v => (a v).1) fun v => (a v).2)
    (by rintro (v | v) a a' H <;> simp only [exists_pow_eval_lower_bound, H v rfl]) fun _ _ _ => rfl

theorem outerProduct_restricts_tensor {Y : V → Type} [∀ v, Fintype (Y v)] (S : StructuralData B Z W V X) (T : StructuralData B Z' W' V Y)
    (y : V → P) :
    LocallyRestricts (gradedOuterProduct S T) (Sum.elim y y) (S.tensor2 T) y :=
  LocallyRestricts.reindex_pullback (Equiv.refl _) id (g := fun a v => (a (.inl v), a (.inr v)))
    (fun v _ _ H => Prod.ext (H (.inl v) rfl) (H (.inr v) rfl)) fun _ _ _ => rfl

theorem push_restricts (h : V → V') (T : StructuralData B Z W V X) (y : V' → P) : LocallyRestricts (T.push h) y T (y ∘ h) :=
  LocallyRestricts.reindex_pullback (Equiv.refl _) id (IsLocalMap.of_coordinate_maps (fun _ => rfl) fun v (a : ∀ v, X v) => a v)
    fun _ _ _ => rfl

theorem locally_restricts_push (h : V → V') (T : StructuralData B Z W V X) (y : V' → P) : LocallyRestricts T (y ∘ h) (T.push h) y := by
  by_cases hT : T = 0
  · exact Or.inl hT
  obtain ⟨-, -, x₀, -⟩ := graded_ne_zero_iff.1 hT
  refine LocallyRestricts.reindex_pullback (Equiv.refl _) id (g := patchState h x₀) (fun v a a' H => funext fun u => ?_)
    fun _ _ x => ?_
  · unfold patchState
    split_ifs with e
    exacts [H u (by simp [e]), rfl]
  · simp [StructuralData.push, AuxiliaryTheory.push, patchState]

theorem val_gradedOuterProduct {S : StructuralData B Z W V X} {T : StructuralData B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0)
    (y : V → P) (y' : V' → P) : ψ.val (gradedOuterProduct S T) (Sum.elim y y') = ψ.val S y + ψ.val T y' := by
  have := ψ.mul (Sum.elim y y') (push_ne_zero3 Sum.inl hS) (push_ne_zero3 Sum.inr hT)
  rw [ψ.push _ _ hS, ψ.push _ _ hT] at this
  exact (val_eq_of_mutual_local_restrictions ψ (((locally_restricts_push Sum.inl S _).outerProduct_right.trans
    (locally_restricts_push Sum.inr T _).outerProduct_left).trans
    (outerProduct_restricts_tensor _ _ _)) ((tensor_restricts_outerProduct _ _ _).trans ((push_restricts Sum.inr T _).outerProduct_left.trans
    (push_restricts Sum.inl S _).outerProduct_right))).trans this

def gradedBigTensor {n : ℕ} (T : Fin n → StructuralData B Z W V X) :
    StructuralData B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
  fun z w x => ∏ i, T i (fun b => z b i) (fun b => w b i) fun v => x v i

theorem gradedBigTensor_ne_zero {n : ℕ} {T : Fin n → StructuralData B Z W V X} (h : ∀ i, T i ≠ 0) : gradedBigTensor T ≠ 0 := by
  choose z w x hx using fun i => graded_ne_zero_iff.1 (h i)
  exact graded_ne_zero_iff.2 ⟨fun b i => z i b, fun b i => w i b, fun v i => x i v,
    prod_ne_zero_iff.2 fun i _ => hx i⟩

theorem val_gradedBigTensor {n : ℕ} (T : Fin n → StructuralData B Z W V X) (h : ∀ i, T i ≠ 0) (y : V → P) :
    ψ.val (gradedBigTensor T) y = ∑ i, ψ.val (T i) y := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_zero]
    refine le_antisymm ((val_mono2 ψ (LocallyRestricts.reindex_pullback (Equiv.ofUnique _ Unit) (fun _ => ())
      (g := fun _ e => e.elim) (fun v => v.elim) fun _ _ _ => ?_
      : LocallyRestricts _ _ (scalarFamily B 1) fun e => e.elim)).trans
      (val_scalarFamily ψ 1 _).le) (nonneg2 ψ _ y)
    simp [gradedBigTensor, scalarFamily, StructuralData.trivialGrading]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih _ fun i => h _, ← ψ.mul y (h 0) (gradedBigTensor_ne_zero fun i => h _)]
    refine val_eq_of_mutual_local_restrictions ψ (LocallyRestricts.reindex_pullback (Fin.consEquiv fun _ => Z).symm (fun a => (a 0, Fin.tail a))
      (IsLocalMap.of_coordinate_maps (h := id) (fun _ => rfl) fun v (a : Fin (n + 1) → X v) => (a 0, Fin.tail a))
      fun _ _ _ => ?_)
      (LocallyRestricts.reindex_pullback (Fin.consEquiv fun _ => Z) (fun a => Fin.cons a.1 a.2)
      (IsLocalMap.of_coordinate_maps (h := id) (fun _ => rfl) fun v (a : X v × (Fin n → X v)) =>
        (Fin.cons a.1 a.2 : Fin (n + 1) → X v)) fun _ _ _ => ?_) <;>
    simp [gradedBigTensor, StructuralData.tensor2, AuxiliaryTheory.tensor2, Fin.prod_univ_succ, Fin.consEquiv, Fin.tail]

theorem pow (T : StructuralData B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.scale2 n) y = n * ψ.val T y := by
  by_cases hT : T = 0
  · subst hT
    rcases n with _ | n
    · exact (val_gradedBigTensor ψ (fun _ => (0 : StructuralData B Z W V X)) Fin.elim0 y).trans (by simp)
    · have : (0 : StructuralData B Z W V X).scale2 (n + 1) = 0 := by
        funext z w x
        simp [StructuralData.scale2, Fin.prod_univ_succ]
      simp [this, ψ.zero]
  · rw [show T.scale2 n = gradedBigTensor fun _ => T from rfl, val_gradedBigTensor ψ _ fun _ => hT]
    simp

theorem exists_ultralimit2 {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → GradedValuation P B G) :
    ∃ ψ : GradedValuation P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : StructuralData B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) := by
  have key : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
      [∀ v, Fintype (X v)] (T : StructuralData B Z W V X) (y : V → P),
      Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (limUnder 𝒰 fun i => (Ψ i).val T y)) := fun T y => by
    obtain ⟨L, -, hL⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map fun i => (Ψ i).val T y)
      (Ultrafilter.mem_map.2 (Filter.univ_mem' fun i => ⟨nonneg2 (Ψ i) T y, val_le_of_label_map (Ψ i) hG T y⟩))
    exact tendsto_nhds_limUnder ⟨L, by rwa [Ultrafilter.coe_map] at hL⟩
  refine ⟨⟨fun T y => limUnder 𝒰 fun i => (Ψ i).val T y, fun y => ?_, fun y hr h0 => ?_,
    fun y hr h0 => ?_, fun y hS hT => ?_, fun h T y hT => ?_, fun T y hy => ?_,
    fun y hS hT h0 => ?_⟩, key⟩
  · exact tendsto_nhds_unique (key 0 y) (tendsto_const_nhds.congr fun i => ((Ψ i).zero y).symm)
  · exact le_of_tendsto_of_tendsto' (key _ y) (key _ y) fun i => (Ψ i).res y hr h0
  · exact le_of_tendsto_of_tendsto' (key _ y) (key _ y) fun i => (Ψ i).step y hr h0
  · exact tendsto_nhds_unique (key _ y)
      (((key _ y).add (key _ y)).congr fun i => ((Ψ i).mul y hS hT).symm)
  · exact tendsto_nhds_unique (key _ y)
      ((key _ (y ∘ h)).congr fun i => ((Ψ i).push h y hT).symm)
  · exact tendsto_nhds_unique (key _ y)
      (tendsto_const_nhds.congr fun i => ((Ψ i).preservesRelation2 T y hy).symm)
  · exact le_of_tendsto_of_tendsto' ((key _ y).div_const G).rexp
      (((key _ y).div_const G).rexp.add ((key _ y).div_const G).rexp)
      fun i => (Ψ i).add y hS hT h0

end AuxiliaryTheory.PlanarValuation.GradedValuationTheory
