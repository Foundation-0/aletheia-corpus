/- Reading edition
Defines integer gradings by orthogonal idempotent endomorphisms with square-summable
weighted dimensions, builds diagonal operators and tail subspaces, and shows they produce
opposite filtrations whose split subspaces are exactly the grading-stable ones.
-/

module

public import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps
public import P.Auxiliary.E.EndomorphismImagesOfSubobjects
import P.Auxiliary.F.FiltrationIntegrabilityAndSummability
@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}
def endoRange (f : M.toSubmoduleModel.endomorphismAlgebra) : M.Sub Unit := SubmoduleModel.Sub.mapEnd f ⊤
def Stab (f : M.toSubmoduleModel.endomorphismAlgebra) (S : M.Sub Unit) : Prop := S.mapEnd f ≤ S
theorem dim_endoMap_unit (u : M.toSubmoduleModel.endomorphismAlgebraˣ) {ι : Type} [Fintype ι] (S : M.Sub ι) :
    FiniteRankModel.size2 (M := M) (S.mapEnd u.1) = FiniteRankModel.size2 S := by
  obtain ⟨φ, hφ, happ⟩ := FiniteRankModel.exists_hom_of_unit u; rw [← happ]; exact hφ ι S
theorem exists_unit_hom (u : M.toSubmoduleModel.endomorphismAlgebraˣ) : ∃ φ : M.toSubmoduleModel.Hom M.toSubmoduleModel,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), φ.app ι S = S.mapEnd u.1 := by
  obtain ⟨φ, -, happ⟩ := FiniteRankModel.exists_hom_of_unit u; exact ⟨φ, fun ι _ S => happ ι S⟩
def unitHom (u : M.toSubmoduleModel.endomorphismAlgebraˣ) : M.toSubmoduleModel.Hom M.toSubmoduleModel := (exists_unit_hom u).choose
theorem unitHom_app (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (ι : Type) [Fintype ι] (S : M.Sub ι) : (unitHom u).app ι S =
    S.mapEnd u.1 := (exists_unit_hom u).choose_spec ι S
theorem dim_unitHom_app (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (S : M.Sub Unit) : FiniteRankModel.size2 (M := M) ((unitHom u).app Unit S)
    = FiniteRankModel.size2 S := by
  rw [unitHom_app]; exact dim_endoMap_unit u S
def unitAction (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (x : M.F) : M.F := FiniteRankModel.mapFiltration (unitHom u) (dim_unitHom_app u) x
theorem unitAction_step (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (x : M.F) (a : ℝ) : (unitAction u x).step a = (x.step a).mapEnd
    u.1 := unitHom_app u Unit (x.step a)
theorem unitAction_mul (u u' : M.toSubmoduleModel.endomorphismAlgebraˣ) (x : M.F) : unitAction (u * u') x = unitAction u (unitAction u' x) := by
  refine Filtration2.ext (funext fun a => ?_)
  rw [unitAction_step, unitAction_step, unitAction_step, Units.val_mul, SubmoduleModel.Sub.mapEnd_mul]
theorem unitAction_box (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (x y : M.F) : unitAction u (x ⊞₂ y) = unitAction u x ⊞₂ unitAction u y :=
  FiniteRankModel.isoTransfer_add _ _ x y
theorem unitAction_smul (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (c : ℝ≥0) (x : M.F) : unitAction u (c • x) = c • unitAction u x :=
  FiniteRankModel.isoTransfer_smul _ _ c x
theorem unitAction_gram (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (x y : M.F) : pairing2 (unitAction u x) (unitAction u y) = pairing2 x y :=
  inner_isometry_of_map_zero (FiniteRankModel.isometry_isoTransfer _ _) (FiniteRankModel.isoTransfer_zero _ _) x y
theorem unitAction_eq_of_stab {u : M.toSubmoduleModel.endomorphismAlgebraˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : unitAction u x = x := by
  refine Filtration2.ext (funext fun a => ?_); rw [unitAction_step]
  exact FiniteRankModel.eq_of_le_of_dim_le (h a) (dim_endoMap_unit u _).ge
section Calculus
variable {e f g : M.toSubmoduleModel.endomorphismAlgebra} {S : M.Sub Unit}
theorem endoRange_mul (f g : M.toSubmoduleModel.endomorphismAlgebra) : endoRange (f * g) = (endoRange g).mapEnd f := SubmoduleModel.Sub.mapEnd_mul f g ⊤
theorem endoRange_mul_le_left (f g : M.toSubmoduleModel.endomorphismAlgebra) : endoRange (f * g) ≤ endoRange f := SubmoduleModel.Sub.endoMap_mul_top_le f g
theorem endoRange_add_le_sup (f g : M.toSubmoduleModel.endomorphismAlgebra) : endoRange (f + g) ≤ endoRange f ⊔ endoRange g := SubmoduleModel.Sub.mapEnd_add_le f g ⊤
theorem endoRange_eq_bot_iff : endoRange f = ⊥ ↔ f = 0 := SubmoduleModel.Sub.endoMap_top_eq_bot_iff
theorem endoRange_le_iff_mul_eq (he : e * e = e) : endoRange f ≤ endoRange e ↔ e * f = f := SubmoduleModel.Sub.endoMap_top_le_iff_mul_eq he
theorem endoMap_le_endoRange (f : M.toSubmoduleModel.endomorphismAlgebra) (S : M.Sub Unit) : S.mapEnd f ≤ endoRange f :=
  SubmoduleModel.Sub.map_end_mono f le_top
theorem dim_endoRange (f : M.toSubmoduleModel.endomorphismAlgebra) : FiniteRankModel.size2 (endoRange f) = FiniteRankModel.growthRate f := rfl
theorem Stab.topPath (S : M.Sub Unit) : Stab 0 S := (SubmoduleModel.Sub.mapEnd_zero S).trans_le bot_le
theorem Stab.one2 (S : M.Sub Unit) : Stab 1 S := (SubmoduleModel.Sub.mapEnd_one S).le
theorem Stab.mul (hf : Stab f S) (hg : Stab g S) : Stab (f * g) S :=
  (SubmoduleModel.Sub.mapEnd_mul f g S).trans_le ((SubmoduleModel.Sub.map_end_mono f hg).trans hf)
theorem Stab.add (hf : Stab f S) (hg : Stab g S) : Stab (f + g) S :=
  (SubmoduleModel.Sub.mapEnd_add_le f g S).trans (sup_le hf hg)
theorem Stab.sub2 (hf : Stab f S) (hg : Stab g S) : Stab (f - g) S :=
  (SubmoduleModel.Sub.endoMap_sub_le_sup f g S).trans (sup_le hf hg)
theorem Stab.smul (c : K) (hf : Stab f S) : Stab (c • f) S := (SubmoduleModel.Sub.endoMap_smul_le c f S).trans hf
theorem Stab.sum2 {J : Type*} {s : Finset J} {a : J → M.toSubmoduleModel.endomorphismAlgebra} (h : ∀ j ∈ s, Stab (a j) S) :
    Stab (∑ j ∈ s, a j) S := SubmoduleModel.Sub.endoMap_sum_le h
theorem eq_zero_of_rank_bound_tendsto_zero {α : Type*} {l : Filter α} [l.NeBot] {r : α → ℝ} (hr : Tendsto r l (𝓝 0))
    (h : ∀ᶠ n in l, FiniteRankModel.growthRate f ≤ r n) : f = 0 :=
  FiniteRankModel.rank_eq_zero_iff2.1 (le_antisymm (ge_of_tendsto hr h) (FiniteRankModel.growth_rate_nonneg2 f))
end Calculus
structure IntegerGrading (M : FiniteRankModel.{0} K) where
  π : ℤ → M.toSubmoduleModel.endomorphismAlgebra
  idem : ∀ i, π i * π i = π i
  trace_zero_on_real_span : ∀ i j, i ≠ j → π i * π j = 0
  total : ⨆ i, endoRange (π i) = ⊤
  sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * FiniteRankModel.size2 (endoRange (π i))
namespace IntegerGrading
variable (G : IntegerGrading M)
def upperTail (i : ℤ) : M.Sub Unit := ⨆ l ≥ i, endoRange (G.π l)
def lowerTail (i : ℤ) : M.Sub Unit := ⨆ l < i, endoRange (G.π l)
def boundedStepSet (n : ℕ) : Prop := ∀ i : ℤ, i < -n ∨ n ≤ i → G.π i = 0
theorem proj_mul_proj (i j : ℤ) : G.π i * G.π j = if i = j then G.π i else 0 := by
  split_ifs with h
  · subst h; exact G.idem i
  · exact G.trace_zero_on_real_span i j h
theorem sum_mul_proj_mul_proj (a : ℤ → M.toSubmoduleModel.endomorphismAlgebra) {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) :
    (∑ j ∈ s, a j * G.π j) * G.π i = a i * G.π i := by
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi]
  · rw [mul_assoc, G.idem]
  · intro j _ hj; rw [mul_assoc, G.trace_zero_on_real_span j i hj, mul_zero]
theorem sum_proj_mul_proj {s : Finset ℤ} {i : ℤ} (hi : i ∈ s) : (∑ j ∈ s, G.π j) * G.π i = G.π i := by
  simpa using G.sum_mul_proj_mul_proj (fun _ => 1) hi
theorem sum_proj_mul_sum_of_subset {s t : Finset ℤ} (h : s ⊆ t) : (∑ j ∈ t, G.π j) * ∑ j ∈ s, G.π j = ∑ j ∈ s,
    G.π j := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi => G.sum_proj_mul_proj (h hi)
private theorem growthRate_sum_proj (s : Finset ℤ) :
    FiniteRankModel.growthRate (∑ i ∈ s, G.π i) = ∑ i ∈ s, FiniteRankModel.size2 (endoRange (G.π i)) := by
  induction s using Finset.induction_on with
  | empty => simp [FiniteRankModel.rank_eq_zero_iff2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    refine FiniteRankModel.rank_add_orthogonal_idempotents (G.idem a) (G.sum_proj_mul_sum_of_subset subset_rfl) ?_ ?_
    · rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj => G.trace_zero_on_real_span a j (by rintro rfl; exact ha hj)
    · rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun j hj => G.trace_zero_on_real_span j a (by rintro rfl; exact ha hj)
theorem summable_dim_proj : Summable fun i : ℤ => FiniteRankModel.size2 (endoRange (G.π i)) := by
  refine summable_of_sum_le (c := M.mass2) (fun _ => FiniteRankModel.dim_nonneg _) fun s => ?_; rw [← G.growthRate_sum_proj]
  exact FiniteRankModel.dim_mono le_top
theorem rank_one_sub_sum_proj_tendsto_zero : Tendsto (fun s : Finset ℤ => FiniteRankModel.growthRate (1 - ∑ i ∈ s, G.π i)) atTop (𝓝
    0) := by
  have htop : M.mass2 ≤ ∑' i, FiniteRankModel.size2 (endoRange (G.π i)) := by
    have := CompleteValuedLattice.val_iSup_le_tsum (L := M.Sub Unit) (a := fun i => endoRange (G.π i)) G.summable_dim_proj
    rwa [G.total] at this
  have hle : ∑' i, FiniteRankModel.size2 (endoRange (G.π i)) ≤ M.mass2 :=
    G.summable_dim_proj.tsum_le_of_sum_le fun s => by rw [← G.growthRate_sum_proj]; exact FiniteRankModel.dim_mono le_top
  have key : ∀ s : Finset ℤ,
      FiniteRankModel.growthRate (1 - ∑ i ∈ s, G.π i) = M.mass2 - ∑ i ∈ s, FiniteRankModel.size2 (endoRange (G.π i)) := fun s => by
    have h := FiniteRankModel.dim_add_eq_mass_of_isCompl
      (SubmoduleModel.Sub.isCompl_endoMap_one_sub (ι := Unit) (G.sum_proj_mul_sum_of_subset (subset_refl s)))
    rw [← G.growthRate_sum_proj]; simp only [FiniteRankModel.growthRate]; linarith
  simp_rw [key]
  have := (tendsto_const_nhds (x := M.mass2)).sub G.summable_dim_proj.hasSum
  rwa [le_antisymm hle htop, sub_self] at this
theorem summable_shifted_sq_mul_dim (t : ℝ) : Summable fun i : ℤ => (i + t) ^ 2 * FiniteRankModel.size2 (endoRange (G.π i)) := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (FiniteRankModel.dim_nonneg _))
    (fun i => ?_) ((G.sq.mul_left 2).add (G.summable_dim_proj.mul_left (2 * t ^ 2)))
  have := FiniteRankModel.dim_nonneg (endoRange (G.π i)); nlinarith [sq_nonneg ((i : ℝ) - t)]
theorem endoRange_eq_iSup_mul_proj (f : M.toSubmoduleModel.endomorphismAlgebra) : endoRange f = ⨆ i, endoRange (f * G.π i) := by
  refine le_antisymm ?_ (iSup_le fun i => endoRange_mul_le_left f _)
  refine FiniteRankModel.le_of_eventually_le_sup_dim_tendsto (l := atTop)
    (T := fun s : Finset ℤ => endoRange (f * (1 - ∑ i ∈ s, G.π i))) ?_ (Eventually.of_forall fun s => ?_)
  · exact squeeze_zero (fun _ => FiniteRankModel.dim_nonneg _) (fun s => (FiniteRankModel.rank_mul_le_both _ _).2)
      G.rank_one_sub_sum_proj_tendsto_zero
  · calc endoRange f = endoRange (∑ i ∈ s, f * G.π i + f * (1 - ∑ i ∈ s, G.π i)) := by
          rw [← Finset.mul_sum, ← mul_add, add_sub_cancel, mul_one]
      _ ≤ endoRange (∑ i ∈ s, f * G.π i) ⊔ endoRange (f * (1 - ∑ i ∈ s, G.π i)) := endoRange_add_le_sup _ _
      _ ≤ (⨆ i, endoRange (f * G.π i)) ⊔ endoRange (f * (1 - ∑ i ∈ s, G.π i)) :=
          sup_le_sup_right (SubmoduleModel.Sub.endoMap_sum_le fun i _ => le_iSup (fun i => endoRange (f * G.π i)) i) _
theorem ext_mul_proj {f g : M.toSubmoduleModel.endomorphismAlgebra} (h : ∀ i, f * G.π i = g * G.π i) : f = g := by
  rw [← sub_eq_zero]
  refine eq_zero_of_rank_bound_tendsto_zero G.rank_one_sub_sum_proj_tendsto_zero (Eventually.of_forall fun s => ?_)
  have : f - g = (f - g) * (1 - ∑ i ∈ s, G.π i) := by
    rw [mul_sub, mul_one, Finset.mul_sum, Finset.sum_eq_zero fun i _ => ?_, sub_zero]
    rw [sub_mul, h, sub_self]
  rw [this]; exact (FiniteRankModel.rank_mul_le_both _ _).2
theorem ext_proj_mul {f g : M.toSubmoduleModel.endomorphismAlgebra} (h : ∀ i, G.π i * f = G.π i * g) : f = g := by
  rw [← sub_eq_zero]
  refine eq_zero_of_rank_bound_tendsto_zero G.rank_one_sub_sum_proj_tendsto_zero (Eventually.of_forall fun s => ?_)
  have : f - g = (1 - ∑ i ∈ s, G.π i) * (f - g) := by
    rw [sub_mul, one_mul, Finset.sum_mul, Finset.sum_eq_zero fun i _ => ?_, sub_zero]
    rw [mul_sub, h, sub_self]
  rw [this]; exact (FiniteRankModel.rank_mul_le_both _ _).1
theorem exists_combined (a : ℤ → M.toSubmoduleModel.endomorphismAlgebra) : ∃ u : M.toSubmoduleModel.endomorphismAlgebra, ∀ i, u * G.π i = a i * G.π i := by
  obtain ⟨u, hu⟩ := FiniteRankModel.exists_rank_sum_of_summable (fun i => a i * G.π i)
    (Summable.of_nonneg_of_le (fun _ => FiniteRankModel.growth_rate_nonneg2 _) (fun i => (FiniteRankModel.rank_mul_le_both _ _).2)
        G.summable_dim_proj)
  refine ⟨u, fun i => sub_eq_zero.1 (eq_zero_of_rank_bound_tendsto_zero hu ?_)⟩
  filter_upwards [Filter.eventually_ge_atTop {i}] with s hs
  have : u * G.π i - a i * G.π i = -((∑ j ∈ s, a j * G.π j - u) * G.π i) := by
    rw [sub_mul, G.sum_mul_proj_mul_proj a (hs (Finset.mem_singleton_self i))]; abel
  rw [this, FiniteRankModel.rank_neg]; exact (FiniteRankModel.rank_mul_le_both _ _).1
def subst_computed_inputs (f : ℤ → K) : M.toSubmoduleModel.endomorphismAlgebra := (G.exists_combined fun i => f i • 1).choose
theorem diagonal_mul_proj (f : ℤ → K) (i : ℤ) : G.subst_computed_inputs f * G.π i = f i • G.π i := by
  have := (G.exists_combined fun i => f i • (1 : M.toSubmoduleModel.endomorphismAlgebra)).choose_spec i
  rw [smul_mul_assoc, one_mul] at this; exact this
theorem proj_mul_diagonal (f : ℤ → K) (i : ℤ) : G.π i * G.subst_computed_inputs f = f i • G.π i := by
  refine G.ext_mul_proj fun j => ?_
  rw [mul_assoc, G.diagonal_mul_proj, mul_smul_comm, smul_mul_assoc, G.proj_mul_proj]; split_ifs with h
  · rw [h]
  · simp
theorem diagonal_mul2 (f g : ℤ → K) : G.subst_computed_inputs (f * g) = G.subst_computed_inputs f * G.subst_computed_inputs g := by
  refine G.ext_mul_proj fun i => ?_
  rw [G.diagonal_mul_proj, mul_assoc, G.diagonal_mul_proj, mul_smul_comm, G.diagonal_mul_proj, smul_smul, Pi.mul_apply,
      mul_comm]
theorem diagonal_add2 (f g : ℤ → K) : G.subst_computed_inputs (f + g) = G.subst_computed_inputs f + G.subst_computed_inputs g := by
  refine G.ext_mul_proj fun i => ?_
  rw [G.diagonal_mul_proj, add_mul, G.diagonal_mul_proj, G.diagonal_mul_proj, Pi.add_apply, add_smul]
theorem diagonal_smul2 (c : K) (f : ℤ → K) : G.subst_computed_inputs (c • f) = c • G.subst_computed_inputs f := by
  refine G.ext_mul_proj fun i => ?_
  rw [G.diagonal_mul_proj, smul_mul_assoc, G.diagonal_mul_proj, smul_smul, Pi.smul_apply, smul_eq_mul]
theorem diagonal_one2 : G.subst_computed_inputs 1 = 1 := by
  refine G.ext_mul_proj fun i => ?_; rw [G.diagonal_mul_proj, one_mul, Pi.one_apply, one_smul]
theorem stab_of_stab_blocks {f : M.toSubmoduleModel.endomorphismAlgebra} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j)
    S) :
    Stab f S := by
  refine FiniteRankModel.le_of_eventually_le_sup_dim_tendsto (l := atTop)
    (T := fun s : Finset ℤ => endoRange (f - (∑ i ∈ s, G.π i) * f * ∑ i ∈ s, G.π i)) ?_
    (Eventually.of_forall fun s => ?_)
  · refine squeeze_zero (fun _ => FiniteRankModel.dim_nonneg _) (fun s => ?_)
      (by simpa using G.rank_one_sub_sum_proj_tendsto_zero.const_mul 2)
    set e := ∑ i ∈ s, G.π i; have : f - e * f * e = (1 - e) * f + e * f * (1 - e) := by noncomm_ring
    change FiniteRankModel.growthRate _ ≤ _; rw [this]
    linarith [FiniteRankModel.rank_add_le ((1 - e) * f) (e * f * (1 - e)), (FiniteRankModel.rank_mul_le_both (1 - e) f).1,
      (FiniteRankModel.rank_mul_le_both (e * f) (1 - e)).2]
  · set e := ∑ i ∈ s, G.π i
    have hS : Stab (e * f * e) S := by
      simp only [e, Finset.sum_mul, Finset.mul_sum]
      exact Stab.sum2 fun i _ => Stab.sum2 fun j _ => h _ _
    calc S.mapEnd f = S.mapEnd (e * f * e + (f - e * f * e)) := by rw [add_sub_cancel]
      _ ≤ S.mapEnd (e * f * e) ⊔ S.mapEnd (f - e * f * e) := SubmoduleModel.Sub.mapEnd_add_le _ _ _
      _ ≤ S ⊔ endoRange (f - e * f * e) := sup_le_sup hS (endoMap_le_endoRange _ _)
theorem stab_of_stab_blocks_and_proj {f : M.toSubmoduleModel.endomorphismAlgebra} {S : M.Sub Unit} (h : ∀ i j, Stab (G.π i * f * G.π j) S)
    (hStabAll : ∀ i, Stab (G.π i) S) : Stab f S := G.stab_of_stab_blocks h
theorem stab_diagonal {S : M.Sub Unit} (hS : ∀ i, Stab (G.π i) S) (f : ℤ → K) : Stab (G.subst_computed_inputs f) S := by
  refine G.stab_of_stab_blocks fun i j => ?_; rw [G.proj_mul_diagonal, smul_mul_assoc]
  exact ((hS i).mul (hS j)).smul _
def prob (s : Set ℤ) : M.toSubmoduleModel.endomorphismAlgebra := G.subst_computed_inputs (s.indicator 1)
open Classical in
theorem setProj_mul_proj (s : Set ℤ) (i : ℤ) : G.prob s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [prob, G.diagonal_mul_proj]; by_cases h : i ∈ s <;> simp [h]
theorem setProj_mul_setProj (s t : Set ℤ) : G.prob s * G.prob t = G.prob (s ∩ t) := by
  rw [prob, prob, prob, ← G.diagonal_mul2, Set.inter_indicator_one]
theorem setProj_idempotent (s : Set ℤ) : G.prob s * G.prob s = G.prob s := by rw [setProj_mul_setProj, Set.inter_self]
theorem one_sub_setProj (s : Set ℤ) : 1 -                  G.prob s = G.prob sᶜ := by
  refine G.ext_mul_proj fun i => ?_; rw [sub_mul, one_mul, G.setProj_mul_proj,             G.setProj_mul_proj]
  by_cases h : i ∈ s <;> simp [h]
theorem setProj_singleton (i : ℤ) : G.prob {i} =                G.π i := by
  refine G.ext_mul_proj fun j => ?_; rw [G.setProj_mul_proj, G.proj_mul_proj];                   by_cases h : j = i
  · subst h; simp
  · simp [h, Ne.symm h]
theorem setProj_Ici_sub_succ (i : ℤ) : G.prob (Set.Ici i) - G.prob (Set.Ici (i + 1)) = G.π i := by
  refine G.ext_mul_proj fun j => ?_; rw [sub_mul, G.setProj_mul_proj, G.setProj_mul_proj, G.proj_mul_proj]
  simp only [Set.mem_Ici]; by_cases h1 : i = j
  · subst h1; simp
  · by_cases h2 : i + 1 ≤ j
    · simp [h1, h2, show i ≤ j by omega]
    · simp [h1, h2, show ¬i ≤ j by omega]
theorem endoMap_range_setProj (f : M.toSubmoduleModel.endomorphismAlgebra) (s : Set ℤ) : (endoRange (G.prob s)).mapEnd f = ⨆ l ∈ s, endoRange (f *
    G.π l) := by
  rw [← endoRange_mul, G.endoRange_eq_iSup_mul_proj]; refine iSup_congr fun l => ?_; rw [mul_assoc, G.setProj_mul_proj]
  by_cases h : l ∈ s
  · rw [iSup_pos h]; simp only [h, ↓reduceIte]
  · rw [iSup_neg h]; simp only [h, ↓reduceIte, mul_zero]; exact endoRange_eq_bot_iff.2 rfl
theorem endoRange_setProj (s : Set ℤ) : endoRange (G.prob s) = ⨆ l ∈ s, endoRange (G.π l) := by
  simpa [SubmoduleModel.Sub.mapEnd_one] using G.endoMap_range_setProj 1 s
theorem upperTail_eq_range_setProj (i : ℤ) : G.upperTail i = endoRange (G.prob (Set.Ici i)) := (G.endoRange_setProj _).symm
theorem lowerTail_eq_range_setProj (i : ℤ) : G.lowerTail i = endoRange (G.prob (Set.Iio i)) := (G.endoRange_setProj _).symm
theorem upperTail_antitone : Antitone G.upperTail := fun i j h => iSup₂_mono' fun l hl => ⟨l, h.trans hl, le_rfl⟩
theorem lowerTail_monotone : Monotone G.lowerTail :=
  fun i j h => iSup₂_mono' fun l hl => ⟨l, lt_of_lt_of_le hl h, le_rfl⟩
theorem range_proj_le_upperTail {i l : ℤ} (h : i ≤ l) : endoRange (G.π l) ≤ G.upperTail i := le_iSup₂_of_le l h le_rfl
theorem range_proj_le_lowerTail {i l : ℤ} (h : l < i) : endoRange (G.π l) ≤ G.lowerTail i := le_iSup₂_of_le l h le_rfl
theorem isCompl_step_of_no_atom (i : ℤ) : IsCompl (G.upperTail i) (G.lowerTail i) := by
  rw [G.upperTail_eq_range_setProj, G.lowerTail_eq_range_setProj, ← Set.compl_Ici, ← G.one_sub_setProj]; exact SubmoduleModel.Sub.isCompl_endoMap_one_sub (G.setProj_idempotent _)
theorem endoMap_upperTail (f : M.toSubmoduleModel.endomorphismAlgebra) (i : ℤ) : (G.upperTail i).mapEnd f = ⨆ l ≥ i, endoRange (f * G.π l) := by
  rw [G.upperTail_eq_range_setProj]; exact G.endoMap_range_setProj f _
theorem endoMap_lowerTail (f : M.toSubmoduleModel.endomorphismAlgebra) (i : ℤ) : (G.lowerTail i).mapEnd f = ⨆ l < i, endoRange (f * G.π l) := by
  rw [G.lowerTail_eq_range_setProj]; exact G.endoMap_range_setProj f _
theorem stab_proj_iff_split_tails (S : M.Sub Unit) : (∀ i, Stab (G.π i) S) ↔ ∀ i, S = S ⊓ G.upperTail i ⊔ S ⊓ G.lowerTail i
    := by
  have key : ∀ i, Stab (G.prob (Set.Ici i)) S ↔ S = S ⊓ G.upperTail i ⊔ S ⊓ G.lowerTail i := fun i => by
    rw [G.upperTail_eq_range_setProj, G.lowerTail_eq_range_setProj, ← Set.compl_Ici, ← G.one_sub_setProj]; exact SubmoduleModel.mapEnd_le_iff_split (G.setProj_idempotent _) S
  simp only [← key]
  exact ⟨fun h i => G.stab_diagonal h _, fun h i => G.setProj_Ici_sub_succ i ▸ (h i).sub2 (h (i + 1))⟩
def reverseShift : IntegerGrading M where
  π i := G.π (-i - 1)
  idem _ := G.idem _
  trace_zero_on_real_span i j h := G.trace_zero_on_real_span _ _ (by omega)
  total := top_le_iff.1 (G.total.ge.trans (iSup_le fun i => le_iSup_of_le (-i - 1) (by simp)))
  sq := by
    have inj : Function.Injective fun i : ℤ => -i - 1 := fun i j (h : -i - 1 = -j - 1) => by omega
    simpa [Function.comp_def] using (G.summable_shifted_sq_mul_dim 1).comp_injective inj
theorem reverse_upperTail (i : ℤ) : G.reverseShift.upperTail i = G.lowerTail (-i) := by
  refine le_antisymm (iSup₂_le fun l hl => G.range_proj_le_lowerTail (by omega)) (iSup₂_le fun l hl => ?_)
  refine le_iSup₂_of_le (-l - 1) (by omega) ?_
  show endoRange (G.π l) ≤ endoRange (G.π (-(-l - 1) - 1)); rw [show -(-l - 1) - 1 = l by omega]
theorem dim_range_setProj_le_tsum (s : Set ℤ) : FiniteRankModel.size2 (endoRange (G.prob s)) ≤ ∑' l, s.indicator (fun l => FiniteRankModel.size2 (endoRange
    (G.π l))) l := by
  have ha : ∀ l, FiniteRankModel.size2 (⨆ (_ : l ∈ s), endoRange (G.π l)) = s.indicator (fun l => FiniteRankModel.size2 (endoRange (G.π l)))
      l := by
    intro l; by_cases h : l ∈ s
    · rw [iSup_pos h, Set.indicator_of_mem h]
    · rw [iSup_neg h, FiniteRankModel.dim_bot]; exact (Set.indicator_apply_eq_zero.2 fun h' => absurd h' h).symm
  have hs : Summable fun l => FiniteRankModel.size2 (⨆ (_ : l ∈ s), endoRange (G.π l)) :=
    (G.summable_dim_proj.indicator s).congr fun l => (ha l).symm
  rw [G.endoRange_setProj, ← tsum_congr ha]
  exact CompleteValuedLattice.val_iSup_le_tsum (L := M.Sub Unit) (a := fun l => ⨆ (_ : l ∈ s), endoRange (G.π l)) hs
theorem mul_dim_upperTail_tendsto_zero : Tendsto (fun n : ℕ => (n : ℝ) * FiniteRankModel.size2 (G.upperTail n)) atTop (𝓝 0) := by
  set c := fun l : ℤ => (l : ℝ) ^ 2 * FiniteRankModel.size2 (endoRange (G.π l))
  have c0 : ∀ l, 0 ≤ c l := fun l => mul_nonneg (sq_nonneg _) (FiniteRankModel.dim_nonneg _)
  have tail : Tendsto (fun n : ℕ => ∑' l, (Set.Ici (n : ℤ)).indicator c l) atTop (𝓝 0) := by
    have := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun (n : ℕ) l => (Set.Ici (n : ℤ)).indicator c l) (g := fun _ => (0 : ℝ)) (bound := c)
          G.sq
      (fun l => tendsto_const_nhds.congr' ?_) (Eventually.of_forall fun n l => ?_)
    · simpa using this
    · filter_upwards [eventually_gt_atTop l.toNat] with n hn
      exact (Set.indicator_apply_eq_zero.2 fun h => absurd (Set.mem_Ici.1 h) (by omega)).symm
    · rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun l _ => c0 l) l)]
      exact Set.indicator_le_self' (fun l _ => c0 l) l
  refine squeeze_zero (fun n => mul_nonneg n.cast_nonneg (FiniteRankModel.dim_nonneg _)) (fun n => ?_) tail
  rw [G.upperTail_eq_range_setProj]; refine (mul_le_mul_of_nonneg_left (G.dim_range_setProj_le_tsum _) n.cast_nonneg).trans ?_
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun l => ?_) ((G.summable_dim_proj.indicator _).mul_left _)
      (G.sq.indicator _)
  by_cases h : l ∈ Set.Ici (n : ℤ)
  · have hn : (n : ℤ) ≤ l ^ 2 := by
      rcases (show l = 0 ∨ 1 ≤ l by have := Set.mem_Ici.1 h; omega) with rfl | hl
      · have := Set.mem_Ici.1 h; simp; omega
      · nlinarith [Set.mem_Ici.1 h]
    simp only [Set.indicator_of_mem h, c]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (FiniteRankModel.dim_nonneg _)
  · simp [h]
theorem iSup_upperTail_eq_top : ⨆ i, G.upperTail i = ⊤ :=
  top_le_iff.1 (G.total.ge.trans (iSup_le fun i => (G.range_proj_le_upperTail le_rfl).trans (le_iSup G.upperTail i)))
theorem iInf_upperTail_eq_bot : ⨅ i, G.upperTail i = ⊥ := by
  have hl : Tendsto (fun n : ℕ => FiniteRankModel.size2 (G.upperTail n)) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => FiniteRankModel.dim_nonneg _)
      ((eventually_ge_atTop 1).mono fun n hn =>
        le_mul_of_one_le_left (FiniteRankModel.dim_nonneg _) (by exact_mod_cast hn)) G.mul_dim_upperTail_tendsto_zero
  have h0 : FiniteRankModel.size2 (⨅ i, G.upperTail i) ≤ 0 :=
    ge_of_tendsto hl (Eventually.of_forall fun n => FiniteRankModel.dim_mono (iInf_le _ _))
  exact (FiniteRankModel.eq_of_le_of_dim_le bot_le (h0.trans FiniteRankModel.dim_bot.ge)).symm
private theorem integrableOn_mul_dim_upperTail : IntegrableOn (fun a : ℝ => a * FiniteRankModel.size2 (G.upperTail ⌈a - 1 / 2⌉))
    (Set.Ioi 0) := by
  have anti : Antitone fun a : ℝ => FiniteRankModel.size2 (G.upperTail ⌈a - 1 / 2⌉) := fun a b h =>
    FiniteRankModel.dim_mono (G.upperTail_antitone (Int.ceil_mono (by linarith)))
  refine integrableOn_mul_of_tail_bound (r := fun l : ℤ => (l : ℝ) + 1 / 2) (fun l => FiniteRankModel.dim_nonneg (endoRange
      (G.π l)))
    (G.summable_shifted_sq_mul_dim (1 / 2)) anti (fun _ => FiniteRankModel.dim_nonneg _) fun a _ => ?_
  rw [G.upperTail_eq_range_setProj]; refine (ENNReal.ofReal_le_ofReal (G.dim_range_setProj_le_tsum _)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => Set.indicator_nonneg (fun _ _ => FiniteRankModel.dim_nonneg _) _)
    (G.summable_dim_proj.indicator _)]
  refine tsum_congr fun l => ?_; by_cases h : a ≤ (l : ℝ) + 1 / 2
  · have hl : l ∈ Set.Ici ⌈a - 1 / 2⌉ := Set.mem_Ici.2 (Int.ceil_le.2 (by linarith))
    rw [Set.indicator_of_mem hl, Set.indicator_of_mem (Set.mem_Iic.2 h)]
  · have hl : l ∉ Set.Ici ⌈a - 1 / 2⌉ := fun hl => h (by linarith [Int.ceil_le.1 (Set.mem_Ici.1
      hl)])
    rw [Set.indicator_apply_eq_zero.2 fun h' => absurd h' hl, ENNReal.ofReal_zero,
      Set.indicator_apply_eq_zero.2 fun h' => absurd (Set.mem_Iic.1 h') h]
theorem upper_tail_ceil_sub_half : IsFiltration fun a : ℝ => G.upperTail ⌈a - 1 / 2⌉ := by
  have anti : Antitone fun a : ℝ => G.upperTail ⌈a - 1 / 2⌉ := fun a b h =>
    G.upperTail_antitone (Int.ceil_mono (by linarith))
  refine ⟨anti, fun a => ?_, ?_, ?_, G.integrableOn_mul_dim_upperTail, ?_⟩
  · refine le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_
    have hc : (⌈a - 1 / 2⌉ : ℝ) - 1 / 2 < a := by linarith [Int.ceil_lt_add_one (a - 1 / 2)]
    obtain ⟨b, hb1, hb2⟩ := exists_between hc
    exact iInf₂_le_of_le b hb2 (G.upperTail_antitone (Int.le_ceil_iff.2 (by linarith)))
  · refine top_le_iff.1 (G.iSup_upperTail_eq_top.ge.trans (iSup_le fun i : ℤ => ?_))
    refine le_iSup_of_le ((i : ℝ) + 1 / 2) ?_
    simp only [add_sub_cancel_right, Int.ceil_intCast, le_refl]
  · refine le_bot_iff.1 ((le_iInf fun i : ℤ => ?_).trans G.iInf_upperTail_eq_bot.le)
    refine iInf_le_of_le ((i : ℝ) + 1 / 2) ?_
    simp only [add_sub_cancel_right, Int.ceil_intCast, le_refl]
  ·
    have hr : IntegrableOn (fun a : ℝ => -a * FiniteRankModel.size2 (G.reverseShift.upperTail ⌈-a - 1 / 2⌉)) (Set.Iio 0) :=
      IntegrableOn.comp_neg_Iio (f := fun a : ℝ => a * FiniteRankModel.size2 (G.reverseShift.upperTail ⌈a - 1 / 2⌉))
        (by rw [neg_zero]; exact G.reverseShift.integrableOn_mul_dim_upperTail)
    have hValAntitone : Antitone fun a : ℝ => val (G.upperTail ⌈a - 1 / 2⌉) := fun a b h => FiniteRankModel.dim_mono (anti h)
    refine hr.mono' (measurable_id.mul (measurable_const.sub hValAntitone.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    have hc := FiniteRankModel.dim_add_eq_mass_of_isCompl (G.isCompl_step_of_no_atom ⌈a - 1 / 2⌉)
    have hle : FiniteRankModel.size2 (G.lowerTail ⌈a - 1 / 2⌉) ≤ FiniteRankModel.size2 (G.reverseShift.upperTail ⌈-a - 1 / 2⌉) := by
      rw [reverse_upperTail]; refine FiniteRankModel.dim_mono (G.lowerTail_monotone ?_); rw [le_neg, Int.ceil_le]; push_cast
      linarith [Int.ceil_lt_add_one (a - 1 / 2)]
    rw [FiniteRankModel.lattice_unitDim_eq, FiniteRankModel.val_eq_dim, norm_mul, Real.norm_of_nonpos ha.le,
      Real.norm_of_nonneg (sub_nonneg.2 (show FiniteRankModel.size2 _ ≤ M.mass2 from FiniteRankModel.dim_mono le_top))]
    exact mul_le_mul_of_nonneg_left (by linarith) (neg_nonneg.2 ha.le)
theorem isFiltration_lowerTail : IsFiltration fun a : ℝ => G.lowerTail (-⌈a - 1 / 2⌉) := by
  simpa only [reverse_upperTail] using G.reverseShift.upper_tail_ceil_sub_half
def filtration : M.F := G.upper_tail_ceil_sub_half.toFiltration3
def w' : M.F := G.isFiltration_lowerTail.toFiltration3
theorem filtration_step2 (a : ℝ) : G.filtration.step a = G.upperTail ⌈a - 1 / 2⌉ := rfl
theorem oppositeFiltration_step (a : ℝ) : G.w'.step a = G.lowerTail (-⌈a - 1 / 2⌉) := rfl
theorem isOpposite_filtrations : Filtration2.IsOpposite G.filtration G.w' := by
  have dense : Dense (Set.range fun i : ℤ => (i : ℝ) + 1 / 2)ᶜ := (Set.countable_range
      _).dense_compl ℝ
  refine Filtration2.opposite_of_dense_isCompl dense fun a ha => ?_
  have hNotHalfInteger : ∀ i : ℤ, a ≠ i + 1 / 2 := fun i h => ha ⟨i, h.symm⟩
  have key : ⌈-a - 1 / 2⌉ = -⌈a - 1 / 2⌉ := by
    have h1 := Int.ceil_lt_add_one (a - 1 / 2)
    have h2 : a - 1 / 2 < ⌈a - 1 / 2⌉ :=
      lt_of_le_of_ne (Int.le_ceil _) fun h => hNotHalfInteger ⌈a - 1 / 2⌉ (by linarith)
    rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
  rw [filtration_step2, oppositeFiltration_step, key, neg_neg]; exact G.isCompl_step_of_no_atom _
theorem isCellSplit_iff (S : M.Sub Unit) : Filtration2.IsCellSplit G.filtration G.w' S ↔ ∀ i, Stab (G.π i) S := by
  rw [stab_proj_iff_split_tails]; constructor
  · intro h i; have hs := G.isOpposite_filtrations.cellSplit_decomp h ((i : ℝ) + 1 / 2)
    rw [filtration_step2, add_sub_cancel_right, Int.ceil_intCast] at hs
    refine le_antisymm (hs.le.trans (sup_le_sup_left (inf_le_inf_left S (iSup₂_le fun b hb => ?_))
        _))
      (sup_le inf_le_left inf_le_left)
    rw [oppositeFiltration_step]; refine G.lowerTail_monotone ?_; rw [neg_le, Int.le_ceil_iff]; push_cast
    linarith [Set.mem_Ioi.1 hb]
  · intro h
    refine (G.isOpposite_filtrations.isCellSplit_iff S).2 fun a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    rw [filtration_step2, oppositeFiltration_step]
    refine (h ⌈a - 1 / 2⌉).le.trans (sup_le_sup_left (inf_le_inf_left S (G.lowerTail_monotone ?_)) _)
    rw [le_neg, Int.ceil_le]; push_cast; linarith [Int.ceil_lt_add_one (a - 1 / 2)]
theorem boundedStepSet.upperTail_eq_bot_of_ge {G : IntegerGrading M} {n : ℕ} (h : G.boundedStepSet n) {i : ℤ} (hi : n ≤ i) : G.upperTail i = ⊥ :=
  iSup₂_eq_bot.2 fun l hl => by rw [h l (Or.inr (by omega)), endoRange_eq_bot_iff.2 rfl]
theorem boundedStepSet.lowerTail_eq_bot_of_le_neg {G : IntegerGrading M} {n : ℕ} (h : G.boundedStepSet n) {i : ℤ} (hi : i ≤ -n) : G.lowerTail i = ⊥ :=
  iSup₂_eq_bot.2 fun l hl => by rw [h l (Or.inl (by omega)), endoRange_eq_bot_iff.2 rfl]
theorem boundedStepSet.upperTail_eq_top_of_le_neg {G : IntegerGrading M} {n : ℕ} (h : G.boundedStepSet n) {i : ℤ} (hi : i ≤ -n) : G.upperTail i = ⊤ := by
  simpa [h.lowerTail_eq_bot_of_le_neg hi] using (G.isCompl_step_of_no_atom i).sup_eq_top
theorem boundedStepSet.isIntegerStep_even_smul {G : IntegerGrading M} {n : ℕ} (h : G.boundedStepSet n) (m : ℕ) : IsIntegerStep (((2 * m : ℕ) : ℝ≥0) • G.filtration)
    (2 * m * n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using IsIntegerStep.topPath
  have pos : (0 : ℝ) < 2 * m := by positivity
  have step : ∀ a, (((2 * m : ℕ) : ℝ≥0) • G.filtration).step a = G.upperTail ⌈a / (2 * m) - 1 / 2⌉ := fun a => by
    rw [Filtration2.smul_step_of_ne_zero (by positivity), filtration_step2]
    simp
  have ceil : ∀ (a : ℝ) (k : ℤ), ⌈a / (2 * m) - 1 / 2⌉ ≤ k ↔ a ≤ (2 * m * k + m : ℤ) := fun a k =>
      by
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ pos]; push_cast
    constructor <;> intro h <;> linarith
  simp only [IsIntegerStep, step]
  refine ⟨fun a => congrArg G.upperTail (eq_of_forall_ge_iff fun k => ?_), h.upperTail_eq_top_of_le_neg ?_, h.upperTail_eq_bot_of_ge ?_⟩
  · rw [ceil, ceil, ← Int.ceil_le, Int.cast_le]
  · rw [ceil]; push_cast; linarith
  · rw [← Int.sub_one_lt_iff, ← not_le, ceil, not_le]; push_cast; linarith
section Chain
variable {A : Type*} [Ring A] {e : ℤ → A} (mul : ∀ i j, e i * e j = e (max i j))
include mul
private theorem proj_mul_successive_diff (i l : ℤ) : e i * (e l - e (l + 1)) = if i ≤ l then e l - e (l + 1)
    else 0 := by
  rw [mul_sub, mul, mul]; split_ifs with h
  · rw [max_eq_right h, max_eq_right (by omega)]
  · rw [max_eq_left (by omega), max_eq_left (by omega), sub_self]
private theorem successive_diff_mul_diff (i j : ℤ) :
    (e i - e (i + 1)) * (e j - e (j + 1)) = if i = j then e j - e (j + 1) else 0 := by
  rw [sub_mul, proj_mul_successive_diff mul, proj_mul_successive_diff mul]; by_cases h : i = j
  · subst h; simp
  · by_cases h' : i ≤ j
    · simp [h, h', show i + 1 ≤ j by omega]
    · simp [h, h', show ¬i + 1 ≤ j by omega]
private theorem successive_diff_mul_succ (i : ℤ) : (e i - e (i + 1)) * e (i + 1) = 0 := by
  rw [sub_mul, mul, mul, max_eq_right (by omega), max_self, sub_self]
end Chain
private theorem exists_projections_of_compl {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C)
    (h : ∀ i, IsCompl (A i) (C i)) : ∃ e : ℤ → M.toSubmoduleModel.endomorphismAlgebra, (∀ i j, e i * e j = e (max i j)) ∧
      (∀ i, endoRange (e i) = A i) ∧ ∀ i, endoRange (1 - e i) = C i := by
  choose e idem hIdempotent2 imC using fun i => SubmoduleModel.exists_projector_of_isCompl (h i)
  refine ⟨e, fun i j => ?_, hIdempotent2, imC⟩; rcases le_total i j with hij | hij
  · rw [max_eq_right hij]
    exact (endoRange_le_iff_mul_eq (idem i)).1 ((hIdempotent2 j).trans_le ((hA hij).trans (hIdempotent2 i).ge))
  · rw [max_eq_left hij]
    have h1 := (endoRange_le_iff_mul_eq (f := 1 - e j) (IsIdempotentElem.one_sub (idem i))).1
      ((imC j).trans_le ((hC hij).trans (imC i).ge))
    have h2 : (1 - e i) * (1 - e j) = 1 - e j - e i + e i * e j := by noncomm_ring
    rw [h2] at h1
    calc e i * e j = (1 - e j - e i + e i * e j) - (1 - e j) + e i := by abel
      _ = e i := by rw [h1]; abel
private theorem range_le_iSup_successive_diff {e : ℤ → M.toSubmoduleModel.endomorphismAlgebra} (small : Tendsto (fun k => FiniteRankModel.size2 (endoRange (e
    k))) atTop (𝓝 0))
    (i : ℤ) : endoRange (e i) ≤ ⨆ l ≥ i, endoRange (e l - e (l + 1)) := by
  refine FiniteRankModel.le_of_eventually_le_sup_dim_tendsto small ((eventually_ge_atTop i).mono fun k hk => ?_)
  induction k, hk using Int.leInduction with
  | base => exact le_sup_right
  | succ k hik ih =>
    have hk : endoRange (e k) ≤ endoRange (e k - e (k + 1)) ⊔ endoRange (e (k + 1)) := by
      simpa using endoRange_add_le_sup (e k - e (k + 1)) (e (k + 1))
    exact ih.trans (sup_le le_sup_left (hk.trans (sup_le_sup_right (le_iSup₂ (f := fun l (_ : l ≥
        i) => endoRange (e l - e (l + 1))) k hik) _)))
theorem exists_grading_of_compl_tails {A C : ℤ → M.Sub Unit} (hA : Antitone A) (hC : Monotone C) (h : ∀ i,
    IsCompl (A i) (C i))
    (top : ⨆ i, A i = ⊤) (bot : ⨅ i, A i = ⊥)
    (sq : Summable fun i : ℤ => (i : ℝ) ^ 2 * (FiniteRankModel.size2 (A i) - FiniteRankModel.size2 (A (i + 1)))) :
    ∃ G : IntegerGrading M, (∀ i, G.upperTail i = A i) ∧ ∀ i, G.lowerTail i = C i := by
  obtain ⟨e, mul, hIdempotent2, imC⟩ := exists_projections_of_compl hA hC h
  have idem : ∀ i, e i * e i = e i := fun i => by rw [mul, max_self]
  have hIdem5 : ∀ i, (e i - e (i + 1)) * (e i - e (i + 1)) = e i - e (i + 1) := fun i =>
    (successive_diff_mul_diff mul i i).trans (ite_eq_left rfl)
  have hOrth5 : ∀ i j, i ≠ j → (e i - e (i + 1)) * (e j - e (j + 1)) = 0 := fun i j hij =>
    (successive_diff_mul_diff mul i j).trans (ite_eq_right hij)
  have derivation_div_powers : ∀ i, FiniteRankModel.size2 (endoRange (e i - e (i + 1))) = FiniteRankModel.size2 (A i) - FiniteRankModel.size2 (A (i + 1)) := fun i =>
      by
    have := FiniteRankModel.rank_add_orthogonal_idempotents (hIdem5 i) (idem (i + 1)) (successive_diff_mul_succ mul i)
      ((proj_mul_successive_diff mul _ _).trans (ite_eq_right (by omega)))
    rw [sub_add_cancel] at this; rw [← hIdempotent2 i, ← hIdempotent2 (i + 1)]; simp only [FiniteRankModel.growthRate] at this; unfold endoRange
    linarith
  have small : Tendsto (fun k => FiniteRankModel.size2 (endoRange (e k))) atTop (𝓝 0) := by
    simpa only [bot, FiniteRankModel.val_eq_dim, FiniteRankModel.dim_bot, hIdempotent2] using CompleteValuedLattice.tendsto_val_iInf hA
  have le : ∀ i, A i ≤ ⨆ l ≥ i, endoRange (e l - e (l + 1)) := fun i =>
    (hIdempotent2 i).ge.trans (range_le_iSup_successive_diff small i)
  let G : IntegerGrading M := ⟨fun i => e i - e (i + 1), hIdem5, hOrth5,
    top_le_iff.1 (top.ge.trans (iSup_le fun i => (le i).trans (iSup₂_le fun l _ => le_iSup_of_le l
        le_rfl))),
    by simpa only [derivation_div_powers] using sq⟩
  have ge : ∀ i, G.upperTail i = A i := fun i => by
    refine le_antisymm (iSup₂_le fun l hl => ?_) (le i); rw [← hIdempotent2 i]
    exact (endoRange_le_iff_mul_eq (idem i)).2 ((proj_mul_successive_diff mul i l).trans (ite_eq_left hl))
  refine ⟨G, ge, fun i => FiniteRankModel.eq_of_le_of_dim_le (iSup₂_le fun l hl => ?_) ?_⟩
  · rw [← imC i]; refine (endoRange_le_iff_mul_eq (IsIdempotentElem.one_sub (idem i))).2 ?_
    rw [sub_mul, one_mul, sub_eq_self]
    exact (proj_mul_successive_diff mul i l).trans (ite_eq_right (by omega))
  · have h1 := FiniteRankModel.dim_add_eq_mass_of_isCompl (h i); have h2 := FiniteRankModel.dim_add_eq_mass_of_isCompl (G.isCompl_step_of_no_atom i)
    rw [ge] at h2; linarith
end IntegerGrading
theorem exists_grading_of_opposite {n n' : M.F} (h : Filtration2.IsOpposite n n') {δ : ℝ} (hδ : 0 < δ) : ∃ G : IntegerGrading M,
    (∀ i : ℤ, G.upperTail i = n.step (i * δ)) ∧ (∀ i : ℤ, n.extendedGroupLaw {i * δ} = 0 → G.lowerTail i = n'.step (-(i * δ)))
        ∧
      ∀ S, Filtration2.IsCellSplit n n' S → ∀ i, Stab (G.π i) S := by
  have mono : Monotone fun i : ℤ => (i : ℝ) * δ := fun i j hij =>
    mul_le_mul_of_nonneg_right (Int.cast_le.2 hij) hδ.le
  have top : ⨆ i : ℤ, n.step (i * δ) = ⊤ := by
    refine top_le_iff.1 (n.top.ge.trans (iSup_le fun a => le_iSup_of_le ⌊a / δ⌋ (n.anti ?_)))
    exact (le_div_iff₀ hδ).1 (Int.floor_le _)
  have bot : ⨅ i : ℤ, n.step (i * δ) = ⊥ := by
    refine le_bot_iff.1 ((le_iInf fun a => iInf_le_of_le ⌈a / δ⌉ (n.anti ?_)).trans n.bot.le)
    exact (div_le_iff₀ hδ).1 (Int.le_ceil _)
  obtain ⟨G, ge, lt⟩ := IntegerGrading.exists_grading_of_compl_tails (A := fun i => n.step (i * δ))
    (C := fun i => ⨆ b ∈ Set.Ioi (-(i * δ)), n'.step b) (n.anti.comp_monotone mono)
    (fun i j hij => biSup_mono fun b hb => (neg_le_neg (mono hij)).trans_lt hb) (fun i =>
        h.isCompl_step_iSup_gt _)
    top bot (n.summable_sq_val_diff hδ)
  refine ⟨G, ge, fun i hi => FiniteRankModel.eq_of_le_of_dim_le ?_ ?_, fun S hS => (G.stab_proj_iff_split_tails S).2 fun i
      => ?_⟩
  · exact (lt i).trans_le (iSup₂_le fun b hb => n'.anti (le_of_lt hb))
  · have h1 := FiniteRankModel.dim_add_eq_mass_of_isCompl (h.isCompl_step_of_no_atom hi)
    have h2 := FiniteRankModel.dim_add_eq_mass_of_isCompl (G.isCompl_step_of_no_atom i); rw [ge] at h2; linarith
  · rw [ge, lt]; exact h.cellSplit_decomp hS _
end AuxiliaryTheory.PrimeCoordinates
