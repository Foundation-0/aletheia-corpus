/- Reading edition
Defines subexponentially bounded matrix families along an ultrafilter and the induced
preorder on stage representatives, proving reindexing invariance and limits of normalized
rational volumes for direct sums with shifts.
-/

module

public import P.Auxiliary.S.StageRepresentativeRankCalculus
public import P.Analytic.P.PairedImportBundleE

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace StageRepresentative
open ArithmeticModel
variable {A : ArithmeticModel} {σ : UltrafilterScale}

section Perm
variable {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

theorem mem_reindex {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (perm_matrix e S).1 ↔ x ∘ e ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, AuxiliaryTheory.act2 A.M.W (equivMatrix ℚ e) z = fun k => z (e.symm k) :=
    arithmeticAction_of_selection_entries e.symm _ (fun k => by simp [equivMatrix]) fun k i h => by
      simp [equivMatrix, ← Equiv.eq_symm_apply, h]
  refine SubmoduleModel.Sub.mem_map2.trans ⟨?_, fun h => ⟨_, h, ?_⟩⟩
  · rintro ⟨z, hz, rfl⟩
    simpa [key, Function.comp_def] using hz
  · simp [key, Function.comp_def]
theorem height_reindex_eq (d : DegreeTheory A) (e : ι ≃ ι') {S : A.M.Sub ι} {S' : A.M.Sub ι'} (hS : A.Generated S)
    {t : Matrix κ ι ℚ} {t' : Matrix κ ι' ℚ} (hm : ∀ x, x ∈ S'.1 ↔ x ∘ e ∈ S.1)
    (ht : ∀ k i, t' k (e i) = t k i) :
    d.rationalVolume S' t' = d.rationalVolume S t := by
  have h₁ : S' = perm_matrix e S := SubmoduleModel.Sub.ext2 fun x => (hm x).trans mem_reindex.symm
  have h₂ : t' = t.submatrix (Equiv.refl κ).symm e.symm := by
    ext k i
    simp [← ht]
  rw [h₁, h₂, d.rationalVolume_reindex e (Equiv.refl κ) hS]
def AffineCompatible (g : Matrix ι ι' ℚ) (S' : A.M.Sub ι') (t' : Matrix Unit ι' ℚ) (S : A.M.Sub ι)
    (t : Matrix Unit ι ℚ) : Prop :=
  ∀ x ∈ S'.1, AuxiliaryTheory.act2 A.M.W g x ∈ S.1 ∧ AuxiliaryTheory.act2 A.M.W t' x = AuxiliaryTheory.act2 A.M.W t (AuxiliaryTheory.act2 A.M.W g x)

variable {S' : A.M.Sub ι'} {t' : Matrix Unit ι' ℚ} {S : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem affineCompatible_iff {g : Matrix ι ι' ℚ} : AffineCompatible g S' t' S t ↔
    (S'.map g : A.M.Sub ι) ≤ S ∧ S' ≤ SubmoduleModel.Sub.comap2 (t' - t * g) ⊥ := by
  rw [SubmoduleModel.Sub.map_le_iff_le_comap2]
  simp only [AffineCompatible, SubmoduleModel.Sub.le_iff_mem, SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_bot2, arithmeticAction_sub_apply, arithmeticAction_mul_apply,
    sub_eq_zero]
  exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩,
    fun h x hx => ⟨h.1 x hx, h.2 x hx⟩⟩
theorem affineCompatible_reindex_source (e : ι' ≃ κ') {g : Matrix ι κ' ℚ} :
    AffineCompatible g (perm_matrix e S') (t'.submatrix id e.symm) S t ↔ AffineCompatible (g.submatrix id e) S' t' S t := by
  unfold AffineCompatible
  refine ⟨fun h x hx => ?_, fun h y hy => ?_⟩
  · simpa [arithmeticAction_submatrix, Function.comp_def] using
      h (x ∘ e.symm) (mem_reindex.2 (by simpa [Function.comp_def] using hx))
  · simpa [arithmeticAction_submatrix, Function.comp_def] using h (y ∘ e) (mem_reindex.1 hy)
theorem affineCompatible_reindex_target (e : ι ≃ κ) {g : Matrix κ ι' ℚ} :
    AffineCompatible g S' t' (perm_matrix e S) (t.submatrix id e.symm) ↔ AffineCompatible (g.submatrix e id) S' t' S t := by
  unfold AffineCompatible
  have hg : ∀ x, AuxiliaryTheory.act2 A.M.W (g.submatrix e id) x = AuxiliaryTheory.act2 A.M.W g x ∘ e :=
    fun x => funext fun k => rfl
  refine forall₂_congr fun x _ => ?_
  rw [hg, mem_reindex, arithmeticAction_submatrix, Equiv.symm_symm, Function.comp_id]
end Perm

section ImportedBelow
variable {ι ι' κ κ' : ℕ → Type}

def Small2 (σ : UltrafilterScale) (g : ∀ J, Matrix (ι J) (ι' J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), entriesBoundedBy (g J) (Real.exp (ε * σ.u J))

private theorem small_iff_matrixExpBound_zero {g : ∀ J, Matrix (ι J) (ι' J) ℚ} :
    Small2 σ g ↔ ConeMatrices.MatrixExpBound σ 0 g := by
  simp only [Small2, ConeMatrices.MatrixExpBound, zero_add]
theorem _root_.AuxiliaryTheory.UltrafilterScale.eventually_pos_scale (σ : UltrafilterScale) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J := by
  exact ConeMatrices.eventually_scale_pos σ
theorem boundedStructure_of_abs_le_one {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : ∀ J k i, |g J k i| ≤ 1) :
    Small2 σ g := by
  exact small_iff_matrixExpBound_zero.2 (ConeMatrices.matrix_exp_bound_of_uniform_bound (C := 1) fun J k i => by exact_mod_cast h J k i)
theorem boundedStructure_ofFun (f : ∀ J, ι J → ι' J) : Small2 σ fun J => selectionMatrix ℚ (f J) := by
  exact small_iff_matrixExpBound_zero.2 (ConeMatrices.matrix_exp_bound_selection f)
theorem boundedStructure_zero : Small2 σ fun J => (0 : Matrix (ι J) (ι' J) ℚ) := by
  exact small_iff_matrixExpBound_zero.2 ConeMatrices.matrix_exp_bound_zero
theorem Small2.neg2 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : Small2 σ g) : Small2 σ fun J => -g J := by
  exact fun ε hε => (h ε hε).mono fun J hIndexJ k i => by simpa using hIndexJ k i
theorem Small2.fromRows2 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} {g' : ∀ J, Matrix (κ J) (ι' J) ℚ}
    (h : Small2 σ g)
    (h' : Small2 σ g') : Small2 σ fun J => Matrix.fromRows (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J h h' k i
  cases k
  exacts [h _ _, h' _ _]
theorem Small2.submatrix2 {g : ∀ J, Matrix (ι J) (ι' J) ℚ} (h : Small2 σ g) (f : ∀ J, κ J → ι J)
    (f' : ∀ J, κ' J → ι' J) : Small2 σ fun J => (g J).submatrix (f J) (f' J) := by
  exact fun ε hε => (h ε hε).mono fun J hIndexJ k i => hIndexJ _ _
variable [∀ J, Fintype (ι J)] [∀ J, Fintype (ι' J)] [∀ J, Fintype (κ J)] [∀ J, Fintype (κ' J)]

def ImportedBelow (σ : UltrafilterScale) (S' : ∀ J, A.M.Sub (ι' J)) (t' : ∀ J, Matrix Unit (ι' J) ℚ)
    (S : ∀ J, A.M.Sub (ι J))
    (t : ∀ J, Matrix Unit (ι J) ℚ) : Prop :=
  ∃ g : ∀ J, Matrix (ι J) (ι' J) ℚ, Small2 σ g ∧
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), AffineCompatible (g J) (S' J) (t' J) (S J) (t J)

theorem le_iff_eventuallyBelow {l' l : StageRepresentative A σ} : l' ≤ l ↔ ImportedBelow σ l'.S l'.t l.S l.t := by
  exact exists_congr fun g =>
    and_congr Iff.rfl (eventually_congr (.of_forall fun J => affineCompatible_iff.symm))
variable {S' : ∀ J, A.M.Sub (ι' J)} {t' : ∀ J, Matrix Unit (ι' J) ℚ} {S : ∀ J, A.M.Sub (ι J)}
  {t : ∀ J, Matrix Unit (ι J) ℚ}

theorem eventuallyBelow_reindex_left (e : ∀ J, ι' J ≃ κ' J) :
    ImportedBelow σ (fun J => perm_matrix (e J) (S' J)) (fun J => (t' J).submatrix id (e J).symm) S t ↔
      ImportedBelow σ S' t' S t := by
  exact ⟨fun ⟨g, hg, hc⟩ => ⟨_, hg.submatrix2 (fun _ => id) fun J => e J,
    hc.mono fun J h => (affineCompatible_reindex_source (e J)).1 h⟩, fun ⟨g, hg, hc⟩ => ⟨_,
    hg.submatrix2 (fun _ => id) fun J => (e J).symm,
    hc.mono fun J h => (affineCompatible_reindex_source (e J)).2 (by simpa using h)⟩⟩
theorem eventuallyBelow_reindex_right (e : ∀ J, ι J ≃ κ J) :
    ImportedBelow σ S' t' (fun J => perm_matrix (e J) (S J)) (fun J => (t J).submatrix id (e J).symm) ↔
      ImportedBelow σ S' t' S t := by
  exact ⟨fun ⟨g, hg, hc⟩ => ⟨_, hg.submatrix2 (fun J => e J) fun _ => id,
    hc.mono fun J h => (affineCompatible_reindex_target (e J)).1 h⟩, fun ⟨g, hg, hc⟩ => ⟨_,
    hg.submatrix2 (fun J => (e J).symm) fun _ => id,
    hc.mono fun J h => (affineCompatible_reindex_target (e J)).2 (by simpa using h)⟩⟩
theorem mk_le_iff {w r n} {l : StageRepresentative A σ} : of_dist_le2 S t w r n ≤ l ↔ ImportedBelow σ S t l.S l.t := by
  exact le_iff_eventuallyBelow.trans (eventuallyBelow_reindex_left fun J => Fintype.equivFin (ι J))
theorem le_mk_iff {w r n} {l : StageRepresentative A σ} : l ≤ of_dist_le2 S t w r n ↔ ImportedBelow σ l.S l.t S t := by
  exact le_iff_eventuallyBelow.trans (eventuallyBelow_reindex_right fun J => Fintype.equivFin (ι J))
theorem mk_le_mk_iff {w r n w' r' n'} :
    (of_dist_le2 S' t' w' r' n' : StageRepresentative A σ) ≤ of_dist_le2 S t w r n ↔ ImportedBelow σ S' t' S t := by
  exact le_iff_eventuallyBelow.trans ((eventuallyBelow_reindex_left fun J => Fintype.equivFin (ι' J)).trans
    (eventuallyBelow_reindex_right fun J => Fintype.equivFin (ι J)))
theorem const_le_iff {φ : ℝ} {l : StageRepresentative A σ} : shift2 (-φ) o ≤ l ↔
    ImportedBelow σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => rationalExp (σ.u J) (-φ) • 1) l.S l.t := by
  refine le_iff_eventuallyBelow.trans (Iff.trans ?_ (eventuallyBelow_reindex_left fun _ => Fintype.equivFin Unit))
  simp only [shift2, o, sub2, of_dist_le2, Matrix.submatrix_smul, Pi.smul_apply]
  exact Iff.rfl
theorem const_le_mk_iff {φ : ℝ} {w r n} : shift2 (-φ) o ≤ (of_dist_le2 S t w r n : StageRepresentative A σ) ↔
    ImportedBelow σ (fun _ => (⊤ : A.M.Sub Unit)) (fun J => rationalExp (σ.u J) (-φ) • 1) S t := by
  exact const_le_iff.trans (eventuallyBelow_reindex_right fun J => Fintype.equivFin (ι J))
theorem height_mk (d : DegreeTheory A) {w r n} (J : ℕ) :
    d.rationalVolume ((of_dist_le2 S t w r n : StageRepresentative A σ).S J) ((of_dist_le2 S t w r n : StageRepresentative A σ).t J) =
      d.rationalVolume (S J) (t J) := by
  exact height_reindex_eq d (Fintype.equivFin (ι J)) (w J)
    (fun _ => mem_reindex) fun _ i => congrArg (t J _) (Equiv.symm_apply_apply _ i)
end ImportedBelow

section Window
variable {κ : Type} [Fintype κ]

theorem mem_blockSum_iff (l : κ → StageRepresentative A σ) (J : ℕ) (x) :
    x ∈ (augmentedSubobject Unit l J).1 ↔ ∀ i, (fun a => x (.inl ⟨i, a⟩)) ∈ ((l i).S J).1 := by
  refine SubmoduleModel.Sub.mem_prod2.trans ((and_iff_left (SubmoduleModel.Sub.mem_top2 _)).trans ?_)
  rw [← Finset.inf_univ_eq_iInf]
  refine (SubmoduleModel.Sub.mem_finset_inf (M := A.M.toSubmoduleModel)).trans (forall_congr' fun i => ?_)
  rw [imp_iff_right (Finset.mem_univ i)]
  refine SubmoduleModel.Sub.mem_comap2.trans (Iff.of_eq (congrArg (· ∈ ((l i).S J).1) ?_))
  refine arithmeticAction_of_selection_entries (R := ℚ) (W := A.M.W) (fun a => (⟨i, a⟩ : Σ i, Fin ((l i).m J))) _
    (fun a => ?_) (fun a p h => ?_) _
  exacts [if_pos rfl, if_neg h]
variable {d : DegreeTheory A} (R : (rankStructure d σ).Real)

theorem tendsto_height_sup_finset (φ : ℝ) (l : κ → StageRepresentative A σ) {ι : ℕ → Type} [∀ J, Fintype (ι J)]
    (e : ∀ J, (Σ i, Fin ((l i).m J)) ≃ ι J) (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (hS : ∀ J x, x ∈ (S J).1 ↔ ∀ i, (fun a => x (e J ⟨i, a⟩)) ∈ ((l i).S J).1)
    (ht : ∀ J i a, t J () (e J ⟨i, a⟩) = (l i).t J () a) :
    Tendsto (fun J => d.rationalVolume (blockSum2 (S J) ⊤)
      (Matrix.fromCols (t J) (rationalExp (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toMeasuredLattice.volume3 (R.C.joinShiftedUnit φ (Finset.univ.sup fun i => R.U (l i))))) := by
  have span : SubmoduleModel.Sub.columnImageSpan (fun _ _ => (1 : ℤ) : Matrix Unit κ ℤ) (fun i => R.U (l i)) =
      Finset.univ.sup fun i => R.U (l i) := Finset.sup_congr rfl fun i _ => SubmoduleModel.Sub.map_one2 _
  rw [← span, R.value φ (fun _ _ => (1 : ℤ) : Matrix Unit κ ℤ) l]
  refine (tendsto_augmented_value_div d φ _ l).congr fun J => congrArg (· / σ.u J) (height_reindex_eq d
    (Equiv.sumCongr (e J) (Equiv.refl Unit)) (augmentedSubobject_word l J) (fun x => SubmoduleModel.Sub.mem_prod2.trans
      ((and_iff_left (SubmoduleModel.Sub.mem_top2 _)).trans ((hS J _).trans
        (mem_blockSum_iff l J (x ∘ Equiv.sumCongr (e J) (Equiv.refl Unit))).symm))) ?_).symm
  rintro ⟨⟩ (⟨i, a⟩ | ⟨⟩) <;> simp [augmentedMatrix, Matrix.fromCols, ht]
theorem tendsto_height_mk (φ : ℝ) {ι : ℕ → Type} [∀ J, Fintype (ι J)] {S : ∀ J, A.M.Sub (ι J)}
    {t : ∀ J, Matrix Unit (ι J) ℚ} {w r n} :
    Tendsto (fun J => d.rationalVolume (blockSum2 (S J) ⊤)
      (Matrix.fromCols (t J) (rationalExp (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) /
      σ.u J) σ.𝒰 (𝓝 (R.C.toMeasuredLattice.volume3 (R.C.joinShiftedUnit φ (R.U (of_dist_le2 S t w r n))))) := by
  have := tendsto_height_sup_finset R φ (fun _ : Unit => (of_dist_le2 S t w r n : StageRepresentative A σ))
    (fun J => Equiv.trans ⟨Sigma.snd, fun x => ⟨(), x⟩, fun _ => rfl, fun _ => rfl⟩
      (Fintype.equivFin (ι J)).symm) S t (fun J x => by
      have e : x ∘ ((Fintype.equivFin (ι J)).symm ∘ Fintype.equivFin (ι J)) = x := by simp
      exact ⟨fun h _ => mem_reindex.2 (e.symm ▸ h), fun h => e ▸ mem_reindex.1 (h ())⟩)
    fun J i a => rfl
  simpa only [Finset.univ_unique, Finset.sup_singleton] using this
theorem tendsto_height_sup (φ : ℝ) (l l' : StageRepresentative A σ) :
    Tendsto (fun J => d.rationalVolume (blockSum2 (blockSum2 (l.S J) (l'.S J)) ⊤)
      (Matrix.fromCols (Matrix.fromCols (l.t J) (l'.t J))
      (rationalExp (σ.u J) (-φ) • (1 : Matrix Unit Unit ℚ))) / σ.u J) σ.𝒰
      (𝓝 (R.C.toMeasuredLattice.volume3 (R.C.joinShiftedUnit φ (R.U l ⊔ R.U l')))) := by
  have := tendsto_height_sup_finset R φ (fun b : Bool => bif b then l else l')
    (ι := fun J => Fin (l.m J) ⊕ Fin (l'.m J))
    (fun J => ⟨fun | ⟨true, a⟩ => .inl a | ⟨false, a⟩ => .inr a,
      Sum.elim (fun a => ⟨true, a⟩) fun a => ⟨false, a⟩,
      by rintro ⟨_ | _, a⟩ <;> rfl, by rintro (a | a) <;> rfl⟩)
    (fun J => blockSum2 (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J x => by rw [Bool.forall_bool]; exact SubmoduleModel.Sub.mem_prod2.trans and_comm)
    fun J b a => by cases b <;> rfl
  simpa only [Fintype.univ_bool, Finset.sup_insert, Finset.sup_singleton, cond_true,
    cond_false] using this
end Window

end StageRepresentative
end AuxiliaryTheory
