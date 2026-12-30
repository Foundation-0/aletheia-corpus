import AbcConjecture.NumberFields.AllDegrees.ContinuedJets

noncomputable section
namespace AbcNumberFields.DegreeFree
namespace FrameCompletion

open AbcFoundations.JetTheory (Kb)

variable {p : ℕ} [Fact p.Prime]

theorem exists_residue_basis {A σ : Type} [Fintype A] (w : Matrix σ A (Witt p)) (hw : IsFrame w) :
    ∃ (i : σ ↪ A) (v : A → A → Kb p), LinearIndependent (Kb p) v ∧ ∀ α l, v (i α) l = (w α l).coeff 0 := by
  let r : σ → A → Kb p := fun α l => (w α l).coeff 0
  have hr : LinearIndependent (Kb p) r := hw
  have hs : LinearIndepOn (Kb p) id (Set.range r) := (linearIndepOn_id_range_iff hr.injective).mpr hr
  let B := Module.Basis.extend hs
  let e := B.indexEquiv (Pi.basisFun (Kb p) A)
  let j : σ ↪ hs.extend (Set.subset_univ _) :=
    ⟨fun α => ⟨r α, hs.subset_extend _ (Set.mem_range_self α)⟩, fun a b h => hr.injective (congrArg Subtype.val h)⟩
  refine ⟨j.trans e.toEmbedding, fun a => (e.symm a : A → Kb p), ?_, fun α l => ?_⟩
  · have hB := B.linearIndependent.comp e.symm e.symm.injective
    rwa [Module.Basis.coe_extend] at hB
  · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    rfl

theorem isUnit_det_of_residue {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (Witt p)) (v : A → A → Kb p)
    (hv : LinearIndependent (Kb p) v) (hh : ∀ a l, (h a l).coeff 0 = v a l) : IsUnit h.det := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have hmap : (WittVector.constantCoeff : Witt p →+* Kb p).mapMatrix h = Matrix.of v := by
    ext a l
    simp [WittVector.constantCoeff_apply, hh]
  have hdet : h.det.coeff 0 = (Matrix.of v).det := by
    rw [← hmap, ← RingHom.map_det, WittVector.constantCoeff_apply]
  rw [hdet]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hv)).ne_zero

theorem det_border_eq_one {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (Witt p)) (hu : IsUnit h.det) :
    Matrix.det (fun x y : Option A => Option.elim x (Option.elim y (↑hu.unit⁻¹ : Witt p) fun _ => 0)
      fun a => Option.elim y 0 (h a)) = 1 := by
  set g : Matrix (Option A) (Option A) (Witt p) := fun x y =>
    Option.elim x (Option.elim y (↑hu.unit⁻¹ : Witt p) fun _ => 0) fun a => Option.elim y 0 (h a)
  let e := Equiv.optionEquivSumPUnit.{0} A
  have hb : Matrix.reindex e e g = Matrix.fromBlocks h 0 0 (Matrix.of fun _ _ => (↑hu.unit⁻¹ : Witt p)) := by
    refine Matrix.ext fun x y => ?_
    rcases x with a | _ <;> rcases y with l | _ <;> rfl
  rw [← Matrix.det_reindex_self e, hb, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_unique (Matrix.of fun _ _ => (↑hu.unit⁻¹ : Witt p))]
  exact hu.mul_val_inv

end FrameCompletion

open FrameCompletion in
theorem frameCompletion : FrameCompletion := by
  intro p _ A σ _ _ _ w hw
  classical
  obtain ⟨i, v, hv, hvw⟩ := exists_residue_basis w hw
  let h : Matrix A A (Witt p) := fun a l =>
    if hx : ∃ α, i α = a then w hx.choose l else WittVector.teichmuller p (v a l)
  have hrow : ∀ α l, h (i α) l = w α l := by
    intro α l
    simp only [h]
    split_ifs with hx
    · rw [i.injective hx.choose_spec]
    · exact absurd ⟨α, rfl⟩ hx
  have hres : ∀ a l, (h a l).coeff 0 = v a l := by
    intro a l
    by_cases hx : ∃ α, i α = a
    · obtain ⟨α, rfl⟩ := hx
      rw [hrow, hvw]
    · simp [h, hx]
  have hu := isUnit_det_of_residue h v hv hres
  exact ⟨i, _, det_border_eq_one h hu, fun α => ⟨rfl, fun l => hrow α l⟩⟩

end AbcNumberFields.DegreeFree
