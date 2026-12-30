import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.HeightStatement

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcNumberFields.DegreeFree.Laws.CurveA
open AbcFoundations NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcFoundations.HarderNarasimhan PP.Sub

namespace DegLam
variable (A : Host) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem deg_of_equiv (e : ι ≃ κ) {S : A.M.Sub ι} (hS : A.B.toLeveledPartitionPartyModel.Word S) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) : A.dg.deg T = A.dg.deg S := by
  rw [← A.dg.reindex e S hS]
  have act : ∀ x : ι → A.M.W, act A.M.W (bijectionMatrix A.F e) x = fun k => x (e.symm k) :=
    act_pick e.symm _ (fun k => by simp [bijectionMatrix]) fun k i hi => by
      simp only [bijectionMatrix, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  refine congrArg _ (ext_mem fun x => (h x).trans ?_)
  constructor
  · exact fun hx => ⟨_, hx, by simp [act]⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [act] using hy

theorem deg_of_isEmpty [IsEmpty ι] (S : A.M.Sub ι) : A.dg.deg S = 0 := by
  have eq : ∀ S' : A.M.Sub ι, S' = ⊥ := fun S' => ext_mem fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S'.1.zero_mem⟩
  have hS : A.B.toLeveledPartitionPartyModel.Word S := eq S ▸ PP.Word.bot ι
  have h := A.dg.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (PP.Word.oplus hS hS)
  rw [eq (PP.Sub.map _ _), ← eq S, A.dg.oplus S S hS hS] at h
  linarith

theorem deg_pi (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.B.toLeveledPartitionPartyModel.Word (S j)) →
    A.dg.deg (PP.Sub.pi S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι,
    (∀ j, A.B.toLeveledPartitionPartyModel.Word (S j)) → A.dg.deg (PP.Sub.pi S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j))
    ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine deg_of_equiv A ((Equiv.refl ι).prodCongr e) (PP.Word.pi fun j => hS (e j)) fun x => ?_
    rw [mem_pi, mem_pi]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (deg_of_isEmpty A _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.B.toLeveledPartitionPartyModel.Word (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← A.dg.oplus _ _ (hS none) (PP.Word.pi hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine deg_of_equiv A e (PP.Word.oplus (hS none) (PP.Word.pi hS')) fun x => ?_
    rw [mem_pi, mem_oplus, mem_pi, Option.forall]
    rfl

theorem deg_directSum₂ {U : ι → A.M.Sub Unit} (h : ∀ j, A.B.toLeveledPartitionPartyModel.Word (U j)) :
    A.dg.deg (HarderNarasimhan.directSumSub U) = ∑ j, A.dg.deg (U j) := by
  rw [← deg_pi A ι U h]
  refine deg_of_equiv A (Equiv.uniqueProd ι Unit) (PP.Word.pi h) fun x => ?_
  rw [mem_pi, HarderNarasimhan.mem_directSumSub]
  rfl

theorem D_eq_sum (y : A.M.F) {R : ℕ} (hy : IsIntegerLabel y R) :
    A.D y = -∑ j ∈ Finset.range (2 * R), A.deg (y.step ((R : ℝ) - j)) := by
  rw [Host.D, hy.integral_step A.deg A.deg_bot A.deg_top,
    SectionHeight.sum_levels R fun a => A.deg (y.step a)]

end DegLam

open DegLam in
theorem degLam : DegLam := by
  intro A k E
  rw [SectionHeight.lam, deg_directSum₂ A (U := fun i : SectionHeight.Rows E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [D_eq_sum A (E.z v) (E.int v), neg_neg, Finset.sum_range]
  rfl

end AbcNumberFields.DegreeFree.Laws.CurveA
