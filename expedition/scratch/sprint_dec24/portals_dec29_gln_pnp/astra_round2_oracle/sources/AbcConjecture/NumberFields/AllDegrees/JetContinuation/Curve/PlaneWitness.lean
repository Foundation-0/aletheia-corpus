import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.CurveLawStatement
import AbcConjecture.NumberFields.AllDegrees.Slope.FibreRepresentative

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Curve
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree

namespace PlaneWitness

theorem injective_pair {σ : Type} {α γ : σ} (h : α ≠ γ) :
    Function.Injective (Sum.elim (fun _ : Unit => α) fun _ : Unit => γ) := by
  rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) hxy
  · rfl
  · exact absurd hxy h
  · exact absurd hxy.symm h
  · rfl

section Shear

variable {p : ℕ} [Fact p.Prime] {A σ B : Type} [DecidableEq σ] [Fintype B] {top bot : B → σ}

theorem sum_ite_top {R : Type} [AddCommMonoid R] (hinj : Function.Injective (Sum.elim top bot)) (β : B) (f : B → R) :
    (∑ β', if top β' = top β then f β' else 0) = f β := by
  rw [Finset.sum_eq_single β]
  · simp
  · intro β' _ hne
    have h : top β' ≠ top β := fun h => hne (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
    simp [h]
  · simp

theorem shearRows_eq_rowShear (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t : Witt p)
    (w : Matrix σ A (Witt p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    shearRows top bot t w α = rowShear (top β) (bot β) t w α := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [shearRows, rowShear, sum_ite_top hinj β]
    simp
  · simp [shearRows, rowShear, hsep]

theorem mixed_eq_rowShear (hinj : Function.Injective (Sum.elim top bot)) (β : B) (t' u : Witt p)
    (w : Matrix σ A (Witt p)) (α : σ) (hα : α = top β ∨ α = bot β) :
    rowShear (top β) (bot β) (t' - u) (shearRows top bot u w) α = rowShear (top β) (bot β) t' w α := by
  have hsep : ∀ β β', top β' ≠ bot β := fun β β' h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h)
  funext l
  rcases hα with rfl | rfl
  · simp only [shearRows, rowShear, sum_ite_top hinj β]
    simp [hsep]
    ring
  · simp [shearRows, rowShear, hsep]

theorem mixed_eq_shearRows (β : B) (t' u : Witt p) (w : Matrix σ A (Witt p)) (α : σ) (hα : ¬(α = top β ∨ α = bot β)) :
    rowShear (top β) (bot β) (t' - u) (shearRows top bot u w) α = shearRows top bot u w α := by
  have h : top β ≠ α := fun h => hα (Or.inl h.symm)
  funext l
  simp [rowShear, shearRows, h]

end Shear

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {ζ : Comb W n} {ξ : CombOver W n}
  {κ : ℝ} {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] {Z : A → NameSampleSpace → ZMod (p ^ n)}

theorem point_eq_of_rows (hr : IsFrameRule ζ ξ κ) (hZ : Unif (fun ω α => Z α ω)) (S : σ → Prop) [DecidablePred S]
    {M M' : Matrix σ A (Witt p)} (hM : IsFrame M) (hM' : IsFrame M') (hMM' : ∀ α, S α → M α = M' α)
    {a : σ × Fin n → ℝ≥0} (ha : ∀ x, ¬ S x.1 → a x = 0) : ξ Z M a = ξ Z M' a := by
  have hs : ∀ q : σ × Fin n, q.1 ∉ Set.range (Function.Embedding.subtype S) → a q = 0 := fun q hq =>
    ha q fun h => hq ⟨⟨q.1, h⟩, rfl⟩
  rw [hr.sub Z M (Function.Embedding.subtype S) a hZ hM hs, hr.sub Z M' (Function.Embedding.subtype S) a hZ hM' hs]
  congr 1
  funext i l
  exact congrFun (hMM' i.1 i.2) l

theorem inner_eq_zero_of_disjoint_rows [DecidableEq σ] (hr : IsFrameRule ζ ξ κ) (hZ : Unif (fun ω α => Z α ω)) (S : σ → Prop)
    {M : Matrix σ A (Witt p)} (hM : IsFrame M) {a b : σ × Fin n → ℝ≥0} (ha : ∀ x, S x.1 → a x = 0)
    (hb : ∀ y, ¬ S y.1 → b y = 0) : ip (ξ Z M a) (ξ Z M b) = 0 := by
  rw [hr.gram Z M a b hZ hM]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : S y.1
  · by_cases hxy : x.1 = y.1
    · rw [ha x (hxy ▸ hy)]
      simp
    · simp [Heights.gram, hxy]
  · simp [hb y hy]

theorem inner_eq_norm_sq_of_rows [DecidableEq σ] (hr : IsFrameRule ζ ξ κ) (hZ : Unif (fun ω α => Z α ω)) (S : σ → Prop)
    {M M' : Matrix σ A (Witt p)} (hM : IsFrame M) (hM' : IsFrame M') {a e : σ × Fin n → ℝ≥0}
    (hea : ∀ y, S y.1 → e y = a y) (he : ∀ y, ¬ S y.1 → e y = 0) :
    ip (ξ Z M a) (ξ Z M e) = nrm (ξ Z M' e) ^ 2 := by
  have hsq : nrm (ξ Z M' e) ^ 2 = ip (ξ Z M' e) (ξ Z M' e) := by simp [HCone.ip]
  rw [hsq, hr.gram Z M a e hZ hM, hr.gram Z M' e e hZ hM']
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : S y.1
  · by_cases hxy : x.1 = y.1
    · rw [hea x (hxy ▸ hy)]
    · simp [Heights.gram, hxy]
  · simp [he y hy]

end PlaneWitness

open Classical in
theorem planeWitness : PlaneWitness := by
  intro p _ _ W n ξ κ ζ hr A σ B _ _ _ _ _ Z w top bot k N s a β c hZ hw hinj hP
  obtain ⟨B₀, hBF, hB⟩ := hP.fib
  have hsep : ∀ β₁ β₂, top β₁ ≠ bot β₂ := fun β₁ β₂ h => Sum.inl_ne_inr (@hinj (.inl β₁) (.inr β₂) h)
  have hframe : ∀ t, IsFrame (shearRows top bot t w) := fun t => Layer.FibreRep.isFrame_shearRows hinj t hw
  have hframe₁ : ∀ (t : Witt p) {M : Matrix σ A (Witt p)}, IsFrame M → IsFrame (rowShear (top β) (bot β) t M) :=
    fun t _ hM => Layer.FibreRep.isFrame_shearRows (PlaneWitness.injective_pair (hsep β β)) t hM
  set S : σ → Prop := fun α => α = top β ∨ α = bot β with hS
  set e := planePart (top β) (bot β) a with he
  have he0 : ∀ x : σ × Fin n, ¬ S x.1 → e x = 0 := fun x hx => ite_eq_right hx
  have hea : ∀ x : σ × Fin n, S x.1 → e x = a x := fun x hx => ite_eq_left hx
  have hplane : ∀ t, ξ Z (shearRows top bot t w) e = ξ Z (rowShear (top β) (bot β) t w) e := fun t =>
    PlaneWitness.point_eq_of_rows hr hZ S (hframe t) (hframe₁ t hw) (PlaneWitness.shearRows_eq_rowShear hinj β t w) he0
  have hsB : s.coeff 0 ∉ B₀ := fun h => Finset.disjoint_left.1 hBF h (Finset.mem_insert_self _ _)
  refine ⟨hP.fin, (hB _ hsB s rfl).1.trans (hplane s).symm, ?_, ?_⟩
  · refine Filter.eventually_cofinite.2 (B₀.finite_toSet.subset fun t ht => ?_)
    by_contra htB
    exact ht ((hB t htB _ (WittVector.teichmuller_coeff_zero p t)).1.trans (hplane _).symm)
  have hdg : c.dg ≤ planeMass κ top bot e := by
    refine hP.dg.trans (le_of_eq ?_)
    unfold planeMass
    rw [Finset.sum_eq_single β]
    · intro β' _ hne
      have h1 : ∀ j, e (top β', j) = 0 := fun j => he0 _ (by
        rintro (h | h)
        · exact hne (Sum.inl_injective (@hinj (.inl β') (.inl β) h))
        · exact hsep β' β h)
      have h2 : ∀ j, e (bot β', j) = 0 := fun j => he0 _ (by
        rintro (h | h)
        · exact hsep β β' h.symm
        · exact hne (Sum.inr_injective (@hinj (.inr β') (.inr β) h)))
      simp [Heights.mass, h1, h2]
    · simp
  have hv : ∀ v, ip (ξ Z (shearRows top bot (N v : Witt p) w) a) (ξ Z (shearRows top bot (N v : Witt p) w) e) ≤
      c.con (ptK (N v : ZMod p)) (ξ Z (shearRows top bot (N v : Witt p) w) a) := by
    intro v
    set u : Witt p := (N v : Witt p) with hu
    set r : σ × Fin n → ℝ≥0 := fun x => if S x.1 then 0 else a x with hr'
    have hsplit : a = e + r := by
      funext x
      by_cases hx : S x.1
      · simp [hea x hx, hr', hx]
      · simp [he0 x hx, hr', hx]
    have hr0 : ∀ x, ¬¬S x.1 → r x = 0 := fun x hx => ite_eq_left (not_not.1 hx)
    have hpt : ptK (N v : ZMod p) = ((u.coeff 0 : JetTheory.Kb p) : OnePoint (JetTheory.Kb p)) := by
      simp only [ptK, hu, ← WittVector.constantCoeff_apply, map_intCast]
    have huB : u.coeff 0 ∉ B₀ := fun h =>
      Finset.disjoint_left.1 hBF h (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
    have hcon : nrm (ξ Z w e) ^ 2 ≤ c.con (ptK (N v : ZMod p)) (ξ Z (shearRows top bot u w) e) := by
      rw [hpt, hplane]
      exact (hB _ huB u rfl).2
    have hcst : ip (HarderNarasimhan.CurveFiltration.cst (HarderNarasimhan.Lev.frob (JetTheory.Kb p) p) (ξ Z (shearRows top bot u w) r)) c = 0 := by
      refine tendsto_nhds_unique (HarderNarasimhan.CurveFiltration.tendsto_inner_fiber_cofinite _ c) (tendsto_const_nhds.congr' ?_)
      refine Filter.eventually_cofinite.2
        ((Set.Finite.insert OnePoint.infty (B₀.finite_toSet.image fun t : JetTheory.Kb p => (t : OnePoint (JetTheory.Kb p)))).subset ?_)
      intro x hx
      induction x using OnePoint.rec
      · exact Set.mem_insert _ _
      · rename_i t
        refine Set.mem_insert_of_mem _ ⟨t, ?_, rfl⟩
        by_contra htB
        apply hx
        set t' := WittVector.teichmuller p t
        have hw' : IsFrame (rowShear (top β) (bot β) (t' - u) (shearRows top bot u w)) := hframe₁ _ (hframe u)
        have h1 := PlaneWitness.point_eq_of_rows hr hZ (fun α => ¬ S α) hw' (hframe u)
          (PlaneWitness.mixed_eq_shearRows β t' u w) hr0
        have h2 := PlaneWitness.point_eq_of_rows hr hZ S hw' (hframe₁ t' hw)
          (PlaneWitness.mixed_eq_rowShear hinj β t' u w) he0
        beta_reduce
        rw [HarderNarasimhan.CurveFiltration.cst_fib, (hB t htB t' (WittVector.teichmuller_coeff_zero p t)).1, ← h1, ← h2]
        exact (PlaneWitness.inner_eq_zero_of_disjoint_rows hr hZ S hw' (fun x hx => ite_eq_left hx) he0).symm
    have hza : ξ Z (shearRows top bot u w) a = ξ Z (shearRows top bot u w) e ⊞₂ ξ Z (shearRows top bot u w) r := by
      conv_lhs => rw [hsplit]
      exact hr.add Z _ e r hZ (hframe u)
    have hbox := HarderNarasimhan.CurveFiltration.con_box c (ptK (N v : ZMod p)) (ξ Z (shearRows top bot u w) e) (ξ Z (shearRows top bot u w) r)
    rw [hcst, ← hza] at hbox
    rw [PlaneWitness.inner_eq_norm_sq_of_rows hr hZ S (hframe u) hw hea he0]
    linarith
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hv v
  linarith

end AbcNumberFields.DegreeFree.Continued.Curve
