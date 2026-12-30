module

public import AbcConjecture.Foundations.JetTheory.LiftLabels
import AbcConjecture.Foundations.JetTheory.ShiftOrder.Variables

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AbcFoundations.WittJets.Add
open HCone JetTheory ShiftOrder
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def two (x : (NameSampleSpace → Γ) → W.M.F) (y : (NameSampleSpace → Δ) → W.M.F) (E : NameSampleSpace → Γ × Δ) : W.M.F :=
  x (fun ω => (E ω).1) ⊞₂ y fun ω => (E ω).2

theorem unif_cross {Γ' Δ' : Type} [Fintype Γ'] [Fintype Δ'] {A : NameSampleSpace → Γ} {B : NameSampleSpace → Δ} {A' : NameSampleSpace → Γ'} {B' : NameSampleSpace → Δ'}
    (h : Unif (pair (pair A B) (pair A' B'))) :
    Unif (pair (pair A A') (pair B B')) := h.comp (balanced_equiv (Equiv.prodProdProdComm _ _ _ _))

variable {x x' : (NameSampleSpace → Γ) → W.M.F} {y y' : (NameSampleSpace → Δ) → W.M.F}
theorem eqv_two (hx : Eqv x) (hy : Eqv y) : Eqv (two x y) := fun g E hE => by
  have u : Unif (pair (fun ω => (E ω).1) fun ω => (E ω).2) := hE
  rw [two, g_box, hx g _ u.fst, hy g _ u.snd]
  rfl

section Limits
variable [AddCommGroup Γ]
theorem le_of_tendsto {xs : ℕ → (NameSampleSpace → Γ) → W.M.F} (h : ∀ n, ShiftLe (xs n) x')
    (lim : ∀ E, Unif E → Tendsto (fun n => xs n E) atTop (𝓝 (x E))) : ShiftLe x x' := fun E E' hE => by
  have box : ∀ L, Unif L → Tendsto (fun n => xs n L ⊞₂ x' E') atTop (𝓝 (x L ⊞₂ x' E')) := fun L hL => by
    simpa only [Function.comp_def] using
      (continuous_box.tendsto (x L, x' E')).comp ((lim L hL).prodMk_nhds tendsto_const_nhds)
  exact tendsto_nhds_unique (box _ (hE.add_fun id).fst) ((box E hE.fst).congr fun n => (h n E E' hE).symm)
theorem le_of_smul {c : ℝ≥0} (hc : c ≠ 0) (h : ShiftLe (fun E => c • x E) fun E => c • x' E) : ShiftLe x x' := by
  simpa only [inv_smul_smul₀ hc] using h.smul c⁻¹
theorem le_congr_right {x'' : (NameSampleSpace → Γ) → W.M.F} (h : ShiftLe x x') (e : ∀ E, Unif E → x' E = x'' E) : ShiftLe x x'' :=
  fun E E' hE => e E' hE.snd ▸ h E E' hE
variable [AddCommGroup Δ]
theorem le_equiv (e : Δ ≃+ Γ) (h : ShiftLe x x') : ShiftLe (fun E => x (e ∘ E)) fun E => x' (e ∘ E) := fun E E' hE => by
  simpa only [Function.comp_def, map_add] using
    h (e ∘ E) (e ∘ E') (hE.comp (balanced_equiv (e.toEquiv.prodCongr e.toEquiv)))
theorem le_of_equiv (e : Δ ≃+ Γ) (h : ShiftLe (fun E => x (e ∘ E)) fun E => x' (e ∘ E)) : ShiftLe x x' := by
  simpa only [Function.comp_def, AddEquiv.apply_symm_apply] using le_equiv e.symm h
end Limits

variable [W.IsDense]
theorem normal_box_of_unif_pair (hx : IsNormalPoint x) (hy : IsNormalPoint y) {A : NameSampleSpace → Γ} {B : NameSampleSpace → Δ} (u : Unif (pair A B)) : InInvariantPolarCone (x A ⊞₂ y B) :=
  (N_box_var u.indep (hx.inN _ u.fst) (hx.eqv.fix u.fst) (hy.eqv.fix u.snd)).2 (hy.inN _ u.snd)
theorem normalPoint_two (hx : IsNormalPoint x) (hy : IsNormalPoint y) : IsNormalPoint (two x y) :=
  ⟨eqv_two hx.eqv hy.eqv, fun E hE => normal_box_of_unif_pair hx hy (A := fun ω => (E ω).1) (B := fun ω => (E ω).2) hE⟩

theorem two_box (hx : IsNormalPoint x) (hy : IsNormalPoint y) (hx' : Eqv x') (hy' : Eqv y') {A A' : NameSampleSpace → Γ} {B B' : NameSampleSpace → Δ}
    (h : Unif (pair (pair A B) (pair A' B'))) :
    (x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B') = (x A ⊞₂ x' A') ⊞₂ (y B ⊞₂ y' B') := by
  obtain ⟨u, u', ind⟩ := unif_pair_iff.1 h
  exact (N_prod_var ind (hx.inN _ u.fst) (hy.inN _ u.snd) (normal_box_of_unif_pair hx hy u)
    ((hx.eqv.fix u.fst).mono (funOf_fst A B)) ((hy.eqv.fix u.snd).mono (funOf_snd A B))
    ((hx'.fix u'.fst).mono (funOf_fst A' B')) ((hy'.fix u'.snd).mono (funOf_snd A' B'))).2.2.symm

variable [AddCommGroup Γ] [AddCommGroup Δ]
theorem le_two (hx : IsNormalPoint x) (hy : IsNormalPoint y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : ShiftLe x x') (h₂ : ShiftLe y y') :
    ShiftLe (two x y) (two x' y') := fun E E' hE => by
  have cross := unif_cross (A := fun ω => (E ω).1) (B := fun ω => (E ω).2) hE
  refine (two_box hx hy hx' hy' (hE.add_fun id)).trans (.trans ?_ (two_box hx hy hx' hy' hE).symm)
  exact congrArg₂ (· ⊞₂ ·) (h₁ _ _ cross.fst) (h₂ _ _ cross.snd)

omit [AddCommGroup Γ] [AddCommGroup Δ] in
theorem condProj_pair_box_box (hx : IsNormalPoint x) (hy : IsNormalPoint y) (hx' : Eqv x') (hy' : IsNormalPoint y') {A A' : NameSampleSpace → Γ} {B B' : NameSampleSpace → Δ}
    (h : Unif (pair (pair A B) (pair A' B'))) :
    prZ (pair A A') ((x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B')) = x A ⊞₂ x' A' := by
  have cross := unif_cross h
  have fix : Fix (pair A A') (x A ⊞₂ x' A') := (eqv_two hx.eqv hx').fix cross.fst
  have fix' : Fix (pair B B') (y B ⊞₂ y' B') := (eqv_two hy.eqv hy'.eqv).fix cross.snd
  rw [two_box hx hy hx' hy'.eqv h, box_comm,
    proj_box_eq_of_indep cross.indep.symm (funOf_refl _) (normal_box_of_unif_pair hy hy' cross.snd) fix' fix]
  exact Hadamard.proj_eq_self ((cone_fix _).1.cconv (cone_fix _).2) fix

omit [Fintype Γ] [W.IsDense] in
theorem condProj_pair_shear (A A' : NameSampleSpace → Γ) (u : W.M.F) : prZ (pair (fun ω => A ω + A' ω) A') u = prZ (pair A A') u :=
  proj_congr_of_funOf (funOf_comp (fun c : Γ × Γ => (c.1 + c.2, c.2)) (pair A A')) (fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ e₂.symm))) e₂) u

theorem le_of_two (hx : IsNormalPoint x) (hy : IsNormalPoint y) (hx' : Eqv x') (hy' : IsNormalPoint y') (h : ShiftLe (two x y) (two x' y')) :
    ShiftLe x x' := fun A A' hA => by
  obtain ⟨B, hB, ind⟩ := exists_indep (Δ × Δ) hA.1
  have all : Unif (pair (pair A fun ω => (B ω).1) (pair A' fun ω => (B ω).2)) :=
    unif_cross (unif_pair_iff.2 ⟨hA, (hB :), ind.symm⟩ : Unif (pair (pair A A') B))
  have moved : Unif (pair (pair (fun ω => A ω + A' ω) fun ω => (B ω).1 + (B ω).2) (pair A' fun ω => (B ω).2)) :=
    all.add_fun id
  rw [← condProj_pair_box_box hx hy hx' hy' all, ← condProj_pair_box_box hx hy hx' hy' moved, condProj_pair_shear]
  have fixed := h _ _ all
  exact congrArg (prZ (pair A A')) fixed

end AbcFoundations.WittJets.Add
