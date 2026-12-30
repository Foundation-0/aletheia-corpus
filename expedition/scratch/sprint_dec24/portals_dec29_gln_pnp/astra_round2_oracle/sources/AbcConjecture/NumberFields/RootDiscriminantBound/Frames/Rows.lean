import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcNumberFields.E.Scale (Sep)
open AbcNumberFields.G (Blk BlockVariableName)

namespace RowFacts
variable {A : Host} {n : ℕ} (K : Ctx A n)

theorem row_empty (b : Bool) : K.row b ∅ = 1 := by
  cases b <;> simp [Ctx.row, K.mon_empty]

theorem rows_empty {σ : Type} [DecidableEq σ] [Kind σ] (α γ : σ) :
    K.rows σ α (γ, ∅) = if γ = α then 1 else 0 := by
  simp only [Ctx.rows]
  split_ifs <;> simp [row_empty]

theorem form_rows {σ : Type} [Fintype σ] [DecidableEq σ] [Kind σ] (α : σ) (v : σ × K.C → ℤ) :
    form (K.rows σ) α v = ∑ I, K.row (Kind.int α) I * (v (α, I) : A.O) := by
  simp only [form, Ctx.rows, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single α (fun γ _ h => by simp [h]) (by simp)]
  simp

theorem form_rows_int {σ : Type} [Fintype σ] [DecidableEq σ] [Kind σ] {α : σ}
    (h : Kind.int α = true) (v : σ × K.C → ℤ) : form (K.rows σ) α v = v (α, ∅) := by
  simp [form_rows, Ctx.row, h]

theorem form_shearO {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ]
    (top bot : B → σ) (e : B → R) (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) :
    form (shearO top bot e w) α v = form w α v + ∑ β with top β = α, e β * form w (bot β) v := by
  simp only [form, shearO, add_mul, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem shear_apply_of_top_ne {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (c : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) {l : σ × Finset (Fin r)}
    (h : ∀ β, top β ≠ l.1) : shV top bot c v l = v l := by
  simp [shV, h]

theorem shear_shear_eq_shear_add {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c c' : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) :
    shV top bot c' (shV top bot c v) = shV top bot (c + c') v := by
  funext l
  simp only [shV, h, ite_false, Finset.sum_const_zero, add_zero]
  simp only [← Finset.sum_filter, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem shear_zero_apply {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (v : σ × Finset (Fin r) → ℤ) : shV top bot 0 v = v := by
  funext l
  simp [shV]

theorem onto_shear {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c : B → Finset (Fin r) → ℤ) : Onto (shV top bot c) := by
  refine ⟨fun v v' => ?_, fun u => ⟨shV top bot (-c) u, ?_⟩⟩
  · funext l
    simp only [shV, ← Finset.sum_filter, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · rw [shear_shear_eq_shear_add h, neg_add_cancel, shear_zero_apply]

theorem top_ne_bot {σ B : Type} [Kind σ] {top bot : B → σ}
    (hk : ∀ β, Kind.int (top β) = false ∧ Kind.int (bot β) = true)
    (β β' : B) : top β ≠ bot β' := fun e => by
  have h := (hk β).1
  rw [e, (hk β').2] at h
  exact Bool.noConfusion h

variable {σ : Type} [Fintype σ] [DecidableEq σ] [Kind σ] {B : Type} [Fintype B]

theorem form_rows_shear {top bot : B → σ}
    (hk : ∀ β, Kind.int (top β) = false ∧ Kind.int (bot β) = true) (c : B → K.C → ℤ) (α : σ)
    (v : σ × K.C → ℤ) : form (K.rows σ) α (shV top bot c v) =
      form (K.rows σ) α v + ∑ β with top β = α, K.val (c β) * (v (bot β, ∅) : A.O) := by
  rw [form_rows, form_rows]
  simp only [shV, ← Finset.sum_filter, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  obtain rfl := (Finset.mem_filter.1 hβ).2
  simp only [Ctx.val, Finset.sum_mul, Ctx.row, (hk β).1]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  ring

theorem pulls_shear {top bot : B → σ}
    (hk : ∀ β, Kind.int (top β) = false ∧ Kind.int (bot β) = true) (c : B → K.C → ℤ)
    (e : B → A.O) : Pulls (shV top bot c) (shearO top bot e (K.rows σ))
      (shearO top bot (fun β => e β + K.val (c β)) (K.rows σ)) := by
  refine ⟨onto_shear (top_ne_bot hk) c, fun α v => ?_⟩
  have hb : ∀ (β : B) (u : σ × K.C → ℤ), form (K.rows σ) (bot β) u = u (bot β, ∅) :=
    fun β u => form_rows_int K (hk β).2 u
  have hs : ∀ β, shV top bot c v (bot β, ∅) = v (bot β, ∅) := fun β =>
    shear_apply_of_top_ne top bot c v fun β' => top_ne_bot hk β' β
  rw [form_shearO, form_shearO, form_rows_shear K hk]
  simp only [hb, hs, add_mul, Finset.sum_add_distrib]
  ring

omit [DecidableEq σ] [Kind σ] in
theorem frameAt_of {𝒜 : Type} (P : A.FieldPair) (w : σ → 𝒜 → A.O)
    (h : ∀ g : σ → AbcFoundations.JetTheory.Kb P.1,
      (∀ l, ∑ α, g α * (P.2 (w α l)).coeff 0 = 0) → ∀ α, g α = 0) :
    FrameAt P w := by
  refine Fintype.linearIndependent_iff.2 fun g hg => h g fun l => ?_
  simpa using congrFun hg l

theorem frameAt_shearO {σ : Type} [Finite σ] [DecidableEq σ] [Kind σ] {top bot : B → σ}
    (hk : ∀ β, Kind.int (top β) = false ∧ Kind.int (bot β) = true) (e : B → A.O) (P : A.FieldPair) :
    FrameAt P (shearO top bot e (K.rows σ)) := by
  have hbot : ∀ (β : B) (γ : σ), Kind.int γ = false → bot β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).2
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have htop : ∀ (β : B) (γ : σ), Kind.int γ = true → top β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).1
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have := Fintype.ofFinite σ
  refine frameAt_of P _ fun g hg => ?_
  have h1 : ∀ γ, Kind.int γ = false → g γ = 0 := by
    intro γ hγ
    have := hg (γ, ∅)
    simp only [shearO, rows_empty, fun β => (hbot β γ hγ).symm, ite_false,
      mul_zero] at this
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [Ne.symm hα]) (by simp)] at this
    simpa using this
  intro γ
  cases hγ : Kind.int γ
  · exact h1 γ hγ
  have := hg (γ, ∅)
  rw [Finset.sum_eq_single γ] at this
  · simpa [shearO, rows_empty, htop _ γ hγ] using this
  · intro α _ hα
    cases hα' : Kind.int α
    · simp [h1 α hα']
    · simp [shearO, rows_empty, Ne.symm hα, htop _ α hα']
  · simp

theorem rowLaws : RowLaws K σ where
  frame P := by
    refine frameAt_of P _ fun g hg γ => ?_
    have := hg (γ, ∅)
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [rows_empty, Ne.symm hα]) (by simp)] at this
    simpa [rows_empty] using this
  comp {τ} _ _ _ f hf hk := by
    refine ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend (Prod.map f id) u 0,
      Function.extend_comp (hf.prodMap Function.injective_id) u 0⟩⟩, fun β v => ?_⟩
    change form (K.rows σ) (f β) v = _
    rw [form_rows, form_rows, hk]
    rfl
  add α γ u hne hk := by
    refine ⟨⟨fun v v' => ?_, fun w => ⟨each (addTo α γ (-u)) w, ?_⟩⟩, fun β v => ?_⟩
    · funext l
      simp only [each, addTo, Function.update_apply, Pi.add_apply]
      split_ifs <;> ring
    · funext ⟨a, I⟩
      by_cases h1 : a = α
      · subst h1
        simp [each, addTo, Function.update_apply, hne.symm]
      · simp [each, addTo, Function.update_apply, h1]
    · simp only [form_shearO, form_rows]
      by_cases hβ : β = α
      · subst hβ
        simp only [hk, Finset.filter_true, Finset.univ_unique, PUnit.default_eq_unit,
          Finset.mul_sum, Finset.sum_const, Finset.card_singleton, one_smul, each, addTo,
          Function.update_self, Int.cast_add, Int.cast_mul, mul_add, Finset.sum_add_distrib,
          add_right_inj]
        refine Finset.sum_congr rfl fun I _ => ?_
        ring
      · simp [each, addTo, hβ, Ne.symm hβ]
  shear top bot c hsep := by
    refine ⟨fun v => ?_, onto_shear (fun β β' => hsep.2 β β') c, fun hk e => pulls_shear K hk c e⟩
    rw [shear_shear_eq_shear_add (fun β β' => hsep.2 β β'), add_neg_cancel, shear_zero_apply]

variable {ι : Type} [Finite ι] [DecidableEq ι] (dep : ι → ℕ)

theorem frame_eq_shear_rows (z : ι → K.C → ℤ) : frW K dep z = shearO (fun β : Blk dep => ((β, false) : BlockVariableName dep))
    (fun β => (β, true)) (fun β => K.val (z (AbcNumberFields.G.Blk.l β))) (K.rows (BlockVariableName dep)) := by
  funext x l
  rcases x with ⟨β, b⟩
  cases b <;> simp [frW, AbcNumberFields.G.fr, shearO]

theorem val_add (c c' : K.C → ℤ) : K.val (c + c') = K.val c + K.val c' := by
  simp [Ctx.val, add_mul, Finset.sum_add_distrib]

end RowFacts

open RowFacts in
theorem rowFactsOf : RowFactsOf := by
  intro A n K
  refine ⟨fun σ _ _ _ => rowLaws K, fun {ι} _ _ dep z z' => ?_⟩
  have hk : ∀ β : Blk dep, Kind.int (((β, false) : BlockVariableName dep)) = false ∧
      Kind.int (((β, true) : BlockVariableName dep)) = true := fun _ => ⟨rfl, rfl⟩
  have hsep := top_ne_bot hk
  refine ⟨?_, ?_, fun v => ?_, ?_, fun P => ?_, frame_eq_shear_rows K dep z⟩
  · funext x l
    rcases x with ⟨β, b⟩
    cases b <;> simp [frW, AbcNumberFields.G.fr, Ctx.val]
  · funext v l
    simp [frV, shV]
  · simp only [frV]
    rw [shear_shear_eq_shear_add hsep]
    have h0 : ((fun β : Blk dep => z (AbcNumberFields.G.Blk.l β)) + fun β => (-z) (AbcNumberFields.G.Blk.l β)) = 0 := by
      funext β I
      simp
    rw [h0, shear_zero_apply]
  · have he : (fun β : Blk dep => K.val ((z' + z) (AbcNumberFields.G.Blk.l β))) =
        fun β => K.val (z' (AbcNumberFields.G.Blk.l β)) + K.val (z (AbcNumberFields.G.Blk.l β)) := by
      funext β
      rw [Pi.add_apply, val_add]
    rw [frame_eq_shear_rows, frame_eq_shear_rows, he]
    exact pulls_shear K hk _ _
  · rw [frame_eq_shear_rows]
    exact frameAt_shearO K hk _ P

end AbcNumberFields.DegreeFree.Layer.Bounded
