module

public import AbcConjecture.Foundations.HadamardValuedLattices.RelativeLength

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AbcFoundations.GenericModule

variable {R : Type} [CommRing R] {M : PP.{0} R}

structure Exact (l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ) : Prop where
  mono : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → l A ≤ l B
  rank_nullity : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    l A = l (A ⊓ PP.Sub.comap t ⊥) + l (A.map t)

namespace Exact
variable {l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ} (h : Exact l) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem bot : l (⊥ : M.Sub ι) = 0 := by
  have := h.rank_nullity (0 : Matrix ι ι R) ⊥
  rw [bot_inf_eq, PP.Sub.map_bot] at this
  linarith

theorem map_of_injOn (t : Matrix κ ι R) (A : M.Sub ι) (hA : ∀ x ∈ A.1, act M.W t x = 0 → x = 0) :
    l (A.map t) = l A := by
  have : A ⊓ PP.Sub.comap t ⊥ = ⊥ := bot_unique fun x hx => hA x hx.1 hx.2
  rw [h.rank_nullity t A, this, h.bot, zero_add]

theorem eq_of_inl (X : M.Sub (ι ⊕ κ)) (A : M.Sub ι) (hX : ∀ x ∈ X.1, x ∘ Sum.inl = 0 → x ∘ Sum.inr = 0)
    (hA : ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ Sum.inl = y) : l X = l A := by
  rw [← h.map_of_injOn (sel R Sum.inl) X fun x hx e => ?_]
  · exact congrArg l (PP.Sub.ext fun y => PP.Sub.mem_map_selection_iff.trans (hA y).symm)
  · rw [act_sel_apply_eq_comp] at e
    funext k
    cases k with
    | inl i => exact congrFun e i
    | inr k => exact congrFun (hX x hx e) k

theorem oplus (A : M.Sub ι) (B : M.Sub κ) : l (A.oplus B) = l A + l B := by
  have hker : ∀ x : ι ⊕ κ → M.W, x ∈ (PP.Sub.comap (sel R Sum.inr) (⊥ : M.Sub κ)).1 ↔ x ∘ Sum.inr = 0 :=
    fun x => PP.Sub.mem_comap_selection_iff
  rw [h.rank_nullity (sel R Sum.inr) (A.oplus B)]
  congr 1
  · refine h.eq_of_inl _ A (fun x hx _ => (hker x).1 hx.2) fun y => ⟨fun hy => ?_, ?_⟩
    · exact ⟨Sum.elim y 0, ⟨⟨hy, B.1.zero_mem⟩, (hker _).2 rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx.1.1
  · refine congrArg l (PP.Sub.ext fun y => PP.Sub.mem_map_selection_iff.trans ⟨?_, fun hy => ?_⟩)
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · exact ⟨Sum.elim 0 y, ⟨A.1.zero_mem, hy⟩, rfl⟩

theorem map_sup (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    l (A.map t ⊔ B) + l (A ⊓ B.comap t) = l A + l B := by
  classical
  have hact : ∀ x : ι ⊕ κ → M.W, act M.W (Matrix.fromCols t 1) x = act M.W t (x ∘ Sum.inl) + x ∘ Sum.inr :=
    fun x => by rw [act_fromCols, act_one]; rfl
  rw [← h.oplus A B, h.rank_nullity (Matrix.fromCols t 1) (A.oplus B), add_comm]
  congr 1
  · refine (h.eq_of_inl _ _ (fun x hx e => ?_) fun y => ⟨fun hy => ?_, ?_⟩).symm
    · have : act M.W (Matrix.fromCols t 1) x = 0 := hx.2
      rwa [hact, e, map_zero, zero_add] at this
    · exact ⟨Sum.elim y (-act M.W t y), ⟨⟨hy.1, B.1.neg_mem hy.2⟩, (hact _).trans (add_neg_cancel _)⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have e : act M.W t (x ∘ Sum.inl) + x ∘ Sum.inr = 0 := (hact x).symm.trans hx.2
      refine ⟨hx.1.1, PP.Sub.mem_comap.2 ?_⟩
      rw [eq_neg_of_add_eq_zero_left e]
      exact B.1.neg_mem hx.1.2
  · refine congrArg l (PP.Sub.ext fun y => Submodule.mem_sup.trans ⟨?_, ?_⟩)
    · rintro ⟨_, ⟨u, hu, rfl⟩, v, hv, rfl⟩
      exact ⟨Sum.elim u v, ⟨hu, hv⟩, hact _⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨_, hx.1, rfl⟩, _, hx.2, (hact x).symm⟩

theorem isPreLen : IsPreLen M fun A B => ENNReal.ofReal (l A - l (A ⊓ B)) where
  rel_of_le e := by simp only [inf_eq_left.2 e, sub_self, ENNReal.ofReal_zero]
  rel_inf A B := by simp only [inf_left_idem]
  rel_add hCB hBA := by
    simp only [inf_eq_right.2 hCB, inf_eq_right.2 hBA, inf_eq_right.2 (hCB.trans hBA)]
    rw [← ENNReal.ofReal_add (sub_nonneg.2 (h.mono hBA)) (sub_nonneg.2 (h.mono hCB)), sub_add_sub_cancel]
  rel_map t A B := by
    simp only [inf_eq_right.2 (le_sup_right : B ≤ A.map t ⊔ B)]
    congr 1
    linarith [h.map_sup t A B]

end Exact
end AbcFoundations.GenericModule
