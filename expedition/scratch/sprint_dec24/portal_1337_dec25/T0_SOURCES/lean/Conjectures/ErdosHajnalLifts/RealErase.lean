import Conjectures.ErdosHajnalLifts.RealStable

/-!
# Real play: erasing edges
-/

namespace EHLifts

open Classical

variable {V0 : Type} {G : ∀ n, SimpleGraph (Vt V0 n)}

/-- Erase a single non-red pair, leaving all other adjacencies unchanged. -/
theorem erase_one (hG : ∀ n, IsLift (G n) (G (n + 1))) {V : Finset ℕ} {T : Tup V0 ℕ}
    (hi : Set.InjOn T.2 V) {u v : ℕ}
    (hnr : ¬ (Ad G T u v ∧ Fx G T u v)) :
    ∃ T' : Tup V0 ℕ, Desc T T' ∧ ¬ Ad G T' u v ∧ ∀ p ∈ V, ∀ q ∈ V, p ≠ q →
      ¬ ((p = u ∧ q = v) ∨ (p = v ∧ q = u)) → (Ad G T' p q ↔ Ad G T p q) := by
  by_cases hA : Ad G T u v
  · have huv : u ≠ v := fun e => by subst e; exact (G _).loopless.irrefl _ hA
    have hnf : ¬ FixedPair G (T.2 u) (T.2 v) := fun hf => hnr ⟨hA, hf⟩
    unfold FixedPair at hnf
    obtain ⟨U, hU'⟩ := not_forall.mp hnf
    obtain ⟨hU, hUne⟩ := not_imp.mp hU'
    have hnU : ¬ (G U.1).Adj (U.2 false) (U.2 true) := fun h => hUne ⟨fun _ => hA, fun _ => h⟩
    let f : Bool → ℕ := fun b => cond b v u
    have hf : Function.Injective f := by
      intro a b hab
      cases a <;> cases b <;> simp_all [f]
    have hcf : T.2 ∘ f = pr (T.2 u) (T.2 v) := by
      funext b; cases b <;> rfl
    have hU2 : Desc (⟨T.1, T.2 ∘ f⟩ : Tup V0 Bool) U := by rw [hcf]; exact hU
    obtain ⟨t', hdesc, hcomp, hadj⟩ := Desc.extendOn (fun n => (hG n).1) V f hf T.2 hi hU2
    have hti : t' u = U.2 false := congrFun hcomp false
    have htj : t' v = U.2 true := congrFun hcomp true
    refine ⟨⟨U.1, t'⟩, hdesc, ?_, ?_⟩
    · show ¬ (G U.1).Adj (t' u) (t' v)
      rw [hti, htj]; exact hnU
    · intro p hp q hq hpq hexcl
      have hr : p ∉ Set.range f ∨ q ∉ Set.range f := by
        by_contra hcon
        push Not at hcon
        obtain ⟨⟨a, ha⟩, ⟨b, hb'⟩⟩ := hcon
        apply hexcl
        cases a <;> cases b
        · exact absurd (ha.symm.trans hb') hpq
        · exact Or.inl ⟨ha.symm, hb'.symm⟩
        · exact Or.inr ⟨ha.symm, hb'.symm⟩
        · exact absurd (ha.symm.trans hb') hpq
      exact hadj p hp q hq hpq hr
  · exact ⟨T, Relation.ReflTransGen.refl, hA, fun _ _ _ _ _ _ => Iff.rfl⟩

/-- Erase a finite set of non-red pairs. -/
theorem erase_set (hG : ∀ n, IsLift (G n) (G (n + 1))) {V : Finset ℕ} (P : Finset (ℕ × ℕ)) :
    ∀ {T : Tup V0 ℕ}, Stbl G V T → Set.InjOn T.2 V →
    (∀ e ∈ P, e.1 ∈ V ∧ e.2 ∈ V ∧ ¬ (Ad G T e.1 e.2 ∧ Fx G T e.1 e.2)) →
    ∃ T' : Tup V0 ℕ, Desc T T' ∧ ∀ p ∈ V, ∀ q ∈ V, p ≠ q →
      (((p, q) ∈ P ∨ (q, p) ∈ P) → ¬ Ad G T' p q) ∧
      (¬ ((p, q) ∈ P ∨ (q, p) ∈ P) → (Ad G T' p q ↔ Ad G T p q)) := by
  induction P using Finset.induction_on with
  | empty =>
    intro T _ _ _
    exact ⟨T, Relation.ReflTransGen.refl, fun p _ q _ _ => ⟨fun h => by simp at h,
      fun _ => Iff.rfl⟩⟩
  | insert e P he ih =>
    intro T hs hi hP
    obtain ⟨T1, hd1, hP1⟩ := ih hs hi (fun e' he' => hP e' (Finset.mem_insert_of_mem he'))
    have hs1 : Stbl G V T1 := hs.desc hd1
    have hi1 : Set.InjOn T1.2 V := Desc.injOn hd1 hi
    obtain ⟨heV1, heV2, hnr⟩ := hP e (Finset.mem_insert_self _ _)
    have hnr1 : ¬ (Ad G T1 e.1 e.2 ∧ Fx G T1 e.1 e.2) := by
      by_cases hee : e.1 = e.2
      · rintro ⟨h, _⟩
        rw [hee] at h
        exact (G _).loopless.irrefl _ h
      · exact not_red_desc hG hs hi hd1 heV1 heV2 hee hnr
    obtain ⟨T2, hd2, hna, hoth⟩ := erase_one hG hi1 hnr1
    refine ⟨T2, Relation.ReflTransGen.trans hd1 hd2, fun p hp q hq hpq => ⟨fun hmem => ?_, fun hmem => ?_⟩⟩
    · by_contra hA
      have hA1 : Ad G T1 p q := adj_down hG hd2 (fun e => hpq (hi1 hp hq e)) hA
      rcases hmem with h | h
      · rcases Finset.mem_insert.mp h with h | h
        · rw [← h] at hna; exact hna hA
        · exact (hP1 p hp q hq hpq).1 (Or.inl h) hA1
      · rcases Finset.mem_insert.mp h with h | h
        · rw [← h] at hna; exact hna hA.symm
        · exact (hP1 p hp q hq hpq).1 (Or.inr h) hA1
    · have hn1 : ¬ ((p, q) ∈ P ∨ (q, p) ∈ P) := fun h => hmem (by
        rcases h with h | h
        · exact Or.inl (Finset.mem_insert_of_mem h)
        · exact Or.inr (Finset.mem_insert_of_mem h))
      have hn2 : ¬ ((p = e.1 ∧ q = e.2) ∨ (p = e.2 ∧ q = e.1)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hmem (Or.inl (Finset.mem_insert.mpr (Or.inl (Prod.ext h1 h2))))
        · exact hmem (Or.inr (Finset.mem_insert.mpr (Or.inl (Prod.ext h2 h1))))
      exact (hoth p hp q hq hpq hn2).trans ((hP1 p hp q hq hpq).2 hn1)

end EHLifts
