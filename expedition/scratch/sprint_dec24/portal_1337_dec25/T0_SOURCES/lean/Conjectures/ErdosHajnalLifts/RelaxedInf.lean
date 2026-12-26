import Conjectures.ErdosHajnalLifts.Relaxed

/-!
# Relaxed lifts: every infinite sequence eventually contains `H`
-/

namespace EHLifts

open Finset Classical

/-- The graph `H - v` on the vertices different from `v`. -/
def delV {W : Type} (H : SimpleGraph W) (v : W) : SimpleGraph {w // w ≠ v} :=
  H.comap Subtype.val

variable {V0 : Type}

/-- Case 2: a stable copy of `F = H - v` gives an induced copy of `H` at the next level. -/
theorem case_two {W : Type} (H : SimpleGraph W) (v : W) {ι : Type} (Q : SimpleGraph ι)
    (G : ∀ n, SimpleGraph (Vt V0 n)) (hG : ∀ n, IsRelaxedLift (G n) (G (n + 1)))
    (Tm : Tup V0 ι) (hTinj : Function.Injective Tm.2) (hind : ∀ i j, bit G Tm i j ↔ Q.Adj i j)
    (e : delV H v ↪g Q) (he : ∀ a b, a ≠ b → FixedPair G (Tm.2 (e a)) (Tm.2 (e b))) :
    ContainsInduced (G (Tm.1 + 1)) H := by
  let g : W → Vt V0 (Tm.1 + 1) := fun w =>
    if h : w = v then none else some (Tm.2 (e ⟨w, h⟩), decide (H.Adj v w))
  have hg_v : g v = none := by simp [g]
  have hg_ne : ∀ (w : W) (h : w ≠ v), g w = some (Tm.2 (e ⟨w, h⟩), decide (H.Adj v w)) := by
    intro w h; simp [g, h]
  have hrel := hG Tm.1
  refine ⟨⟨⟨g, ?_⟩, ?_⟩⟩
  · intro a b hab
    by_cases ha : a = v <;> by_cases hb : b = v
    · rw [ha, hb]
    · exfalso
      rw [ha, hg_v, hg_ne b hb] at hab
      cases hab
    · exfalso
      rw [hb, hg_v, hg_ne a ha] at hab
      cases hab
    · rw [hg_ne a ha, hg_ne b hb] at hab
      have h1 := Option.some.inj hab
      have h2 : Tm.2 (e ⟨a, ha⟩) = Tm.2 (e ⟨b, hb⟩) := (Prod.ext_iff.mp h1).1
      have := e.injective (hTinj h2)
      exact congrArg Subtype.val this
  · intro a b
    show (G (Tm.1 + 1)).Adj (g a) (g b) ↔ H.Adj a b
    by_cases ha : a = v <;> by_cases hb : b = v
    · subst ha; subst hb
      exact ⟨fun h => absurd h ((G _).loopless.irrefl _), fun h => absurd h (H.loopless.irrefl _)⟩
    · subst ha
      rw [hg_v, hg_ne b hb]
      by_cases hvb : H.Adj a b
      · rw [decide_eq_true hvb]
        exact ⟨fun _ => hvb, fun _ => hrel.1 _⟩
      · rw [decide_eq_false hvb]
        exact ⟨fun h => absurd h (hrel.2.1 _), fun h => absurd h hvb⟩
    · subst hb
      rw [hg_v, hg_ne a ha, (G _).adj_comm]
      by_cases hvb : H.Adj b a
      · rw [decide_eq_true hvb]
        exact ⟨fun _ => hvb.symm, fun _ => hrel.1 _⟩
      · rw [decide_eq_false hvb]
        exact ⟨fun h => absurd h (hrel.2.1 _), fun h => absurd h.symm hvb⟩
    · by_cases hab : a = b
      · subst hab
        exact ⟨fun h => absurd h ((G _).loopless.irrefl _), fun h => absurd h (H.loopless.irrefl _)⟩
      · rw [hg_ne a ha, hg_ne b hb]
        have hfix := he ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hab (congrArg Subtype.val h))
        have hstep : Desc (⟨Tm.1, pr (Tm.2 (e ⟨a, ha⟩)) (Tm.2 (e ⟨b, hb⟩))⟩ : Tup V0 Bool)
            ⟨Tm.1 + 1, pr (some (Tm.2 (e ⟨a, ha⟩), decide (H.Adj v a)))
              (some (Tm.2 (e ⟨b, hb⟩), decide (H.Adj v b)))⟩ := by
          have := DStep.mk (V0 := V0) Tm.1 (pr (Tm.2 (e ⟨a, ha⟩)) (Tm.2 (e ⟨b, hb⟩)))
            (fun bb => cond bb (decide (H.Adj v b)) (decide (H.Adj v a)))
          refine Relation.ReflTransGen.single ?_
          convert this using 2
          funext bb; cases bb <;> rfl
        have h1 := hfix _ hstep
        rw [show (G (Tm.1 + 1)).Adj (some (Tm.2 (e ⟨a, ha⟩), decide (H.Adj v a)))
          (some (Tm.2 (e ⟨b, hb⟩), decide (H.Adj v b))) ↔ _ from h1]
        have h2 := hind (e ⟨a, ha⟩) (e ⟨b, hb⟩)
        rw [e.map_rel_iff] at h2
        exact h2


/-- Along an infinite sequence of relaxed lifts starting at a graph containing the power `Q`
produced by `power_claim`, an induced copy of `H` appears. -/
theorem relaxed_inf {W : Type} [Fintype W] (H : SimpleGraph W) (v : W) (m : ℕ)
    (hm : ∀ R : SimpleGraph (PwV {w // w ≠ v} m),
      (∃ s : Finset (PwV {w // w ≠ v} m), R.IsNClique (Fintype.card W) s) ∨
      ∃ e : delV H v ↪g lexPow (delV H v) m, ∀ a b, a ≠ b → ¬ R.Adj (e a) (e b))
    (G : ∀ n, SimpleGraph (Vt V0 n)) (hG : ∀ n, IsRelaxedLift (G n) (G (n + 1)))
    (e0 : lexPow (delV H v) m ↪g G 0) : ∃ n, ContainsInduced (G n) H := by
  obtain ⟨Tm, hd, hind, hmax⟩ := exists_max_tuple G (lexPow (delV H v) m) e0
    (fun i j => e0.map_rel_iff)
  have hTinj : Function.Injective Tm.2 := Desc.inj hd e0.injective
  let R : SimpleGraph (PwV {w // w ≠ v} m) :=
    SimpleGraph.fromRel (fun i j => ¬ FixedPair G (Tm.2 i) (Tm.2 j))
  have hR : ∀ i j, R.Adj i j ↔ i ≠ j ∧ ¬ FixedPair G (Tm.2 i) (Tm.2 j) := by
    intro i j
    simp only [R, SimpleGraph.fromRel_adj]
    refine and_congr_right fun _ => ⟨?_, Or.inl⟩
    rintro (h | h)
    · exact h
    · exact fun hf => h (FixedPair.symm G hf)
  rcases hm R with ⟨s, hs⟩ | ⟨e, he⟩
  · have hcard : Fintype.card W = Fintype.card s := by
      rw [Fintype.card_coe, hs.card_eq]
    let eqv : W ≃ s := Fintype.equivOfCardEq hcard
    let K : W → PwV {w // w ≠ v} m := fun a => (eqv a).1
    have hK : Function.Injective K := fun a b h =>
      eqv.injective (Subtype.ext h)
    have hfl : ∀ a b, a ≠ b → ¬ FixedPair G (Tm.2 (K a)) (Tm.2 (K b)) := by
      intro a b hab
      have := hs.isClique (eqv a).2 (eqv b).2 (fun h => hab (hK h))
      exact ((hR _ _).mp this).2
    obtain ⟨T, hT, hTb⟩ := process hG (lexPow (delV H v) m) e0 e0.injective Tm hd hind hmax H K hK hfl
    have hTi : Function.Injective T.2 := Desc.inj hT hTinj
    exact ⟨T.1, ⟨⟨⟨fun a => T.2 (K a), fun a b h => hK (hTi h)⟩, fun {a b} => hTb a b⟩⟩⟩
  · refine ⟨Tm.1 + 1, case_two H v (lexPow (delV H v) m) G hG Tm hTinj hind e ?_⟩
    intro a b hab
    by_contra hnf
    exact he a b hab ((hR _ _).mpr ⟨fun h => hab (e.injective h), hnf⟩)

end EHLifts
