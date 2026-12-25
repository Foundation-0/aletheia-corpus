import Conjectures.ErdosHajnalLifts.RealBasic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat

/-!
# Real play: replaying descents and stabilization
-/

namespace EHLifts

open Classical

variable {V0 : Type} {G : ∀ n, SimpleGraph (Vt V0 n)}

/-- Replaying a descent of the pair `f false, f true`, while all other coordinates take `z`
children. -/
theorem Desc.extendOn (hG : ∀ n, IsRelaxedLift (G n) (G (n + 1))) (V : Finset ℕ)
    (f : Bool → ℕ) (hf : Function.Injective f) {n : ℕ} (t : ℕ → Vt V0 n)
    (ht : Set.InjOn t V) {U : Tup V0 Bool} (h : Desc (⟨n, t ∘ f⟩ : Tup V0 Bool) U) :
    ∃ t' : ℕ → Vt V0 U.1, Desc (⟨n, t⟩ : Tup V0 ℕ) ⟨U.1, t'⟩ ∧ t' ∘ f = U.2 ∧
      ∀ p ∈ V, ∀ q ∈ V, p ≠ q → (p ∉ Set.range f ∨ q ∉ Set.range f) →
        ((G U.1).Adj (t' p) (t' q) ↔ (G n).Adj (t p) (t q)) := by
  induction h with
  | refl =>
    exact ⟨t, Relation.ReflTransGen.refl, rfl, fun _ _ _ _ _ _ => Iff.rfl⟩
  | @tail b c hd hs ih =>
    obtain ⟨m, u⟩ := b
    obtain ⟨t', hdesc, hcomp, hadj⟩ := ih
    cases hs with
    | mk _ _ cc =>
      let c' : ℕ → Bool := Function.extend f cc (fun _ => true)
      have hc' : ∀ k, c' (f k) = cc k := fun k => hf.extend_apply cc _ k
      have hc'z : ∀ p, p ∉ Set.range f → c' p = true := by
        intro p hp
        simp only [c']
        rw [Function.extend_apply' _ _ _ (fun ⟨b, hb⟩ => hp ⟨b, hb⟩)]
      have hinj : Set.InjOn t' V := Desc.injOn hdesc ht
      refine ⟨fun p => some (t' p, c' p), ?_, ?_, ?_⟩
      · exact Relation.ReflTransGen.tail hdesc (DStep.mk m t' c')
      · funext k
        show some (t' (f k), c' (f k)) = some (u k, cc k)
        rw [hc']
        have : t' (f k) = u k := congrFun hcomp k
        rw [this]
      · intro p hp q hq hpq hpr
        have hz : c' p = true ∨ c' q = true := by
          rcases hpr with h1 | h2
          · exact Or.inl (hc'z p h1)
          · exact Or.inr (hc'z q h2)
        have hne : t' p ≠ t' q := fun h => hpq (hinj hp hq h)
        rw [relaxed_adj_z (hG m) hne hz]
        exact hadj p hp q hq hpq hpr

/-- Agreeing tuples (off one coordinate) have agreeing descendants. -/
theorem Desc.agree {x : ℕ} {n : ℕ} {t s : ℕ → Vt V0 n} (hts : ∀ i, i ≠ x → t i = s i)
    {T'' : Tup V0 ℕ} (h : Desc (⟨n, t⟩ : Tup V0 ℕ) T'') :
    ∃ s'' : ℕ → Vt V0 T''.1, Desc (⟨n, s⟩ : Tup V0 ℕ) ⟨T''.1, s''⟩ ∧
      ∀ i, i ≠ x → T''.2 i = s'' i := by
  induction h with
  | refl => exact ⟨s, Relation.ReflTransGen.refl, hts⟩
  | @tail b c hd hs ih =>
    obtain ⟨m, u⟩ := b
    obtain ⟨s'', hd', hag⟩ := ih
    cases hs with
    | mk _ _ cc =>
      refine ⟨fun i => some (s'' i, cc i), Relation.ReflTransGen.tail hd' (DStep.mk m s'' cc), ?_⟩
      intro i hi
      show some (u i, cc i) = some (s'' i, cc i)
      rw [show u i = s'' i from hag i hi]

/-- Number of fixed pairs inside `V`. -/
noncomputable def cntV (G : ∀ n, SimpleGraph (Vt V0 n)) (V : Finset ℕ) (T : Tup V0 ℕ) : ℕ :=
  ((V ×ˢ V).filter (fun p : ℕ × ℕ => p.1 ≠ p.2 ∧ Fx G T p.1 p.2)).card

theorem claimA' (hG : ∀ n, IsRelaxedLift (G n) (G (n + 1))) (V : Finset ℕ) (T0 : Tup V0 ℕ)
    (ht0 : Set.InjOn T0.2 V) (Tm : Tup V0 ℕ) (hd : Desc T0 Tm)
    (hind : ∀ u ∈ V, ∀ v ∈ V, Ad G T0 u v → Ad G Tm u v)
    (hmax : ∀ T : Tup V0 ℕ, Desc T0 T → (∀ u ∈ V, ∀ v ∈ V, Ad G T0 u v → Ad G T u v) →
      cntV G V T ≤ cntV G V Tm)
    (i j : ℕ) (hi : i ∈ V) (hj : j ∈ V) (hij : i ≠ j) (hfl : ¬ Fx G Tm i j)
    (U : Tup V0 Bool) (hU : Desc (⟨Tm.1, pr (Tm.2 i) (Tm.2 j)⟩ : Tup V0 Bool) U)
    (hbit : (G U.1).Adj (U.2 false) (U.2 true)) :
    ¬ FixedPair G (U.2 false) (U.2 true) := by
  intro hfix
  let f : Bool → ℕ := fun b => cond b j i
  have hf : Function.Injective f := by
    intro a b hab
    cases a <;> cases b <;> simp_all [f]
  have hTm : Set.InjOn Tm.2 V := Desc.injOn hd ht0
  have hcf : Tm.2 ∘ f = pr (Tm.2 i) (Tm.2 j) := by
    funext b; cases b <;> rfl
  have hU' : Desc (⟨Tm.1, Tm.2 ∘ f⟩ : Tup V0 Bool) U := by rw [hcf]; exact hU
  obtain ⟨t', hdesc, hcomp, hadj⟩ := Desc.extendOn hG V f hf Tm.2 hTm hU'
  have hti : t' i = U.2 false := congrFun hcomp false
  have htj : t' j = U.2 true := congrFun hcomp true
  let T'' : Tup V0 ℕ := ⟨U.1, t'⟩
  have hT''d : Desc T0 T'' := Relation.ReflTransGen.trans hd hdesc
  have hT''ind : ∀ p ∈ V, ∀ q ∈ V, Ad G T0 p q → Ad G T'' p q := by
    intro p hp q hq hpq0
    have hpq : p ≠ q := fun e => by
      subst e; exact (G _).loopless.irrefl _ hpq0
    by_cases hb : (p = i ∨ p = j) ∧ (q = i ∨ q = j)
    · rcases hb with ⟨hp' | hp', hq' | hq'⟩
      · exact absurd (hp'.trans hq'.symm) hpq
      · subst hp'; subst hq'
        show (G U.1).Adj (t' p) (t' q)
        rw [hti, htj]; exact hbit
      · subst hp'; subst hq'
        show (G U.1).Adj (t' p) (t' q)
        rw [hti, htj, (G _).adj_comm]; exact hbit
      · exact absurd (hp'.trans hq'.symm) hpq
    · have hr : p ∉ Set.range f ∨ q ∉ Set.range f := by
        by_contra hcon
        push Not at hcon
        apply hb
        obtain ⟨⟨a, ha⟩, ⟨b, hb'⟩⟩ := hcon
        refine ⟨?_, ?_⟩
        · cases a
          · exact Or.inl ha.symm
          · exact Or.inr ha.symm
        · cases b
          · exact Or.inl hb'.symm
          · exact Or.inr hb'.symm
      exact (hadj p hp q hq hpq hr).mpr (hind p hp q hq hpq0)
  have hle := hmax T'' hT''d hT''ind
  have hlt : cntV G V Tm < cntV G V T'' := by
    unfold cntV
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨(i, j), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hi, hj⟩, hij, ?_⟩
        show FixedPair G (t' i) (t' j)
        rw [hti, htj]; exact hfix
      · simp only [Finset.mem_filter, Finset.mem_product, not_and]
        intro _ _; exact hfl
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨hp.1, hp.2.1, FixedPair.mono G hdesc hp.2.2⟩
  omega

/-- **Stabilization.** Every tuple has a descendant that preserves all its edges and is stable. -/
theorem exists_stable (hG : ∀ n, IsLift (G n) (G (n + 1))) (V : Finset ℕ) (T0 : Tup V0 ℕ)
    (hinj : Set.InjOn T0.2 V) :
    ∃ T : Tup V0 ℕ, Desc T0 T ∧ (∀ u ∈ V, ∀ v ∈ V, Ad G T0 u v → Ad G T u v) ∧ Stbl G V T := by
  let A : Set ℕ := {k | ∃ T : Tup V0 ℕ, Desc T0 T ∧
    (∀ u ∈ V, ∀ v ∈ V, Ad G T0 u v → Ad G T u v) ∧ cntV G V T = k}
  have hne : A.Nonempty := ⟨_, T0, Relation.ReflTransGen.refl, fun _ _ _ _ h => h, rfl⟩
  have hbdd : BddAbove A := by
    refine ⟨(V ×ˢ V).card, ?_⟩
    rintro k ⟨T, _, _, rfl⟩
    exact Finset.card_le_card (Finset.filter_subset _ _)
  obtain ⟨Tm, hd, hind, hc⟩ := Nat.sSup_mem hne hbdd
  have hmax : ∀ T : Tup V0 ℕ, Desc T0 T → (∀ u ∈ V, ∀ v ∈ V, Ad G T0 u v → Ad G T u v) →
      cntV G V T ≤ cntV G V Tm := by
    intro T hT hind'
    rw [hc]
    exact le_csSup hbdd ⟨T, hT, hind', rfl⟩
  refine ⟨Tm, hd, hind, ?_⟩
  intro u hu v hv huv T'' hd'' hadj hfix
  by_contra hnf
  exact claimA' (fun n => (hG n).1) V T0 hinj Tm hd hind hmax u v hu hv huv hnf
    ⟨T''.1, pr (T''.2 u) (T''.2 v)⟩ (Desc.pair hd'' u v) hadj hfix

end EHLifts
