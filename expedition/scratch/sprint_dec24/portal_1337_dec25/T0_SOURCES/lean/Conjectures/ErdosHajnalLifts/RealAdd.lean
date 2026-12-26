import Conjectures.ErdosHajnalLifts.RealErase

/-!
# Real play: adding a vertex
-/

namespace EHLifts

open Classical

variable {V0 : Type} {G : ∀ n, SimpleGraph (Vt V0 n)}

/-- Take `b` children on `S`, `z` children elsewhere, add the apex as the new coordinate `x`,
and stabilize. -/
theorem add_vertex (hG : ∀ n, IsLift (G n) (G (n + 1))) {V : Finset ℕ} {T : Tup V0 ℕ}
    (hs : Stbl G V T) (hi : Set.InjOn T.2 V) (S : Finset ℕ)
    (hSred : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Ad G T u v → Fx G T u v) {x : ℕ} (hx : x ∉ V) :
    ∃ T3 : Tup V0 ℕ, Stbl G (insert x V) T3 ∧ Set.InjOn T3.2 (insert x V : Finset ℕ) ∧
      (∀ u ∈ V, ∀ v ∈ V, u ≠ v →
        (Ad G T3 u v ↔ Ad G T u v) ∧ (Fx G T3 u v ↔ Fx G T u v)) ∧
      ∀ v ∈ V, (Ad G T3 x v ↔ v ∉ S) := by
  obtain ⟨n, t⟩ := T
  let cc : ℕ → Bool := fun i => decide (i ∉ S)
  let t' : ℕ → Vt V0 (n + 1) := fun i => some (t i, cc i)
  let t2 : ℕ → Vt V0 (n + 1) := Function.update t' x none
  let T1 : Tup V0 ℕ := ⟨n + 1, t'⟩
  let T2 : Tup V0 ℕ := ⟨n + 1, t2⟩
  have hd1 : Desc (⟨n, t⟩ : Tup V0 ℕ) T1 :=
    Relation.ReflTransGen.single (DStep.mk n t cc)
  have hup : ∀ i, i ≠ x → t2 i = t' i := fun i hi' => Function.update_of_ne hi' _ _
  have hxn : ∀ i ∈ V, i ≠ x := fun i hi' e => hx (e ▸ hi')
  have hi2 : Set.InjOn t2 (insert x V : Finset ℕ) := by
    intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_insert] at hp hq
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · rfl
    · rw [hup q (hxn q hq)] at hpq
      simp [t2, t'] at hpq
    · rw [hup p (hxn p hp)] at hpq
      simp [t2, t'] at hpq
    · rw [hup p (hxn p hp), hup q (hxn q hq)] at hpq
      have : t p = t q := (Prod.ext_iff.mp (Option.some.inj hpq)).1
      exact hi hp hq this
  -- adjacency among old vertices
  have hAd' : ∀ u ∈ V, ∀ v ∈ V, u ≠ v →
      ((G (n + 1)).Adj (t' u) (t' v) ↔ (G n).Adj (t u) (t v)) := by
    intro u hu v hv huv
    have hne : t u ≠ t v := fun e => huv (hi hu hv e)
    by_cases hz : cc u = true ∨ cc v = true
    · exact relaxed_adj_z (hG n).1 hne hz
    · have h1 : cc u = false := Bool.eq_false_iff.mpr (fun h => hz (Or.inl h))
      have h2 : cc v = false := Bool.eq_false_iff.mpr (fun h => hz (Or.inr h))
      have hu' : u ∈ S := by
        by_contra h
        simp [cc, h] at h1
      have hv' : v ∈ S := by
        by_contra h
        simp [cc, h] at h2
      constructor
      · intro h
        change (G (n + 1)).Adj (some (t u, cc u)) (some (t v, cc v)) at h
        rw [h1, h2] at h
        exact (hG n).2 _ _ h
      · intro h
        have hfix : FixedPair G (t u) (t v) := hSred u hu' v hv' huv h
        have := hfix ⟨n + 1, fun b => some (pr (t u) (t v) b, false)⟩
          (Relation.ReflTransGen.single (DStep.mk n (pr (t u) (t v)) (fun _ => false)))
        have h3 := this.mpr h
        change (G (n + 1)).Adj (some (t u, cc u)) (some (t v, cc v))
        rw [h1, h2]
        exact h3
  -- the apex
  have hApex : ∀ v ∈ V, ((G (n + 1)).Adj none (t' v) ↔ v ∉ S) := by
    intro v _
    by_cases hv : v ∈ S
    · have h1 : cc v = false := by simp [cc, hv]
      change (G (n + 1)).Adj none (some (t v, cc v)) ↔ _
      rw [h1]
      exact ⟨fun h => absurd h ((hG n).1.2.1 _), fun h => absurd hv h⟩
    · have h1 : cc v = true := by simp [cc, hv]
      change (G (n + 1)).Adj none (some (t v, cc v)) ↔ _
      rw [h1]
      exact ⟨fun _ => hv, fun _ => (hG n).1.1 _⟩
  -- stability of old pairs at T2
  have hs2 : Stbl G V T2 := by
    intro u hu v hv huv T'' hd'' hA hF
    obtain ⟨s'', hdq, hag⟩ := Desc.agree (x := x) (t := t2) (s := t') (fun i hi' => hup i hi') hd''
    have hu1 := hxn u hu
    have hv1 := hxn v hv
    have hA' : Ad G (⟨T''.1, s''⟩ : Tup V0 ℕ) u v := by
      change (G T''.1).Adj (s'' u) (s'' v)
      rw [← hag u hu1, ← hag v hv1]; exact hA
    have hF' : Fx G (⟨T''.1, s''⟩ : Tup V0 ℕ) u v := by
      change FixedPair G (s'' u) (s'' v)
      rw [← hag u hu1, ← hag v hv1]; exact hF
    have := hs u hu v hv huv _ (Relation.ReflTransGen.trans hd1 hdq) hA' hF'
    have h2 := FixedPair.mono G hd1 (i := u) (j := v) this
    change FixedPair G (t2 u) (t2 v)
    rw [hup u hu1, hup v hv1]; exact h2
  have hiV : Set.InjOn T2.2 V := fun p hp q hq e => hi2 (Finset.mem_insert_of_mem hp)
    (Finset.mem_insert_of_mem hq) e
  have hAdd : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → (Ad G T2 u v ↔ Ad G (⟨n, t⟩ : Tup V0 ℕ) u v) := by
    intro u hu v hv huv
    change (G (n + 1)).Adj (t2 u) (t2 v) ↔ _
    rw [hup u (hxn u hu), hup v (hxn v hv)]
    exact hAd' u hu v hv huv
  obtain ⟨T3, hd23, hpres, hst3⟩ := exists_stable hG (insert x V) T2 hi2
  have hi3 : Set.InjOn T3.2 (insert x V : Finset ℕ) := Desc.injOn hd23 hi2
  refine ⟨T3, hst3, hi3, ?_, ?_⟩
  · intro u hu v hv huv
    have hne2 : T2.2 u ≠ T2.2 v := fun e => huv (hiV hu hv e)
    have hA3 : Ad G T3 u v ↔ Ad G (⟨n, t⟩ : Tup V0 ℕ) u v := by
      constructor
      · intro h
        exact (hAdd u hu v hv huv).mp (adj_down hG hd23 hne2 h)
      · intro h
        exact hpres u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv)
          ((hAdd u hu v hv huv).mpr h)
    refine ⟨hA3, ?_⟩
    have e1 : Fx G T3 u v ↔ Fx G T2 u v :=
      fixed_iff hG hs2 hiV hd23 hu hv huv ((hA3.trans (hAdd u hu v hv huv).symm))
    have e2 : Fx G T1 u v ↔ Fx G (⟨n, t⟩ : Tup V0 ℕ) u v :=
      fixed_iff hG hs hi hd1 hu hv huv (by
        change (G (n + 1)).Adj (t' u) (t' v) ↔ _
        exact hAd' u hu v hv huv)
    have e3 : Fx G T2 u v ↔ Fx G T1 u v := by
      change FixedPair G (t2 u) (t2 v) ↔ FixedPair G (t' u) (t' v)
      rw [hup u (hxn u hu), hup v (hxn v hv)]
    exact e1.trans (e3.trans e2)
  · intro v hv
    have hxv : T2.2 x ≠ T2.2 v := fun e =>
      hxn v hv (hi2 (Finset.mem_insert_of_mem hv) (Finset.mem_insert_self _ _) e.symm)
    have hA2 : Ad G T2 x v ↔ v ∉ S := by
      change (G (n + 1)).Adj (t2 x) (t2 v) ↔ _
      rw [hup v (hxn v hv), show t2 x = none from Function.update_self _ _ _]
      exact hApex v hv
    constructor
    · intro h
      exact hA2.mp (adj_down hG hd23 hxv h)
    · intro h
      exact hpres x (Finset.mem_insert_self _ _) v (Finset.mem_insert_of_mem hv) (hA2.mpr h)

end EHLifts
