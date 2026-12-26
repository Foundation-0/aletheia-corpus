import Conjectures.ErdosHajnalLifts.Defs

/-!
# Restricting an iterated lift to the descendants of a sub-structure
-/

namespace EHLifts

/-- The map sending a vertex of the lift tree over `V0'` into the lift tree over `V0`. -/
def resMap {V0' V0 : Type} (e : V0' → V0) : ∀ n, Vt V0' n → Vt V0 n
  | 0 => e
  | n + 1 => Option.map (fun p => (resMap e n p.1, p.2))

theorem resMap_injective {V0' V0 : Type} {e : V0' → V0} (he : Function.Injective e) :
    ∀ n, Function.Injective (resMap e n)
  | 0 => he
  | n + 1 => by
    intro x y hxy
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y => exact absurd hxy (by simp [resMap])
    | some x =>
      cases y with
      | none => exact absurd hxy (by simp [resMap])
      | some y =>
        have h := Option.some.inj hxy
        have h1 : resMap e n x.1 = resMap e n y.1 := (Prod.ext_iff.mp h).1
        have h2 : x.2 = y.2 := (Prod.ext_iff.mp h).2
        have := resMap_injective he n h1
        simp [Prod.ext_iff, this, h2]

theorem IsRelaxedLift.comap {V V' : Type} {G : SimpleGraph V} {G' : SimpleGraph (Option (V × Bool))}
    (h : IsRelaxedLift G G') (f : V' → V) (hf : Function.Injective f) :
    IsRelaxedLift (G.comap f)
      (G'.comap (Option.map (fun p : V' × Bool => (f p.1, p.2)))) := by
  refine ⟨fun x => h.1 (f x), fun x => h.2.1 (f x), ?_⟩
  intro x y hxy c
  exact h.2.2 (f x) (f y) (fun e => hxy (hf e)) c

theorem IsLift.comap {V V' : Type} {G : SimpleGraph V} {G' : SimpleGraph (Option (V × Bool))}
    (h : IsLift G G') (f : V' → V) (hf : Function.Injective f) :
    IsLift (G.comap f)
      (G'.comap (Option.map (fun p : V' × Bool => (f p.1, p.2)))) :=
  ⟨h.1.comap f hf, fun x y hxy => h.2 (f x) (f y) hxy⟩


/-- Transfer a bound proved for a fixed base graph `G0'` to every sequence whose starting graph
contains `G0'` as an induced subgraph. -/
theorem transfer
    (L : ∀ {V : Type}, SimpleGraph V → SimpleGraph (Option (V × Bool)) → Prop)
    (hLc : ∀ {V V' : Type} (G : SimpleGraph V) (G' : SimpleGraph (Option (V × Bool)))
      (f : V' → V), Function.Injective f → L G G' →
        L (G.comap f) (G'.comap (Option.map (fun p : V' × Bool => (f p.1, p.2)))))
    {V0' V0 W : Type} (G0' : SimpleGraph V0') (H : SimpleGraph W) (N : ℕ)
    (hN : ∀ G' : ∀ n, SimpleGraph (Vt V0' n), G' 0 = G0' →
      (∀ n, n < N → L (G' n) (G' (n + 1))) → ContainsInduced (G' N) H)
    (G : ∀ n, SimpleGraph (Vt V0 n)) (e : G0' ↪g G 0)
    (hG : ∀ n, n < N → L (G n) (G (n + 1))) : ContainsInduced (G N) H := by
  have hinj := resMap_injective (e := e) e.injective
  obtain ⟨T⟩ := hN (fun n => (G n).comap (resMap e n))
    (by
      ext a b
      exact e.map_rel_iff)
    (fun n hn => hLc _ _ (resMap e n) (hinj n) (hG n hn))
  exact ⟨T.trans (SimpleGraph.Embedding.comap ⟨resMap e N, hinj N⟩ (G N))⟩

end EHLifts
