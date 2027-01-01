import Coding.Cover

namespace VerificationMaster.Coding
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Classical
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000

open Search.Code.Listing

theorem fibers (m : ModelsZF D) (t : Theta D K) (hx : X ∈ D) (w : Selection D X)
    {f : Z → Z} (h : Fn D f) (u : ∀ x ∈ X, f x ∈ K)
    (p : ∀ i ∈ K, ¬ Emb D K (X.sep fun x => f x = i)) : Emb D X K := by
  let A (x : Z) := X.sep fun y => f y = f x
  let b (x : Z) := Boundary.position D K w.graph (A x) x
  have e (x : Z) (a : x ∈ X) : A x ∈ D := by
    have k := m.trans _ hx a
    apply Rel.sep m hx
    model
  have test (x : Z) (a : x ∈ X) : b x ∈ K ∧ Listing.Index D (A x) w.graph (b x) x :=
    short_fiber m (e x a) (restricted w sep_subset) t.2.1 (p _ (u _ a)) (mem_sep.mpr ⟨a,rfl⟩)
  have fn : Fn D (fun x => pair (f x) (b x)) := by
    have k := t.1
    have g := w.member
    unfold b Boundary.position Listing.Index Listing.Portion Listing.OrdinalTest Listing.Unused A
    zf
  obtain ⟨G,hG,r,s⟩ := Propagation.pairing m t.1 t.2.1 (infinite m t)
  have l (x : Z) (a : x ∈ X) : pair (f x) (b x) ∈ prod K K :=
    pair_mem_prod.mpr ⟨u x a,(test x a).1⟩
  apply emb_of_fn m hx (q := fun x => ev G (pair (f x) (b x))) (by model)
    (fun _ a => r _ (l _ a))
  intro x a y c d
  obtain ⟨j,k⟩ := pair_inj.mp (s _ (l _ a) _ (l _ c) d)
  have v : A x = A y := by unfold A; rw [j]
  have q := (test x a).2
  rw [v,k] at q
  exact Listing.value_unique (restricted w (A := A y) sep_subset) q (test y c).2

/-- In a transitive ZF model satisfying AD, an internally wellorderable family
of subsets of Cantor space injects internally into Θ. No regularity of Θ or
determinacy hypothesis on a larger alphabet is needed. -/
theorem bound (m : ModelsZF D) (a : Boundary.AD D) (t : Boundary.Theta D K) (hx : X ∈ D)
    (s : X ⊆ powers D (Cantor D)) (w : Boundary.Wellorderable D X) : Boundary.Emb D X K := by
  obtain ⟨r⟩ := selector m hx w
  by_cases e : Emb D K X
  · obtain ⟨F,hf,inj⟩ := e
    apply fibers m t hx r (reference m t.1 hf)
      (fun x h => (covers m a t s hf inj h).1)
    rintro i l ⟨G,hg,h⟩
    apply no_cover m t hg h (fixed m (m.trans _ hx (inj.1 _ l)))
    intro j b
    obtain ⟨q,k⟩ := mem_sep.mp (h.1 _ b)
    have u := (covers m a t s hf inj q).2
    rwa [k] at u
  exact labels m t hx r e

end
end VerificationMaster.Coding
