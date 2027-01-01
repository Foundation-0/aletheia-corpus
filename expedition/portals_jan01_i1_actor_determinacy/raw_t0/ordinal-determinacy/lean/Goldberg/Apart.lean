import Goldberg.Streams

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}

def Away (T x y t n : Z) :=
  ¬ ∃ z ∈ T, Prefix x (left z) n ∧ Agree n y t (left (right z)) (right (right z))

theorem outside (c : Closed D omegaZ T) (i : x ∈ Cantor D) (j : y ∈ Cantor D)
    (v : t ∈ sequences D omegaZ) :
    ¬ SuslinSelect.At T x y t ↔ ∃ n ∈ omegaZ, Away T x y t n := by
  constructor
  · intro q
    by_contra! z
    apply q
    apply c.limit _ i _ j _ v
    intro n l
    obtain ⟨p,s,a,b⟩ := not_not.mp (z _ l)
    obtain ⟨x',e,r,g,rfl⟩ := mem_prod.mp (c.typed s)
    obtain ⟨y',u,v,d,rfl⟩ := mem_prod.mp g
    simp only [left_pair,right_pair] at a b
    exact ⟨_,e,_,u,_,d,s,a,b⟩
  rintro ⟨n,_,a⟩ z
  apply a
  exact ⟨_,z,by simp only [left_pair]; exact fun _ _ => Iff.rfl,
    by simp only [left_pair,right_pair]; exact fun _ _ => ⟨Iff.rfl,rfl⟩⟩

theorem away_test (m : ModelsZF D) (a : Positive D A₀) (p : T ∈ D)
    (u : ContinuousAt D A₀ f) (v : ContinuousAt D A₀ g) (b : StreamAt D A₀ h)
    (r : NaturalAt D A₀ k) : On D A₀ fun x => Away T (f x) (g x) (h x) (k x) := by
  have e := u.1
  have t := v.1
  have o := b.1
  have w := r.1
  apply local_test m a (by unfold Away Prefix Agree left right; model)
  intro x s i l z q
  have n := r.2.1 _ i l
  have u' := q.map fun _ j => And.intro j.1 j.2.1
  have f' := u.2.2 i l z u'
  have g' := v.2.2 i l z u'
  have h' := b.2.2 i l z u'
  have d := Soon.finite (p := fun j a => (j ∈ f (s a) ↔ j ∈ f x) ∧
    (j ∈ g (s a) ↔ j ∈ g x) ∧ ev (h (s a)) j = ev (h x) j) n (by
      intro j j'
      have y := (natural_bound m).ord.mem_trans j' n
      exact (f' _ y).both ((g' _ y).both (h' _ y)))
  obtain ⟨j,⟨_,_,w⟩,l',d'⟩ := (q.both ((r.2.2 i l z u').both d)).some
  rintro ⟨p,p',c,e⟩
  apply w
  rw [l']
  exact ⟨_,p',fun _ y => (d' _ y).1.trans (c _ y),fun _ y =>
    ⟨(d' _ y).2.1.trans (e _ y).1,(d' _ y).2.2.trans (e _ y).2⟩⟩

theorem not_at (m : ModelsZF D) (a : Positive D A₀) (c : Closed D omegaZ T)
    (u : ContinuousAt D A₀ f) (v : ContinuousAt D A₀ g) (b : StreamAt D A₀ h) :
    On D A₀ fun x => ¬ SuslinSelect.At T (f x) (g x) (h x) := by
  apply On.iff (some_number m (p₂ := fun x n => Away T (f x) (g x) (h x) n)
    (away_test m (nonzero_index m a) c.old (u.up m) (v.up m) (b.up m) (index_nat m)))
  exact fun _ j r => (outside c (u.2.1 _ j r) (v.2.1 _ j r) (b.2.1 _ j r)).symm

end
end VerificationMaster.Goldberg
