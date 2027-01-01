import Literature.HeightLimit
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Heights
variable {h l n p q r u v c d e T : Z}


theorem closed (m : ModelsZF D)
    (lim : ∀ n ∈ omegaZ, ∃ a b u, Valid D K a b u ∧ Match x y t a b u n) :
    Valid D K x y t := by
  have read := start_read m x y t
  obtain ⟨a,b,u,l,c,e⟩ := read.sample lim
  have h : rootAt D t ∈ omegaZ := e.symm ▸ l.2.2.1.1
  refine ⟨c.symm ▸ l.1,?_,⟨h,?_,?_⟩,?_⟩
  · intro i s v
    constructor
    · obtain ⟨_,_,_,g,⟨p,_⟩,q,_,d⟩ := (read.both (level_read m x y t s)).sample lim
      rw [p,d]
      exact (g.2.1 _ s (q.mp v)).1
    intro j w f
    obtain ⟨_,_,_,g,⟨p,_,d⟩,q,_,r⟩ :=
      ((level_read m x y t s).both (edge_read m x y t s w)).sample lim
    rw [r,d]
    exact (g.2.1 _ s (p.mp v)).2 _ w (q.mp f)
  · obtain ⟨_,_,_,g,⟨_,p⟩,_,q,_⟩ := (read.both (level_read m x y t h)).sample lim
    exact q.mpr (by rw [p]; exact g.2.2.1.2.1)
  · intro i s v
    obtain ⟨_,_,_,g,⟨_,p⟩,⟨q,_⟩,_,d⟩ :=
      (read.both ((level_read m x y t s).both (play_read m x y t s h))).sample lim
    apply d.mpr
    rw [p]
    exact g.2.2.1.2.2 _ s (q.mp v)
  · intro i s j w f
    have p := play_read m x y t s w
    constructor
    · obtain ⟨a',b',u',g,⟨e',_⟩,_,q,_⟩ := (p.both (edge_read m x y t w f)).sample lim
      apply q.mpr
      rw [e']
      exact (g.2.2.2 _ s _ w (e' ▸ f)).1
    intro v r d
    obtain ⟨a',b',u',g,⟨e',_⟩,⟨q,_⟩,_,z⟩ :=
      (p.both ((edge_read m x y t s r).both (play_read m x y t r f))).sample lim
    apply z.mpr
    rw [e']
    exact (g.2.2.2 _ s _ w (e' ▸ f)).2 _ r (q.mp d)

end Heights
end
end UniversalDet.Literature
