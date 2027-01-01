import SuslinSelect.Compose

namespace VerificationMaster.SuslinSelect
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback Classical
variable {D I K U P A B C H X Y R S T G F x y z b c a p q r s t i j k n u v w : Z}
set_option maxHeartbeats 1600000

variable {p₀ q₀ : Z → Z → Prop}

def tag (D t : Z) := ev (fst D t) (natZ 0)

theorem Bound.mark (d : Bound D K) (n : ℕ) (v : u ∈ sequences D K) :
    ∃ t ∈ sequences D K, tag D t = natZ n ∧ snd D t = u := by
  have k := (stream (D := D) (K := K)).mpr
    ⟨graph_mem d.zf d.zf.omega_mem (Tm.const (natZ_mem d.zf n)),
      graph_fn (fun _ _ => d.omega (natZ_in_omega n))⟩
  obtain ⟨t,a,h,l⟩ := bundled d.zf d.label k v
  exact ⟨_,a,by rw [tag,h,ev_graph (natZ_in_omega _)],l⟩

theorem Represented.union (d : Bound D K) (h : Represented D K p₀)
    (g : Represented D K q₀) :
    Represented D K fun x y => p₀ x y ∨ q₀ x y := by
  obtain ⟨T,c,l⟩ := h
  obtain ⟨S,w,r⟩ := g
  let m := d.zf
  let p := fun x y t => (tag D t = natZ 0 ∧ At T x y (snd D t)) ∨
    (tag D t = natZ 1 ∧ At S x y (snd D t))
  have ex : Explicit D p := by
    have a := c.old
    have b := w.old
    have f := table_mem m
    have q := m.omega_mem
    have k := natZ_mem m 0
    have n := natZ_mem m 1
    unfold Explicit Pred p tag At fst snd extract num left right
    model
  have st : Stable D K p := by
    intro x y t f v u a b z X Y Z' A
    have h' : Soon (fun i => tag D (u i) = tag D t) := (Z'.one m) _ (natZ_in_omega 0)
    have e := A.both h'
    have neq : natZ 0 ≠ natZ 1 := by simp [natZ_inj]
    obtain ⟨j,k,q⟩ := e.some
    rcases k.2.2.2 with s|s
    · have eq := q.symm.trans s.1
      refine .inl ⟨eq,c.stable a b (d.two z) X Y (Z'.two m) (e.map ?_)⟩
      rintro i ⟨⟨v,h,l,c|c⟩,g⟩
      · exact ⟨v,h,d.two l,c.2⟩
      exact (neq ((g.trans eq).symm.trans c.1)).elim
    have eq := q.symm.trans s.1
    refine .inr ⟨eq,w.stable a b (d.two z) X Y (Z'.two m) (e.map ?_)⟩
    rintro i ⟨⟨v,h,l,c|c⟩,g⟩
    · exact (neq (c.1.symm.trans (g.trans eq))).elim
    exact ⟨v,h,d.two l,c.2⟩
  apply represented d ex st
  intro x a y b
  constructor
  · rintro (s | s)
    · obtain ⟨u,k,e⟩ := (l _ a _ b).mp s
      obtain ⟨t,j,z,v⟩ := d.mark 0 k
      exact ⟨_,j,.inl ⟨z,by rwa [v]⟩⟩
    obtain ⟨u,k,e⟩ := (r _ a _ b).mp s
    obtain ⟨t,j,z,v⟩ := d.mark 1 k
    exact ⟨_,j,.inr ⟨z,by rwa [v]⟩⟩
  rintro ⟨_,k,s|s⟩
  · exact .inl ((l _ a _ b).mpr ⟨_,d.two k,s.2⟩)
  exact .inr ((r _ a _ b).mpr ⟨_,d.two k,s.2⟩)

end
end VerificationMaster.SuslinSelect
