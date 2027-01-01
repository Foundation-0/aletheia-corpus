import Goldberg.CofinalLists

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
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}
variable {E : Z → Z → Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary}

theorem cofinalLists.issued (d : Bound D L) (dc : DC D) (v : Fn D f) (w : Fn D g)
    (i : u ∈ Cantor D) (a : A ∈ D) (r : R ∈ D) (l : H ∈ D)
    (t : Decreases (Cantor D) R L H) (e : qualified D E u A f g)
    (c : cofinalLists D u A R f g) : issued D L E f g u := by
  have m := d.zf
  have bc := candidates_old d v w a r l i
  have bp (x) (k : x ∈ candidates D L A R H u f g) :
      left x ∈ Cantor D ∧ right x ∈ sequences D L := by
    obtain ⟨_,x,_,y,rfl⟩ := mem_prod.mp ((mem_powers.mp bc).2 k)
    rw [left_pair,right_pair]; exact ⟨x,y⟩
  obtain ⟨x,h,_⟩ := c.candidate m v l t e (empty_small m)
  refine ⟨_,(bp _ h).1,(mem_sep.mp h).2.2.1,_,⟨bc,?_⟩,_,h,rfl⟩
  intro y j z b
  obtain ⟨_,k,q,s,g'⟩ := mem_sep.mp j
  obtain ⟨n,p,o⟩ := e _ k q
  have old := m.power _ m.omega_mem
  have zc : ∃ I ∈ CountableIn D (Cantor D),
      roster (f z) ⊆ Cantor D → roster (f z) ⊆ I := by
    by_cases z' : roster (f z) ⊆ Cantor D
    · exact ⟨_,roster_count m (v.val (mem_powers.mp b).1) z',fun _ _ t => t⟩
    exact ⟨_,empty_small m,fun t => (z' t).elim⟩
  obtain ⟨J,p',h'⟩ := zc
  have y' := roster_count m (v.val (mem_powers.mp (bp _ j).1).1) n
  have z' := adjoin_countable m old (combine_small m dc old y' p') (col_mem m 1 b)
  obtain ⟨x',k',u'⟩ := c.candidate m v l t e z'
  obtain ⟨_,_,b',s',d'⟩ := mem_sep.mp k'
  obtain ⟨q',a',p'',r'⟩ := (g'.takes d' s n t).mark m (stream.mp (bp _ j).2).1
    (stream.mp (bp _ k').2).1
  refine ⟨_,k',_,a',(trial_iff m (bp _ j).1 b (bp _ k').1 a').mpr
    ⟨q.trans b'.symm,n,p,q.symm ▸ o,u' (mem_insert _ _),?_,s.preserves s' ?_,p''⟩,r'⟩
  · exact fun z'' _ h => u' (mem_insert_iff.mpr (.inr (mem_union.mpr (.inr (h' z'' h)))))
  exact fun _ h => u' (mem_insert_iff.mpr (.inr (mem_union.mpr (.inl h))))

end
end VerificationMaster.Goldberg
