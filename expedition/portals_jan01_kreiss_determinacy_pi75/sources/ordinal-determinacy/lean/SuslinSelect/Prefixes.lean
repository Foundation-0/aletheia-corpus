import SuslinSelect.Space

namespace VerificationMaster.SuslinSelect
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback Classical
variable {D I K U P A B C H X Y R S T G F x y z b c a p q r s t i j k n u v w : Z}
set_option maxHeartbeats 1600000
/-- A prefix is least if at every position every other continuation of
the preceding prefix has no smaller label, and no smaller bit at a tie. -/
def Best (D K T x y t n : Z) := At T x y t ∧
  ∀ i ∈ n, ∀ z ∈ Cantor D, ∀ u ∈ sequences D K, At T x z u →
    Agree i y t z u → ev u i ∉ ev t i ∧ (ev u i = ev t i → i ∈ y → i ∈ z)

theorem Best.down (h : Best D K T x y t n) (s : i ⊆ n) : Best D K T x y t i :=
  ⟨h.1,fun _ a => h.2 _ (s a)⟩

theorem Best.move (h : Best D K T x y t n) (o : n.IsOrdinal)
    (a : At T x z u) (e : Agree n y t z u) : Best D K T x z u n := by
  refine ⟨a,?_⟩
  intro i b w l v k m p
  have r := h.2 i b w l v k m ((e.weaken b o).trans p)
  rwa [←(e i b).1,←(e i b).2]

theorem Best.unique (c : Closed D K T) (b : n ∈ omegaZ)
    (h : Best D K T x y t n) (g : Best D K T x z u n) : Agree n y t z u := by
  have o := (isOrdinal_toZFSet Ordinal.omega0).mem b
  obtain ⟨_,r,d⟩ := c.types h.1
  obtain ⟨_,l,e⟩ := c.types g.1
  intro i
  induction i using ZFSet.mem_wf.induction with
  | h i ih =>
    intro k
    have a : Agree i y t z u := fun _ v => ih _ v (o.mem_trans v k)
    have q := h.2 _ k _ l _ e g.1 a
    have p := g.2 _ k _ r _ d h.1 a.symm
    have v := (isOrdinal_toZFSet Ordinal.omega0).mem_trans k b
    have eq := ((c.ord.mem (value (stream.mp d).2 v)).mem_trichotomous
      (c.ord.mem (value (stream.mp e).2 v))).resolve_left p.1
    have f := eq.resolve_right q.1
    exact ⟨⟨q.2 f.symm,p.2 f⟩,f⟩

theorem Best.advance (o : n.IsOrdinal)
    (h : Best D K T x y t n) : ∃ z u, Best D K T x z u (insert n n) := by
  let W (z u : Z) := At T x z u ∧ Agree n y t z u
  obtain ⟨k,⟨z,u,r,e⟩,v⟩ := ZFSet.mem_wf.has_min
    {b | ∃ z u, W z u ∧ ev u n = b} ⟨_,y,t,⟨h.1,Agree.refl⟩,rfl⟩
  have l : ∃ a b, W a b ∧ ev b n = k ∧
      ∀ d f, W d f → ev f n = k → n ∈ a → n ∈ d := by
    by_cases p : ∃ a b, W a b ∧ ev b n = k ∧ n ∉ a
    · obtain ⟨a,b,h',j,g⟩ := p
      exact ⟨a,b,h',j,fun _ _ _ _ t => (g t).elim⟩
    exact ⟨z,u,r,e,fun d f t a _ => by_contra fun m => p ⟨d,f,t,a,m⟩⟩
  obtain ⟨a,b,h',q,p⟩ := l
  refine ⟨a,b,h'.1,?_⟩
  intro i k'
  rcases mem_insert_iff.mp k' with rfl|j
  · intro w _ f _ m g
    have w' : W w f := ⟨m,h'.2.trans g⟩
    rw [q]
    exact ⟨v _ ⟨_,_,w',rfl⟩,p _ _ w'⟩
  exact (h.move o h'.1 h'.2).2 _ j

theorem best (D K : Z) (a : At T x y t) (b : n ∈ omegaZ) :
    ∃ z u, Best D K T x z u n := by
  obtain ⟨i,rfl⟩ := omegaZ_cases b
  induction i with
  | zero => exact ⟨y,t,a,by simp [natZ]⟩
  | succ i ih =>
    obtain ⟨z,u,l⟩ := ih (natZ_in_omega _)
    rw [natZ_step]
    exact l.advance (isOrdinal_toZFSet _)

end
end VerificationMaster.SuslinSelect
