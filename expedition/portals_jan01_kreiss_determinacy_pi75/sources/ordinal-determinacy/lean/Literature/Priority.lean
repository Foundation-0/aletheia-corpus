import Literature.Descent
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Propagation
variable {S T E H' U' V' L' : Z}



def level (z : Z) := left z ∪ right z

def LeastPair (A z : Z) :=
  z ∈ A ∧ ∀ x ∈ A, level x ∉ level z ∧
    (level x = level z → left x ∉ left z ∧ (left x = left z → right x ∉ right z))

theorem level_mem (o : K.IsOrdinal) (e : z ∈ prod K K) : level z ∈ K := by
  obtain ⟨i,a,j,b,rfl⟩ := mem_prod.mp e
  simp only [level,left_pair,right_pair]
  rcases Game.either_union (o.mem a) (o.mem b) with t|t <;> rwa [t]

theorem least_pair (a : A.Nonempty) : ∃ z, LeastPair A z := by
  obtain ⟨y,b⟩ := a
  obtain ⟨i,⟨u,c,d⟩,l⟩ := ZFSet.mem_wf.has_min {i : Z | ∃ x ∈ A, level x = i}
    ⟨_,y,b,rfl⟩
  obtain ⟨j,⟨v,e,f,g⟩,p⟩ := ZFSet.mem_wf.has_min
    {j : Z | ∃ x ∈ A, level x = i ∧ left x = j} ⟨_,u,c,d,rfl⟩
  obtain ⟨_,⟨x,r,s,t,rfl⟩,q⟩ := ZFSet.mem_wf.has_min
    {k : Z | ∃ x ∈ A, level x = i ∧ left x = j ∧ right x = k} ⟨_,v,e,f,g,rfl⟩
  refine ⟨x,r,fun z hz => ?_⟩
  rw [s,t]
  exact ⟨l _ ⟨z,hz,rfl⟩,fun h => ⟨p _ ⟨_,hz,h,rfl⟩,fun k => q _ ⟨_,hz,h,k,rfl⟩⟩⟩

theorem least_pair_eq (o : K.IsOrdinal) (s : A ⊆ prod K K)
    (p : LeastPair A x) (q : LeastPair A y) : x = y := by
  have e := p.2 _ q.1
  have t := q.2 _ p.1
  have b := (((o.mem (level_mem o (s p.1))).mem_trichotomous (o.mem (level_mem o (s q.1))))
    |>.resolve_left t.1).resolve_right e.1
  have d := e.2 b.symm
  have r := t.2 b
  obtain ⟨i,a,j,c,rfl⟩ := mem_prod.mp (s p.1)
  obtain ⟨u,k,v,l,rfl⟩ := mem_prod.mp (s q.1)
  simp only [left_pair,right_pair] at d r
  have h := (((o.mem a).mem_trichotomous (o.mem k)).resolve_left r.1).resolve_right d.1
  have j := (((o.mem c).mem_trichotomous (o.mem l)).resolve_left (r.2 h)).resolve_right (d.2 h.symm)
  rw [j,h]

theorem prioritize (m : ModelsZF D) (hk : K ∈ D) (o : K.IsOrdinal) :
    ∃ w : Selection D (prod K K), ∀ A z, pair A z ∈ w.graph → LeastPair A z := by
  let X := prod K K
  have a := m.product hk hk
  have e := m.power _ a
  let G := (prod (powers D X) X).sep fun z => LeastPair (left z) (right z)
  have l : Fn D left := by unfold left; model
  have r : Fn D right := by unfold right; model
  have f : Fn D level := by unfold level; model
  have d : G ∈ D := by
    apply Rel.sep m (m.product e a)
    unfold LeastPair
    model
  have h (A z : Z) (k : pair A z ∈ G) : LeastPair A z := by
    simpa only [left_pair,right_pair] using (mem_sep.mp k).2
  refine ⟨⟨G,d,?_⟩,h⟩
  intro A b s t
  obtain ⟨z,p⟩ := least_pair t
  refine ⟨_,p.1,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨mem_powers.mpr ⟨b,s⟩,s p.1⟩,?_⟩,
    fun x q => least_pair_eq o s (h _ _ q) p⟩
  simpa only [left_pair,right_pair] using p

end Propagation

end
end UniversalDet.Literature
