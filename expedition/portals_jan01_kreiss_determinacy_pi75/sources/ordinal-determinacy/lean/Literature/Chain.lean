import Literature.Schedule
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Fusion
open Pullback
variable {S T E R' U' V' O : Z}


theorem chain (m : ModelsZF D) (dc : DC D) (y : Y ∈ D) (h : Hull H Y)
    (hh : H ∈ CountableIn D Y) (c : C ∈ H) (t : T ∈ H) (r : refines C T)
    (n : A ∈ C) (b : A ∈ H) : ∃ q, Chain D C H T q := by
  have old := (countable_parts hh).1
  have k := m.trans _ y (h.sub c)
  have d := m.trans _ y (h.sub t)
  have w := m.omega_mem
  have zero := m.empty
  obtain ⟨B,p,f,onto⟩ := (mem_sep.mp hh).2.resolve_left fun x => x ⟨_,c,rfl⟩
  let L := prod omegaZ (C ∩ H)
  let R := (prod L L).sep fun z => Next H T B (dense D C) (left z) (right z)
  have o : dense D C ∈ D := by
    apply Rel.sep m (m.power _ k)
    unfold Dense
    model
  have l : L ∈ D := m.product w (m.intersection k old)
  have left' : Fn D left := by unfold left; model
  have right' : Fn D right := by unfold right; model
  have e : R ∈ D := by
    apply Rel.sep m (m.product l l)
    unfold Next
    uniform
  have go (z) (a : z ∈ L) : ∃ v ∈ L, pair z v ∈ R := by
    obtain ⟨i,g,X,x,rfl⟩ := mem_prod.mp a
    have u : ∃ Z' ∈ C ∩ H, Z' ⊆ X ∧ (ev B i ∈ dense D C → Z' ∈ ev B i) := by
      by_cases q : ev B i ∈ dense D C
      · obtain ⟨Z',j,j',s⟩ := meet_in h c (value f g) (mem_sep.mp q).2 x
        exact ⟨_,j,s,fun _ => j'⟩
      exact ⟨X,x,fun _ t => t,fun t => (q t).elim⟩
    obtain ⟨Z',j,s',v⟩ := u
    obtain ⟨Y',k',s,a'⟩ := refine_in h c t r (mem_inter.mp j).1 (mem_inter.mp j).2
    obtain ⟨u,rfl⟩ := omegaZ_cases g
    have j' : pair (natZ (u+1)) Y' ∈ L := pair_mem_prod.mpr ⟨natZ_in_omega _,k'⟩
    refine ⟨_,j',mem_sep.mpr ⟨pair_mem_prod.mpr ⟨a,j'⟩,?_⟩⟩
    simp only [Next,left_pair,right_pair,← natZ_step]
    exact ⟨fun _ e => s' (s e),trivial,a',fun q => ⟨_,(mem_inter.mp j).2,v q,s⟩⟩
  obtain ⟨Z',z,_,first⟩ := refine_in h c t r n b
  obtain ⟨g,v,g₀,step⟩ := dc _ l _ e go ⟨_,pair_mem_prod.mpr ⟨natZ_in_omega 0,z⟩⟩
  have eq (n) : ev (playZ g) (natZ n) = (g n).val :=
    ev_eq (isFunc_iff.mp (play_isFunc g)).2.1 ((seqZ_apply _ _ _).mpr rfl)
  let q := graphOn omegaZ fun i => right (ev (playZ g) i)
  have val (n) : ev q (natZ n) = right (g n).val := by
    unfold q
    rw [ev_graph (natZ_in_omega n),eq]
  have next (n) : Next H T B (dense D C) (g n).val (g (n+1)).val := by
    simpa only [left_pair,right_pair] using (mem_sep.mp (step n)).2
  have idx (n) : left (g n).val = natZ n := by
    induction n with
    | zero => simp only [g₀,left_pair]
    | succ n ih => rw [(next n).2.1,ih,natZ_step]
  refine ⟨q,graph_mem m w (by model),graph_fn ?_,?_,?_,?_⟩
  · intro i a
    obtain ⟨n,rfl⟩ := omegaZ_cases a
    rw [eq]
    obtain ⟨_,_,_,t,r'⟩ := mem_prod.mp (g n).property
    rwa [r',right_pair]
  · intro n
    rw [val,val]
    exact (next n).1
  · rintro (_|n)
    · simpa only [val,g₀,right_pair] using first
    rw [val]
    exact (next n).2.2.1
  intro E a d'
  obtain ⟨i,j,u⟩ := onto _ a
  obtain ⟨n,rfl⟩ := omegaZ_cases j
  have l' := (next n).2.2.2
  rw [idx,ev_eq (isFunc_iff.mp f).2.1 u] at l'
  exact ⟨n+1,by rw [val]; exact l' d'⟩

end Fusion

end
end UniversalDet.Literature
