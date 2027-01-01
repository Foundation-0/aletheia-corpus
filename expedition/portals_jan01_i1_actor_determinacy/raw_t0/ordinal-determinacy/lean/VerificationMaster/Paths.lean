import VerificationMaster.Decisions

namespace VerificationMaster.Nice
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Forcing ExteriorHigh Boundary
variable {M W P R X Y Z' U V T H g s t a b c p q r i j x y z D O F A B : Z} {ι : Type}

open Iteration
variable (d : Base M P R) (gen : Generic M P R g)
include d gen

omit d in
theorem knows_sub (hp : p ∈ g) (k : Knows P R a p s) (v : Graph g a X x)
    (u : i ∈ omegaZ) (h : IsFunc i X s) : s ⊆ x := by
  intro z hz
  obtain ⟨w,r,y,_,rfl⟩ := mem_prod.mp (h.1 hz)
  exact (v.2 w ((isOrdinal_toZFSet _).isTransitive _ u r) y).mpr (active gen hp (k _ hz))

theorem graph_path (hp : p ∈ g) (ha : a ∈ M) (hb : b ∈ M)
    (hx : X ∈ M) (hy : Y ∈ M) (ht : T ∈ M)
    (br : Branch M omegaZ P R p X Y T a b) (v : Graph g a X x) :
    Path (extension M g) omegaZ X Y T x := by
  obtain ⟨y,w,f⟩ := eval_exists d gen hp hb hy br.2.1
  refine ⟨y,w,f.1,?_⟩
  intro i h
  have code : Expressible (fun W (v : Option (Fin 8) → Z) =>
      Level W (v (some 0)) (v (some 1)) (v none) (v (some 2)) (v (some 3))
        (v (some 4)) (v (some 5)) (v (some 6)) (v (some 7))) := level_code _ _ _ _ _ _ _ _ _
  have u : InModel M ![P,R,X,Y,T,a,b,i] := by
    intro k; fin_cases k
    · exact d.order.conditions
    · exact d.order.order
    · exact hx
    · exact hy
    · exact ht
    · exact ha
    · exact hb
    · exact d.model.trans _ d.model.omega_mem h
  obtain ⟨q,r,k⟩ := d.below gen (code.sep d.model d.order.conditions _ u) hp (by
    intro q j t
    obtain ⟨r,l,b,z⟩ := br.2.2 _ h q j t
    exact ⟨r,mem_sep.mpr ⟨l,z⟩,b⟩)
  obtain ⟨s,j,t,l,n,x',y',a'⟩ : Level M P R q X Y T a b i := (mem_sep.mp k).2
  exact ⟨_,d.ground gen j,_,d.ground gen l,n,fun _ w => knows_sub gen r x' v h n.1 w,
    fun _ w => knows_sub gen r y' f h n.2 w,a'⟩

omit gen in
theorem Knows.down (k : Knows P R a p s) (v : relates R q p) : Knows P R a q s := by
  intro z h
  obtain ⟨r,l,u,t⟩ := k z h
  exact ⟨r,l,d.chain v u,t⟩

theorem decide_all (v : Graph g a X x) (h : i ∈ omegaZ) (f : IsFunc i X s)
    (l : ∀ z ∈ s, z ∈ x) : ∃ q ∈ g, Knows P R a q s := by
  obtain ⟨n,rfl⟩ := omegaZ_cases h
  have many (m : ℕ) : ∃ q ∈ g, ∀ i ∈ natZ m, ∀ y, pair i y ∈ s → Read P R a q i y := by
    induction m with
    | zero =>
      obtain ⟨q,w⟩ := gen.nonempty
      refine ⟨q,w,?_⟩
      intro i k
      obtain ⟨j,t,_⟩ := natZ_cases k
      exact (Nat.not_lt_zero _ t).elim
    | succ m ih =>
      obtain ⟨p,k,w⟩ := ih
      by_cases t : m < n
      · obtain ⟨y,u,_⟩ := f.2 _ (natZ_lt.mpr t)
        obtain ⟨r,z,b⟩ := (v.2 _ (natZ_in_omega m) _).mp (l _ u)
        obtain ⟨q,j,o,a'⟩ := gen.directed _ k _ z
        refine ⟨q,j,?_⟩
        intro i h y' u'
        rw [natZ_step] at h
        rcases mem_insert_iff.mp h with rfl|e
        · obtain rfl := (UniversalDet.isFunc_iff.mp f).2.1 u u'
          exact ⟨_,gen.cond _ z,a',b⟩
        exact (w _ e _ u').down d o
      refine ⟨p,k,?_⟩
      intro i h y u
      obtain ⟨l,j,rfl⟩ := natZ_cases (pair_mem_prod.mp (f.1 u)).1
      exact w _ (natZ_lt.mpr (j.trans_le (le_of_not_gt t))) _ u
  obtain ⟨q,k,u⟩ := many n
  refine ⟨q,k,?_⟩
  intro z l
  obtain ⟨i,h,y,_,rfl⟩ := mem_prod.mp (f.1 l)
  exact u i h y l

end
end VerificationMaster.Nice
