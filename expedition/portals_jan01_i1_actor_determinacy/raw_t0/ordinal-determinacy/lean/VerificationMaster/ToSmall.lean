import VerificationMaster.Reflect

namespace VerificationMaster.SC
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Measure TA Boundary
variable {M I U J W F A B X Y R x y H T D S : Z} {δ κ η α β : Ord} {p : Z → Z → Prop}


open Foundations Limit.Hierarchy
theorem toSmall (m : ModelsZFC M) (sk : Sieve.supercompact (Sieve.inside M) δ.toZFSet) :
    SupercompactIn M δ := by
  have a := m.1
  refine ⟨uncountable a sk.1,cardinal m sk.1.1,?_⟩
  intro κ k c x h
  let Y := rankIn M κ
  let P := powers M Y
  obtain ⟨y,G,g,r,u⟩ := built a c
  have p : P ∈ M := a.power _ y
  let B := insert G (insert κ.toZFSet (insert Y (insert P (∅ : Z))))
  have b : B ∈ M := a.adjoin g (a.adjoin c (a.adjoin y (a.adjoin p a.empty)))
  let X := rankIn M B.rank
  have xm : X ∈ M := a.rank_mem (a.rankOrdinal b)
  have t : X.IsTransitive := rankIn_trans a.trans _
  have inside {z : Z} (l : z ∈ B) : z ∈ X := rankIn_iff.mpr ⟨a.trans _ b l,rank_lt_of_mem l⟩
  have gx := inside (show G ∈ B by simp [B])
  have kx := inside (show κ.toZFSet ∈ B by simp [B])
  have yx := inside (show Y ∈ B by simp [B])
  have px := inside (show P ∈ B by simp [B])
  have dk := Ordinal.toZFSet_mem_toZFSet_iff.mpr k
  have vx : Value X κ.toZFSet Y := value_down (fun _ l => (rankIn_iff.mp l).1) t gx r u
  obtain ⟨D,dm,d,f,s,j,gj,e,⟨α,ad,o,z⟩,v⟩ :=
    compress m xm t full_rank sk (t _ kx dk) [κ.toZFSet,Y,P,x]
      (by simp only [List.forall_mem_cons]; exact ⟨kx,yx,px,t _ yx h,by simp⟩)
  simp only [List.forall_mem_cons] at v
  obtain ⟨⟨i,id',ki⟩,⟨A,ad',ja⟩,⟨T,td,jt⟩,⟨w,wd,jw⟩,_⟩ := v
  have io := reflect_ord e d t id' (ki.symm ▸ isOrdinal_toZFSet κ)
  let θ := i.rank
  have eq : θ.toZFSet = i := io.toZFSet_rank_eq
  have l := smaller a sk.1.1 s d (show θ.toZFSet ∈ D from eq.symm ▸ id')
  have n : α < θ := by
    rw [←Ordinal.toZFSet_mem_toZFSet_iff,eq]
    exact (e.mem ad id').mpr (by rwa [o,ki])
  have val : Value D θ.toZFSet A := by
    rw [eq]
    have q : InModel D ![i,A] := by intro l; fin_cases l; exact id'; exact ad'
    apply ((Limit.Hierarchy.code_value 0 1).transfer e d t _ q).mpr
    change Value X (j i) (j A)
    rwa [ki,ja]
  have aa := full_value a dm d f ad' val
  have pt := reflect_pow a xm dm e d t f ad' td (show j T = powers M (j A) by rwa [ja])
  have gθ : T = rankIn M (θ+1) := by rw [pt,aa,pow_succ a]
  have hθ : j T = rankIn M (κ+1) := jt.trans (pow_succ a κ)
  have ww : w ∈ A := (e.mem wd ad').mpr (by rwa [jw,ja])
  refine ⟨θ,l,α,n,w,aa ▸ ww,j,?_,?_,z,o,jw⟩
  · rw [←gθ]
    exact a.restrictGraph gj (a.trans _ dm td) (fun _ l => d _ td l)
  rw [←gθ,←hθ]
  exact Iteration.restriction e d t td

end
end VerificationMaster.SC
