import VerificationMaster.Internal
import TransportLarge

namespace VerificationMaster.SC
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Measure TA Boundary
variable {M I U J W F A B X Y R x y H T D S : Z} {δ κ η α β : Ord} {p : Z → Z → Prop}


open Foundations
theorem fromSmall (m : ModelsZF M) (sk : SupercompactIn M δ) :
    Sieve.supercompact (Sieve.inside M) δ.toZFSet := by
  have w := sk.2.1.1
  refine ⟨unct m sk.2.1 sk.1,?_⟩
  intro L l h
  obtain ⟨lm,o⟩ := ord_iff.mp l
  have a : L ∈ M := lm
  have sub : δ.toZFSet ⊆ L := by
    rcases h with u|u
    · rw [u]
    exact o.isTransitive _ u
  obtain ⟨I,i,ix⟩ := exists_index m w a
  let P := powers M I
  have p : P ∈ M := m.power _ i
  let Q := pair L (pair I P)
  have q : Q ∈ M := m.ordered a (m.ordered i p)
  let B := insert Q (insert (prod L P) (insert δ.toZFSet (∅ : Z)))
  have b : B ∈ M := m.adjoin q (m.adjoin (m.product a p) (m.adjoin w m.empty))
  let η := B.rank
  have low {z : Z} (h : z ∈ B) : z ∈ rankIn M η := rankIn_iff.mpr ⟨m.trans _ b h,rank_lt_of_mem h⟩
  have y := low (show Q ∈ B by simp [B])
  have kd := low (show δ.toZFSet ∈ B by simp [B])
  have k : δ < η := (Ordinal.rank_toZFSet _).symm.trans_lt (rankIn_iff.mp kd).2
  obtain ⟨θ,lt,α,ht,x,hx,j,g,e,fix,mov,z⟩ := sk.2.2 _ k (m.rankOrdinal b) Q y
  let D := rankIn M (θ+1)
  let X := rankIn M (η+1)
  have d : D.IsTransitive := rankIn_trans m.trans _
  have t : X.IsTransitive := rankIn_trans m.trans _
  have plus {l : Ord} (p : l.toZFSet ∈ M) : (l+1).toZFSet ∈ M := by
    rw [Ordinal.toZFSet_add_one]; exact m.adjoin p p
  have dm : D ∈ M := m.rank_mem (plus (m.trans _ w (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)))
  have xm : X ∈ M := m.rank_mem (plus (m.rankOrdinal b))
  have xD : x ∈ D := rankIn_iff.mpr ⟨(rankIn_iff.mp hx).1,(rankIn_iff.mp hx).2.trans (Order.lt_succ θ)⟩
  have ad : α.toZFSet ∈ D :=
    rankIn_iff.mpr ⟨m.trans _ w (Ordinal.toZFSet_mem_toZFSet_iff.mpr (ht.trans lt)),by
      rw [Ordinal.rank_toZFSet]; exact ht.trans (Order.lt_succ θ)⟩
  obtain ⟨⟨J,r,jl⟩,c,hc,jc⟩ := Magidor.unpack e d t xD (show j x = pair L (pair I P) from z)
  obtain ⟨⟨H,u,ji⟩,T,f,jp⟩ := Magidor.unpack e d t hc jc
  have xo := reflect_ord e d t r (jl.symm ▸ o)
  have small : J ∈ δ.toZFSet := by
    have bound : J.rank < δ := (Order.le_of_lt_succ (rankIn_iff.mp r).2).trans_lt lt
    exact xo.toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr bound
  obtain ⟨U,v,der,imM⟩ := preimage m d t e g dm full_rank xm r u f
    (show j T = powers M (j H) by rwa [ji])
  obtain ⟨inc,emb⟩ := seed_mem m d e g dm r imM
  have seed : im J j ∈ j H := by
    rw [ji]
    rw [jl] at inc
    exact (ix _).mpr ⟨imM,inc,_,small,emb⟩
  have f0 : ∀ b ∈ α.toZFSet, j b = b := by
    intro b hb
    obtain ⟨ξ,v,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
    exact fix _ v
  have a' := seedTest m dm d t e full_rank r ad u v
    (fun b hb => ⟨f0 _ hb,fun _ ha => f0 _ ((isOrdinal_toZFSet _).isTransitive _ hb ha)⟩) der seed
  have hv : InModel D ![α.toZFSet,J,H,U] := by intro i; fin_cases i; exact ad; exact r; exact u; exact v
  have tx : Test X (j α.toZFSet) (j J) (j H) (j U) := (test_code.transfer e d t _ hv).mp a'
  rw [mov,jl,ji] at tx
  have prodX := low (show prod L P ∈ B by simp [B])
  have bnd : prod L P ∈ X := rankIn_iff.mpr ⟨m.product a p,(rankIn_iff.mp prodX).2.trans (Order.lt_succ η)⟩
  have final := liftTest m full_rank tx (ji ▸ e.maps u) bnd
    (fun _ h _ l => sub ((isOrdinal_toZFSet _).isTransitive _ h l))
  exact ⟨I,j U,i,ix,valid m i (m.trans _ xm (e.maps v)) a w final
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr sk.1)⟩

theorem equivalence (m : ModelsZFC M) :
    Sieve.supercompact (Sieve.inside M) δ.toZFSet ↔ SupercompactIn M δ :=
  ⟨toSmall m,fromSmall m.1⟩

end
end VerificationMaster.SC
