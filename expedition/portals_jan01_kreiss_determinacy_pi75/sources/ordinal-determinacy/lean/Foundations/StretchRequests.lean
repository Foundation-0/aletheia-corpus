import Foundations.StretchDescent
import Foundations.RankPlay

/-! A ground request prescribes the parent and depth of a new
challenge. Its cutoff contains all earlier proposals which it must
overtake. The witness branch itself need not belong to the ground. -/
namespace UniversalDet.Foundations.Stretch
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower
variable {M I J K L U V W D X Y A B C F G R S T a b x y z : Z}
variable {α β κ δ η ζ : Ord} {j : Z → Z} {ι : Type}
variable {P w u v p q t s r E H O N : Z}

def proposal (i k : ℕ) (I A : Z) := pair (pair (natZ i) (natZ k)) (pair I A)

theorem proposal_mem (d : ModelsZF K) (i k : ℕ) (h : I ∈ K) (a : A ∈ K) :
    proposal i k I A ∈ K :=
  d.ordered (d.ordered (natZ_mem d i) (natZ_mem d k)) (d.ordered h a)

theorem grows {i k : ℕ} (h : x ∈ I) : x.rank < (proposal i k I A).rank := by
  have l (a b : Z) : a.rank < (pair a b).rank :=
    (rank_lt_of_mem (mem_pair.mpr (.inl rfl) : a ∈ ({a,b} : Z))).trans
      (rank_lt_of_mem (show ({a,b} : Z) ∈ pair a b by simp [pair]))
  have r (a b : Z) : b.rank < (pair a b).rank :=
    (rank_lt_of_mem (mem_pair.mpr (.inr rfl) : b ∈ ({a,b} : Z))).trans
      (rank_lt_of_mem (show ({a,b} : Z) ∈ pair a b by simp [pair]))
  exact ((rank_lt_of_mem h).trans (l _ A)).trans (r _ _)

def requests (M K U : Z) (i k : ℕ) := (prod K K).sep fun z =>
  ∃ I ∈ K, ∃ A ∈ K, ∃ v ∈ K, ∃ u ∈ K, z = pair I v ∧
    v = pair (pair (natZ i) (natZ k)) u ∧ u = pair I A ∧ Codes M omegaZ K u U

theorem requests_mem (m : ModelsZF M) (d : ModelsZF K) (h : K ∈ M)
    (u : U ∈ M) (i k : ℕ) : requests M K U i k ∈ M := by
  let f := fun j : Fin 4 => some j
  have e : Expressible (fun W (v : Option (Fin 4) → Z) =>
      ∃ I ∈ v (f 0), ∃ A ∈ v (f 0), ∃ z ∈ v (f 0), ∃ x ∈ v (f 0), v none = pair I z ∧
      z = pair (v (f 1)) x ∧ x = pair I A ∧ Codes W (v (f 2)) (v (f 0)) x (v (f 3))) := by
    iterate 4 apply Expressible.bounded
    iterate 3 apply Expressible.conj (by firstOrder)
    apply codes_code
  exact e.sep m (m.product h h) ![K,pair (natZ i) (natZ k),omegaZ,U] (by
    intro j; fin_cases j; exact h; exact m.trans _ h (d.ordered (natZ_mem d i) (natZ_mem d k))
    exact m.omega_mem; exact u)

theorem request {i k : ℕ} (h : pair I v ∈ requests M K U i k) :
    ∃ A ∈ K, v = proposal i k I A ∧ I ∈ K ∧ Codes M omegaZ K (pair I A) U := by
  obtain ⟨_,r,A,a,_,_,_,_,e,d,f,c⟩ := (mem_sep.mp h).2
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  subst_vars
  exact ⟨_,a,rfl,r,c⟩

theorem cofinal_requests (m : ModelsZF M) (unb : UnboundedSupercompacts M)
    (sc : SupercompactIn M δ) (u : U ∈ M) (l : U ⊆ rankIn M δ) (i k : ℕ) :
    Machine.Cofinal M (rankIn M δ) (requests M (rankIn M δ) U i k) δ := by
  intro α h
  obtain ⟨I,r,t,A,a,c⟩ := many m unb sc u l h
  have d := Magidor.cut m sc
  have v := proposal_mem d i k r a
  exact ⟨I,Preserve.low r,⟨_,v⟩,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨r,v⟩,
    _,r,_,a,_,v,_,d.ordered r a,rfl,rfl,rfl,c⟩,t⟩

end
end UniversalDet.Foundations.Stretch
