import Continuum.AssembleProgram
namespace CanonicalContinuum.Referee
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f g h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}

theorem reach_ordinal (m : ModelsZF M) (l : K ∈ M) (w : omegaZ ⊆ K) (f : Full K F)
    (h : x ∈ K) : Reached M K F x := by
  obtain ⟨i,a,b⟩ := f _ (w (natZ_in_omega 0)) _ h
  have e : Valid M K F ∅ := fun _ _ _ _ _ _ t => (notMem_empty _ t).elim
  exact ⟨i,a,e.add m m.empty m.empty (m.trans _ l a) (m.trans _ l h) (.inl ⟨h,b⟩)⟩

theorem reach_bound (m : ModelsZF M) (v : Generated M x) :
    ∃ α : UniversalDet.Ord, α.toZFSet ∈ M ∧ ∀ κ > α, κ.toZFSet ∈ M →
      ∀ F, Full κ.toZFSet F → Reached M κ.toZFSet F x := by
  have y := v.mem m
  obtain ⟨H,h,good,i,a,e⟩ := v
  refine ⟨_,Width.max_mem (m.rankOrdinal h) m.omega_mem,?_⟩
  intro κ l k F f
  obtain ⟨z,q⟩ := max_lt_iff.mp l
  induction i using ZFSet.inductionOn generalizing x with
  | _ i ih =>
    have step (b) (u : b ∈ M) (t : OrdinalDefinition.below H i b) : Reached M κ.toZFSet F b := by
      obtain ⟨j,j',p⟩ := t
      exact ih j j' u (m.trans _ a j') p
    rcases good _ a _ y e with o|⟨A,p,B,r,C,s,D,t,c₁,c₂,c₃,c₄,b⟩
    · have r := (rank_lt_of_mem (show x ∈ ({i,x} : Z) by simp)).trans
        ((rank_lt_of_mem (show ({i,x} : Z) ∈ pair i x by simp [pair])).trans (rank_lt_of_mem e))
      have u := Ordinal.toZFSet_mem_toZFSet_iff.mpr (r.trans z)
      rw [(Listing.ordinal_iff.mp o).toZFSet_rank_eq] at u
      exact reach_ordinal m k (sub q.le) f u
    exact Referee.combine m k (sub q.le) f (step _ p c₁) (step _ r c₂)
      (step _ s c₃) (step _ t c₄) y b

def Names (M K i x : Z) := Listing.OrdinalTest K ∧ i ∈ K ∧
  ∃ F ∈ M, Chart M K F ∧ Computes M K F i x

theorem names_code (k i x : ι) : Expressible (fun M v => Names M (v k) (v i) (v x)) := by
  unfold Names
  apply Expressible.conj
  · unfold Listing.OrdinalTest; firstOrder
  apply Expressible.conj (Expressible.member _ _)
  apply Expressible.bound
  exact (chart_code _ _).conj (computes_code _ _ _ _)

theorem names_unique (m : ModelsZF M) (l : K ∈ M)
    (u : Names M K i x) (v : Names M K i y) : x = y := by
  obtain ⟨_,j,F,_,f,r⟩ := u
  obtain ⟨_,_,G,_,g,s⟩ := v
  obtain rfl := chart_agree m m l l f g
  exact computes_unique m (chart_full m l f).2 j r s

theorem names (m : ModelsZF M) (o : OD M x) : ∃ K ∈ M, ∃ i ∈ K, Names M K i x := by
  obtain ⟨α,t,w⟩ := reach_bound m ((gen_iff m).mpr o)
  have p := Width.max_mem t m.omega_mem
  obtain ⟨κ,r⟩ := next_exists m p
  obtain ⟨a,b⟩ := max_lt_iff.mp (r.above m p)
  obtain ⟨F,f,h⟩ := chart_exists m (r.initial m p) b.le
  obtain ⟨i,j,c⟩ := w κ a r.mem F (chart_full m r.mem h).1
  exact ⟨_,r.mem,_,j,Listing.ordinal_iff.mpr (isOrdinal_toZFSet _),j,F,f,h,c⟩

end
end CanonicalContinuum.Referee
