import Foundations.SimultaneousRows

/-! Extend a table when new requirements appear. -/
namespace UniversalDet.Foundations.Simultaneous
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda

def line (W b n f : Z) := filterPairs (prod slots W) fun p y =>
  y ∈ b ∧ ∃ i ∈ omegaZ, p = pair n i ∧ pair i y ∈ f

theorem line_mem (m : ModelsZF M) (hw : W ∈ M) (hb : b ∈ M) (hn : n ∈ omegaZ)
    (hf : f ∈ M) : line W b n f ∈ M := by
  let j := fun i : Fin 4 => some (some (some i))
  have v : InModel M ![b,omegaZ,n,f] := by
    intro i; fin_cases i; exact hb; exact m.omega_mem; exact m.trans _ m.omega_mem hn; exact hf
  apply table_mem m (m.product (m.product m.omega_mem m.omega_mem) hw) _ v _
    (fun _ r => r none ∈ r (j 0) ∧ ∃ i ∈ r (j 1), r (some none) = pair (r (j 2)) i ∧
      pair i (r none) ∈ r (j 3))
  · firstOrder
  exact fun _ _ _ _ _ _ => Iff.rfl

theorem Rows.grow (m : ModelsZF M) (hw : W ∈ M) (hb : b ∈ CountableIn M W)
    (s : a ⊆ b) (r : Rows W a F) (hf : F ∈ M) :
    ∃ G ∈ M, Rows W b G ∧ F ⊆ G := by
  obtain ⟨n,hn,l⟩ := r.finite
  obtain ⟨f,hf',u,k⟩ := lists_of_count m hb
  let T := line W b n f
  have ht := line_mem m hw (countable_parts hb).1 hn hf'
  have dis {i x y} (a : pair i x ∈ F) (b : pair i y ∈ T) : False := by
    obtain ⟨_,_,j,hj,rfl,_⟩ := pair_filterPairs.mp b
    exact mem_irrefl _ (l _ hn _ hj _ (pair_mem_prod.mp (r.entries a)).2 a)
  refine ⟨_,m.un hf ht,⟨?_,?_,?_,?_,?_⟩,fun _ x => mem_union.mpr (.inl x)⟩
  · intro p hp
    exact (mem_union.mp hp).elim (fun h => r.entries h) (fun h => by unfold line filterPairs at h; exact (mem_sep.mp h).1)
  · intro i hi y hy t
    exact (mem_union.mp t).elim (fun h => s (r.range _ hi _ hy h))
      (fun h => (pair_filterPairs.mp h).2.1)
  · intro i x y v w
    rcases mem_union.mp v with v|v <;> rcases mem_union.mp w with w|w
    · exact r.unique v w
    · exact (dis v w).elim
    · exact (dis w v).elim
    obtain ⟨_,_,j,_,e,a⟩ := pair_filterPairs.mp v
    obtain ⟨_,_,p,_,g,b⟩ := pair_filterPairs.mp w
    obtain rfl := (pair_inj.mp (e.symm.trans g)).2
    exact u a b
  · obtain ⟨N,rfl⟩ := omegaZ_cases hn
    refine ⟨_,natZ_in_omega (N+1),?_⟩
    intro i hi j hj y hy t
    rcases mem_union.mp t with h|h
    · obtain ⟨I,rfl⟩ := omegaZ_cases hi
      exact natZ_lt.mpr (Nat.lt_succ_of_lt (natZ_lt.mp (l _ hi _ hj _ hy h)))
    obtain ⟨_,_,_,_,e,_⟩ := pair_filterPairs.mp h
    rw [(pair_inj.mp e).1]
    exact natZ_lt.mpr (Nat.lt_succ_self _)
  intro y hy
  obtain ⟨j,hj,e⟩ := k _ hy
  have t := pair_mem_prod.mpr ⟨hn,hj⟩
  exact ⟨_,t,mem_union.mpr (.inr (pair_filterPairs.mpr
    ⟨pair_mem_prod.mpr ⟨t,(countable_parts hb).2 hy⟩,hy,_,hj,rfl,e⟩))⟩

end
end UniversalDet.Foundations.Simultaneous
