import V3Reflection.Sections
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "T₀" => Fixed M x

open CanonicalContinuum.Arithmetic CanonicalContinuum.Collapse
open UniversalDet.Boundary
open Classical

theorem list_lower (m : ModelsZF M) (i : x ∈ reals M) : Lists M W₀ (lower M x) := by
  let F := fun n : Z => (prod W₀ W₀).sep fun p => p ∈ Machine.decode M (tape M x) n
  have a := Machine.decode_fn m (tape_mem m (word.mp i).1)
  have o := m.omega_mem
  have f : Fn M F := by unfold F; model
  refine ⟨_,graph_mem (q := F) m o f,?_,?_⟩
  · exact fun _ _ _ p q => (pair_graphOn.mp p).2.trans (pair_graphOn.mp q).2.symm
  intro y b
  obtain ⟨q,_,rfl⟩ := as_play ((lower_ideal m i).sub b)
  obtain ⟨n,h⟩ := index_of m (word.mp i).1 ((lower_iff m i).mp b)
  refine ⟨_,natZ_in_omega n,pair_graphOn.mpr ⟨natZ_in_omega n,?_⟩⟩
  ext z
  rw [mem_sep]
  constructor
  · intro k
    obtain ⟨j,rfl⟩ := mem_range.mp k
    refine ⟨pair_mem_prod.mpr ⟨natZ_in_omega j,(q j).property⟩,?_⟩
    change pair (natZ j) (q j).val ∈ _
    rw [← Stronger.Cone.val_spec (q j)]
    exact (h _ _).mpr (Part.mem_some _)
  rintro ⟨k,v⟩
  obtain ⟨a,j,f,l,rfl⟩ := mem_prod.mp k
  obtain ⟨a,rfl⟩ := omegaZ_cases j
  obtain ⟨f,rfl⟩ := omegaZ_cases l
  obtain rfl := Part.mem_some_iff.mp ((h _ _).mp v)
  exact (at_nat _ _).mpr (Stronger.Cone.val_spec _).symm

theorem list_nats (m : ModelsZF M) (h : Ideal M I) : Lists M I W₀ := by
  have e := m.empty
  have t := natZ_mem m 0
  have f : Fn M (fun p => ev p (natZ 0)) := by model
  refine ⟨_,graph_mem (q := fun p => ev p (natZ 0)) m h.mem f,?_,?_⟩
  · exact fun _ _ _ p q => (pair_graphOn.mp p).2.trans (pair_graphOn.mp q).2.symm
  intro y b
  obtain ⟨n,rfl⟩ := omegaZ_cases b
  exact ⟨_,h.constant n,pair_graphOn.mpr ⟨h.constant n,
    (ev_eq (isFunc_unique (word.mp (h.sub (h.constant n))).2)
      ((at_nat _ _).mpr rfl)).symm⟩⟩

theorem lower_size (m : ModelsZFC M) (i : x ∈ reals M) :
    EqualSize M W₀ (lower M x) := by
  have h := lower_ideal m.1 i
  have a : Size M (lower M x) Ω₀ := by
    refine ⟨m.1.omega_mem,list_lower m.1 i,?_⟩
    intro β b c
    have v := (Branches.omega_card m.1)
    exact (c.chain (list_nats m.1 h) m.1
      (m.1.trans _ v.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr b)) h.mem v.1).contra m.1 v b
  exact a.bijection m h.mem h.nonempty

theorem list_bits (m : ModelsZF M) : Lists M (reals M) (space M W₀) := by
  have w := m.omega_mem
  have o := natZ_mem m 1
  let F := Stronger.Cone.digits
  have f : Fn M F := by unfold F Stronger.Cone.digits;model
  refine ⟨_,graph_mem (q := F) m (real_ideal m).mem f,?_,?_⟩
  · exact fun _ _ _ p q => (pair_graphOn.mp p).2.trans (pair_graphOn.mp q).2.symm
  intro y b
  obtain ⟨s,i⟩ := in_space.mp b
  let g := fun j => if j ∈ y then natZ 1 else natZ 0
  have z := natZ_mem m 0
  have v : Fn M g := by unfold g; model
  have k : graphOn W₀ g ∈ reals M := by
    refine word.mpr ⟨graph_mem m w v,isFunc_iff.mpr ⟨?_,?_,?_⟩⟩
    · intro r h
      obtain ⟨j,c,rfl⟩ := mem_graphOn.mp h
      exact pair_mem_prod.mpr ⟨c,by unfold g;split <;> exact natZ_in_omega _⟩
    · exact fun _ _ _ p q => (pair_graphOn.mp p).2.trans (pair_graphOn.mp q).2.symm
    exact fun j c => ⟨g j,by unfold g; split <;> exact natZ_in_omega _,pair_graphOn.mpr ⟨c,rfl⟩⟩
  refine ⟨_,k,pair_graphOn.mpr ⟨k,?_⟩⟩
  ext j
  unfold F Stronger.Cone.digits
  rw [mem_sep,pair_graphOn]
  by_cases h : j ∈ y
  · exact iff_of_true h ⟨s h,s h,(ite_eq_left h).symm⟩
  simp [g,h,natZ_inj]

theorem real_size (m : ModelsZFC M) (n : Next M Ω₀ α)
    (c : EqualSize M α.toZFSet (space M W₀)) : EqualSize M α.toZFSet (reals M) := by
  obtain ⟨_,f,⟨g,h⟩,_⟩ := c
  have d : Lists M α.toZFSet (space M W₀) := ⟨_,f,isFunc_unique g,h⟩
  have v := real_ideal m.1
  have w := m.1.omega_mem
  have p := m.1.product w w
  have q := m.1.power _ w
  have e := Star.list_power m.1 w p (packing m.1 (Branches.omega_card m.1) le_rfl).2
  have a : Size M (reals M) α := by
    refine ⟨n.mem,(d.chain e m.1 n.mem q (m.1.power _ p)).adjust (fun _ h => h) ?_,?_⟩
    · intro y i
      exact in_space.mpr ⟨(word.mp i).2.1,(word.mp i).1⟩
    intro β b t
    have l := m.1.trans _ n.mem (Ordinal.toZFSet_mem_toZFSet_iff.mpr b)
    exact Arithmetic.cantor m.1 w (((n.small _ b).chain t m.1 w l v.mem).chain
      (list_bits m.1) m.1 w v.mem q)
  exact a.bijection m v.mem v.nonempty

end
end V3Reflection
