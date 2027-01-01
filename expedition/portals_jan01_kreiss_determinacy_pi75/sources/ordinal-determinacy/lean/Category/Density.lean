import Category.Moves
import Category.Sections
namespace UniversalDet.Stronger.Category
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Classical
variable {D F G p q i j k n c x y z A B : Z}
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem common_length (a : i ∈ omegaZ) (b : j ∈ omegaZ) :
    ∃ k ∈ omegaZ, i ⊆ k ∧ j ⊆ k := by
  have o := isOrdinal_toZFSet Ordinal.omega0
  rcases (o.mem a).mem_trichotomous (o.mem b) with t|t|t
  · exact ⟨_,b,(o.mem b).subset_of_mem t,fun _ h => h⟩
  · subst i
    exact ⟨_,a,fun _ h => h,fun _ h => h⟩
  exact ⟨_,a,fun _ h => h,(o.mem a).subset_of_mem t⟩

def splice (k x y : Z) := (x ∩ k) ∪ (y \ k)

theorem splice_mem (m : ModelsZF D) (hk : k ∈ omegaZ)
    (hx : x ∈ Cantor D) (hy : y ∈ Cantor D) : splice k x y ∈ Cantor D := by
  have a := (mem_powers.mp hx).1
  have b := (mem_powers.mp hy).1
  have t := m.trans _ m.omega_mem hk
  have old : Fn D (fun _ => splice k x y) := by unfold splice; uniform
  refine mem_powers.mpr ⟨old.val t,?_⟩
  intro i h
  rcases mem_union.mp h with r|r
  · exact (mem_powers.mp hx).2 (mem_inter.mp r).1
  exact (mem_powers.mp hy).2 (mem_sdiff.mp r).1

theorem splice_lo (h : i ∈ k) : i ∈ splice k x y ↔ i ∈ x := by
  simp [splice,h]

theorem splice_hi (h : i ∉ k) : i ∈ splice k x y ↔ i ∈ y := by
  simp [splice,h]

theorem dense (m : ModelsZF D) (F : Z) (hi : i ∈ omegaZ) :
    Dense D (Available D F (history D i)) := by
  intro n hn x hx y hy
  have o := isOrdinal_toZFSet Ordinal.omega0
  obtain ⟨l,hl⟩ := omegaZ_cases (hd_mem m hi)
  have len : lengthOf (history D i) = natZ l := by
    rw [hl]
    ext a
    rw [lengthOf,mem_sep]
    constructor
    · rintro ⟨_,_,_,e⟩
      exact (pair_graphOn.mp e).1
    intro h
    have ah := o.subset_of_mem (hd_mem m hi) h
    have t : digit D (tl D i) a ∈ omegaZ := least_nat sep_subset
    exact ⟨ah,_,t,pair_graphOn.mpr ⟨h,rfl⟩⟩
  obtain ⟨k,hk,s,e⟩ := common_length hn (natZ_in_omega (l+1))
  obtain ⟨c,hc,w,r,t⟩ := code m hk hx hy
  let z := reply F (history D i) c
  have hz : z ∈ omegaZ := reply_mem _ _ _
  obtain ⟨j,hj,b,d⟩ := common_length hk (hd_mem m hz)
  have a := splice_mem m hk hx (sample_mem m hz)
  have f := splice_mem m hk hy (other_mem m hz)
  refine ⟨_,hj,_,a,_,f,fun _ h => b (s h),fun _ h => (splice_lo (s h)).symm,
    fun _ h => (splice_lo (s h)).symm,?_⟩
  intro u _ pu v _ pv
  refine ⟨_,hc,?_⟩
  unfold Good
  rw [w,len]
  refine ⟨e (natZ_lt.mpr (Nat.lt_succ_self _)),?_,?_⟩
  · intro a h
    exact ⟨(r _ h).symm.trans ((splice_lo h).symm.trans (pu _ (b h))),
      (t _ h).symm.trans ((splice_lo h).symm.trans (pv _ (b h)))⟩
  intro a h g
  exact ⟨(splice_hi g).symm.trans (pu _ (d h)),(splice_hi g).symm.trans (pv _ (d h))⟩

theorem exchange {P : Z → Z → Prop} (h : Dense D (fun x y => P x y)) : Dense D (fun y x => P x y) := by
  intro n hn x hx y hy
  obtain ⟨l,a,u,b,v,c,d,e,f,g⟩ := h n hn y hy x hx
  exact ⟨_,a,_,c,_,b,d,f,e,fun x hx t y hy k => g y hy k x hx t⟩

end
end UniversalDet.Stronger.Category
