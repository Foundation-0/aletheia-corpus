import Foundations.PovedaInside

/-! Build a countable sequence of levels above a given transitive
base. Three power steps suffice for each restricted function graph.
The union stays below any specified higher supercompact. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}

def PowerStep (M x y : Z) := ∀ z ∈ M, z ∈ y ↔ ∀ a ∈ z, a ∈ x

theorem power_iff (m : ModelsZF M) (hy : y ∈ M) : PowerStep M x y ↔ y = ambient M x := by
  constructor
  · intro h
    ext z
    constructor
    · intro k
      have a := m.trans _ hy k
      exact mem_inter.mpr ⟨mem_powerset.mpr (fun _ e => (h _ a).mp k _ e),a⟩
    intro k
    obtain ⟨l,a⟩ := mem_inter.mp k
    exact (h _ a).mpr (fun _ e => mem_powerset.mp l e)
  rintro rfl z hz
  rw [ambient,mem_inter,mem_powerset,and_iff_left hz]
  exact ⟨fun k _ => fun e => k e,fun h _ => h _⟩

theorem power_walk (m : ModelsZFC M) (sc : SupercompactIn M δ) (hx : X ∈ rankIn M δ) :
    ∃ v : ℕ → Z, seqZ v ∈ M ∧ (∀ i, v i ∈ rankIn M δ) ∧ v 0 = X ∧
      ∀ i, v (i+1) = ambient M (v i) := by
  let K := rankIn M δ
  have d := Magidor.cut m.1 sc
  have hk := m.1.rank_mem sc.2.1.1
  let R := filterPairs (prod K K) (PowerStep M)
  have h : R ∈ M := by
    apply table_mem m.1 (m.1.product hk hk) ![] (fun i => i.elim0) _
      (fun W u => PowerStep W (u (some none)) (u none))
    · unfold PowerStep
      firstOrder
    exact fun _ _ _ _ _ _ => Iff.rfl
  obtain ⟨f,hf,e,k⟩ := Foundation.dependent_choice m.1 m.2 hk h (by
    intro y hy
    have l := d.power _ hy
    rw [Simulation.power_eq hy] at l
    exact ⟨_,l,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hy,l⟩,(power_iff m.1 (low l)).mpr rfl⟩⟩)
    ⟨X,hx⟩
  exact ⟨fun i => (f i).val,hf,fun i => (f i).property,congrArg Subtype.val e,
    fun i => (power_iff m.1 (low (f (i+1)).property)).mp (pair_filterPairs.mp (k i)).2⟩

theorem power_order (m : ModelsZF M) (hx : X ∈ M) (v : X.IsTransitive) :
    X ⊆ ambient M X ∧ (ambient M X).IsTransitive := by
  have s := lower m hx v
  exact ⟨s,fun _ h _ k => s (mem_powerset.mp (mem_inter.mp h).1 k)⟩

theorem pair_level (m : ModelsZF M) (hx : X ∈ M) :
    prod X X ⊆ ambient M (ambient M X) := by
  intro z hz
  obtain ⟨x,h,y,k,rfl⟩ := mem_prod.mp hz
  have a := m.trans _ hx h
  have b := m.trans _ hx k
  refine mem_inter.mpr ⟨mem_powerset.mpr ?_,m.ordered a b⟩
  intro p hp
  have t : p = ({x} : Z) ∨ p = ({x,y} : Z) := mem_pair.mp hp
  rcases t with rfl|rfl
  · exact mem_inter.mpr ⟨mem_powerset.mpr (fun _ q => (mem_singleton.mp q).symm ▸ h),m.sing a⟩
  exact mem_inter.mpr ⟨mem_powerset.mpr (fun _ q =>
    (mem_pair.mp q).elim (fun e => e.symm ▸ h) (fun e => e.symm ▸ k)),m.pair _ a _ b⟩

theorem range_small (m : ModelsZF M) (sc : SupercompactIn M δ)
    {v : ℕ → Z} (h : seqZ v ∈ M) (k : ∀ i, v i ∈ rankIn M δ) :
    ZFSet.range v ∈ rankIn M δ := by
  let f : Play (Letter (rankIn M δ)) := fun i => ⟨_,k i⟩
  have e : ZFSet.range v = values omegaZ (rankIn M δ) (seqZ v) := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,rfl⟩ := mem_range.mp hy
      exact mem_sep.mpr ⟨k i,_,natZ_in_omega i,(seqZ_apply _ _ _).mpr rfl⟩
    intro hy
    obtain ⟨a,ha,r⟩ := (mem_sep.mp hy).2
    obtain ⟨i,rfl⟩ := omegaZ_cases ha
    exact mem_range.mpr ⟨_,(seqZ_apply _ _ _).mp r⟩
  rw [e]
  exact Magidor.bounded_image m sc (Magidor.cut m sc).omega_mem h (isFunc_unique (play_isFunc f))
    (values_mem m m.omega_mem (m.rank_mem sc.2.1.1) h) (fun _ t => mem_sep.mp t)


theorem levels_above (m : ModelsZFC M) (sc : SupercompactIn M δ)
    (hx : X ∈ rankIn M δ) (t : X.IsTransitive) (zero : (∅ : Z) ∈ X) :
    ∃ U ∈ rankIn M δ, U.IsTransitive ∧ X ⊆ U ∧ Levels M U := by
  obtain ⟨v,h,k,f,e⟩ := power_walk m sc hx
  let J := ZFSet.range v
  let U := ⋃₀ J
  have hj := range_small m.1 sc h k
  have hu := (Magidor.cut m.1 sc).union _ hj
  have tr (i : ℕ) : (v i).IsTransitive := by
    induction i with
    | zero => rwa [f]
    | succ i ih =>
      rw [e]
      exact (power_order m.1 (low (k i)) ih).2
  have inc (i : ℕ) : v i ⊆ v (i+1) := by
    rw [e]
    exact (power_order m.1 (low (k i)) (tr i)).1
  have sub : X ⊆ U := fun _ a => chain_iff.mpr ⟨0,by rwa [f]⟩
  have two : ∀ x ∈ U, ∀ y ∈ U, ∃ i, x ∈ v i ∧ y ∈ v i := by
    intro x a y b
    obtain ⟨i,l⟩ := chain_iff.mp a
    obtain ⟨j,r⟩ := chain_iff.mp b
    exact ⟨_,chain_mono inc (le_max_left i j) l,chain_mono inc (le_max_right i j) r⟩
  have p (i : ℕ) : prod (v i) (v i) ⊆ v (i+2) := by
    rw [e (i+1),e i]
    exact pair_level m.1 (low (k i))
  refine ⟨_,hu,?_,sub,low hu,sub zero,?_,J,?_,?_,?_⟩
  · intro x a y b
    obtain ⟨i,l⟩ := chain_iff.mp a
    exact chain_iff.mpr ⟨i,tr i _ l b⟩
  · intro z hz
    obtain ⟨x,a,y,b,rfl⟩ := mem_prod.mp hz
    obtain ⟨i,l,r⟩ := two _ a _ b
    exact chain_iff.mpr ⟨_,p i (pair_mem_prod.mpr ⟨l,r⟩)⟩
  · have d : J ⊆ U := by
      intro x a
      obtain ⟨i,rfl⟩ := mem_range.mp a
      refine chain_iff.mpr ⟨i+1,?_⟩
      rw [e]
      exact mem_inter.mpr ⟨mem_powerset.mpr (fun _ h => h),low (k i)⟩
    let u : Play (Letter J) := fun i => ⟨_,mem_range.mpr ⟨i,rfl⟩⟩
    refine count_of_lists m.1 (low hj) d ⟨_,h,isFunc_unique (play_isFunc u),?_⟩
    intro y hy
    obtain ⟨i,rfl⟩ := mem_range.mp hy
    exact ⟨_,natZ_in_omega i,(seqZ_apply _ _ _).mpr rfl⟩
  · intro x a y b
    obtain ⟨i,l,r⟩ := two _ a _ b
    exact ⟨_,mem_range.mpr ⟨i,rfl⟩,l,r⟩
  intro T a F hf
  obtain ⟨i,rfl⟩ := mem_range.mp a
  refine chain_iff.mpr ⟨i+3,?_⟩
  rw [e (i+2)]
  exact mem_inter.mpr ⟨mem_powerset.mpr (fun _ r => p i (mem_inter.mp r).2),
    m.1.intersection hf (m.1.product (low (k i)) (low (k i)))⟩

end
end UniversalDet.Foundations.Poveda
