import UniversalDet.SearchIntersection

/-!
# Internal countable subsets and the club test

Here a countable set may be finite or empty. Every countability witness
and every chain used by the club definition belongs to M.
-/
namespace UniversalDet.Search.Code.Small
noncomputable section
open ZFSet
local notation "P₂" => ZFSet.pair
variable {M U a x C : Z}

theorem countable_parts (ha : a ∈ CountableIn M U) : a ∈ M ∧ a ⊆ U :=
  let h := mem_inter.mp (mem_sep.mp ha).1
  ⟨h.2,mem_powerset.mp h.1⟩

theorem enumerates (ha : a ∈ CountableIn M U) (ne : a.Nonempty) :
    ∃ p : Play (El U), old M p ∧ filterZ (Set.range p) = a := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨f,hf,fn,surj⟩ := (mem_sep.mp ha).2.resolve_left (fun h => h ⟨x,hx,rfl⟩)
  have sub := (countable_parts ha).2
  have h' : IsFunc omegaZ U f := by
    refine ⟨?_,fn.2⟩
    intro z hz
    obtain ⟨i,hi,y,hy,rfl⟩ := mem_prod.mp (fn.1 hz)
    exact pair_mem_prod.mpr ⟨hi,sub hy⟩
  obtain ⟨p,rfl⟩ := isFunc_iff_play.mp h'
  refine ⟨p,hf,(fills_iff p sub).mp ?_⟩
  exact fun _ _ => ⟨surj _,fun ⟨_,_,e⟩ => (pair_mem_prod.mp (fn.1 e)).2⟩

def Prepend (ω U zero x f z : Z) :=
  ∃ i ∈ ω, ∃ y ∈ U, z = P₂ i y ∧
    ((i = zero ∧ y = x) ∨ ∃ k ∈ ω, Succ k i ∧ P₂ k y ∈ f)

def prepend (x : El U) (p : Play (El U)) : Play (El U)
  | 0 => x
  | n+1 => p n

theorem prepend_mem (m : ModelsZF M) (hu : U ∈ M)
    (x : El U) (p : Play (El U)) (hp : old M p) : old M (prepend x p) := by
  have eq : playZ (prepend x p) = (prod omegaZ U).sep
      (Prepend omegaZ U (natZ 0) x.val (playZ p)) := by
    ext z
    constructor
    · intro h
      obtain ⟨n,rfl⟩ := mem_range.mp h
      have hx := (prepend x p n).property
      refine mem_sep.mpr ⟨pair_mem_prod.mpr ⟨natZ_in_omega _,hx⟩,
        _,natZ_in_omega _,_,hx,rfl,?_⟩
      cases n with
      | zero => exact .inl ⟨rfl,rfl⟩
      | succ n => exact .inr ⟨_,natZ_in_omega n,(succ_iff n _).mpr rfl,(at_nat p n).mpr rfl⟩
    · intro h
      obtain ⟨i,_,y,_,rfl,k⟩ := (mem_sep.mp h).2
      rcases k with ⟨rfl,rfl⟩|⟨l,hl,hk,e⟩
      · exact (at_nat (prepend x p) 0).mpr rfl
      · obtain ⟨n,rfl⟩ := omegaZ_cases hl
        obtain rfl := (succ_iff n _).mp hk
        exact (at_nat (prepend x p) (n+1)).mpr ((at_nat p n).mp e)
  have e : Expressible (fun _ (v : Option (Fin 5) → Z) =>
      Prepend (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4)) (v none)) := by
    unfold Prepend Succ
    firstOrder
  unfold old
  rw [eq]
  exact e.sep m (m.product m.omega_mem hu) ![omegaZ,U,natZ 0,x.val,playZ p] (by
    intro i; fin_cases i
    · exact m.omega_mem
    · exact hu
    · exact natZ_mem m 0
    · exact m.trans _ hu x.property
    · exact hp)

theorem adjoin_countable (m : ModelsZF M) (hu : U ∈ M)
    (ha : a ∈ CountableIn M U) (hx : x ∈ U) : insert x a ∈ CountableIn M U := by
  obtain ⟨hm,sub⟩ := countable_parts ha
  have xm := m.trans _ hu hx
  refine mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr ?_,m.adjoin xm hm⟩,.inr ?_⟩
  · intro z hz
    exact (mem_insert_iff.mp hz).elim (fun e => e.symm ▸ hx) (fun k => sub k)
  by_cases ne : a.Nonempty
  · obtain ⟨p,hp,eq⟩ := enumerates ha ne
    let q := prepend ⟨x,hx⟩ p
    have val (n : ℕ) : (q n).val ∈ insert x a := by
      cases n with
      | zero => exact mem_insert _ _
      | succ n =>
        apply mem_insert_of_mem
        rw [← eq]
        exact (filterZ_mem _ (p n).property).mpr ⟨n,rfl⟩
    refine ⟨_,prepend_mem m hu ⟨x,hx⟩ p hp,⟨?_,(play_isFunc q).2⟩,?_⟩
    · intro z hz
      obtain ⟨n,rfl⟩ := mem_range.mp hz
      exact pair_mem_prod.mpr ⟨natZ_in_omega _,val n⟩
    · intro y hy
      rcases mem_insert_iff.mp hy with rfl|h
      · exact ⟨_,natZ_in_omega 0,(at_nat q 0).mpr rfl⟩
      have mem := (filterZ_mem (Set.range p) (sub h)).mp (eq.symm ▸ h)
      obtain ⟨n,r⟩ := mem
      exact ⟨_,natZ_in_omega (n+1),(at_nat q _).mpr (congrArg Subtype.val r)⟩
  · have singleton (y : Z) (hy : y ∈ insert x a) : y = x :=
      (mem_insert_iff.mp hy).resolve_right (fun h => ne ⟨_,h⟩)
    refine ⟨_,m.product m.omega_mem (m.adjoin xm hm),⟨fun _ h => h,?_⟩,?_⟩
    · intro i hi
      exact ⟨x,pair_mem_prod.mpr ⟨hi,mem_insert _ _⟩,
        fun _ h => singleton _ (pair_mem_prod.mp h).2⟩
    exact fun _ hy => ⟨_,natZ_in_omega 0,pair_mem_prod.mpr ⟨natZ_in_omega 0,hy⟩⟩

structure ClosedUnbounded (M U C : Z) : Prop where
  member : C ∈ M
  domain : C ⊆ CountableIn M U
  cofinal : ∀ a ∈ CountableIn M U, ∃ b ∈ C, a ⊆ b
  closed : ∀ w : ℕ → Z, seqZ w ∈ M → (∀ n, w n ∈ C) →
    (∀ n, w n ⊆ w (n+1)) → ⋃₀ (ZFSet.range w) ∈ C

theorem ClosedUnbounded.usable (m : ModelsZF M) (hu : U ∈ M) (ne : U.Nonempty)
    (h : ClosedUnbounded M U C) : C ∈ clubs M U := by
  have step (a) (ha : a ∈ CountableIn M U) (z) (hz : z ∈ U) :
      ∃ b ∈ C, a ⊆ b ∧ z ∈ b := by
    obtain ⟨b,hb,sub⟩ := h.cofinal _ (adjoin_countable m hu ha hz)
    exact ⟨b,hb,fun _ k => sub (mem_insert_of_mem _ k),sub (mem_insert _ _)⟩
  refine ⟨h.domain,h.member,fun _ k => (countable_parts (h.domain k)).2,?_,
    fun a ha => step a (h.domain ha),fun _ k => enumerates (h.domain k),?_⟩
  · obtain ⟨z,hz⟩ := ne
    have e : (∅ : Z) ∈ CountableIn M U :=
      mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr (fun _ k => (notMem_empty _ k).elim),m.empty⟩,
        .inl (fun ⟨_,k,_⟩ => notMem_empty _ k)⟩
    obtain ⟨b,hb,_,k⟩ := step _ e z hz
    exact ⟨b,hb,z,k⟩
  · intro L hl hc inc
    let w := fun n => filterZ (L n)
    have sub (n : ℕ) : w n ⊆ w (n+1) := by
      intro z hz
      have u := sep_subset hz
      exact (filterZ_mem _ u).mpr (inc n ((filterZ_mem _ u).mp hz))
    have eq : filterZ (⋃ n, L n) = ⋃₀ (ZFSet.range w) := by
      ext z
      constructor
      · intro hz
        have hu' := sep_subset hz
        obtain ⟨n,k⟩ := Set.mem_iUnion.mp ((filterZ_mem _ hu').mp hz)
        exact mem_sUnion.mpr ⟨_,mem_range.mpr ⟨n,rfl⟩,(filterZ_mem _ hu').mpr k⟩
      · intro hz
        obtain ⟨a,ha,k⟩ := mem_sUnion.mp hz
        obtain ⟨n,rfl⟩ := mem_range.mp ha
        have hu' := sep_subset k
        exact (filterZ_mem _ hu').mpr (Set.mem_iUnion.mpr ⟨n,(filterZ_mem _ hu').mp k⟩)
    change filterZ (⋃ n, L n) ∈ C
    rw [eq]
    exact h.closed w hl hc sub

end
end UniversalDet.Search.Code.Small
