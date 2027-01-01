import V3Invariant.Escape
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

/-- Node codes are the ordered pair of the two finite graphs. An existential
    bound lets us test products with differently sized label alphabets. -/
def Prj (M X T x : Z) :=
  ∃ w ∈ M, Seed.Omega w ∧ IsFunc w X x ∧ ∃ Ω ∈ M, ∃ u ∈ M, IsFunc w Ω u ∧
    ∀ n ∈ w, ∃ s ∈ M, ∃ t ∈ M, Cut X n x s ∧ Cut Ω n u t ∧ pair s t ∈ T

theorem prj_code {ι : Type} (X T x : ι) :
    Expressible (fun M (v : ι → Z) => Prj M (v X) (v T) (v x)) := by
  unfold Prj Cut
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  firstOrder

def Path (T : Z) (x : Play (El X)) (u : Play (El Ω)) :=
  ∀ n, pair (initial x n) (initial u n) ∈ T

theorem path_prj (m : ModelsZF M) (hx : X ∈ M) (ho : Ω ∈ M)
    {x : Play (El X)} {u : Play (El Ω)} (b : Path T x u) (h : old M u) :
    Prj M X T (playZ x) := by
  refine ⟨_,m.omega_mem,Seed.omega_iff.mpr rfl,play_isFunc x,_,ho,_,h,play_isFunc u,?_⟩
  intro n hn
  obtain ⟨i,rfl⟩ := omegaZ_cases hn
  exact ⟨_,initial_in m hx x i,_,initial_in m ho u i,
    (cut_play _ _).mpr rfl,(cut_play _ _).mpr rfl,b i⟩

theorem prj_path {x : Play (El X)} (h : Prj M X T (playZ x)) :
    ∃ Ω ∈ M, ∃ u : Play (El Ω), old M u ∧ Path T x u := by
  obtain ⟨w,_,e,_,Ω,ho,u,hu,f,d⟩ := h
  obtain rfl := Seed.omega_iff.mp e
  obtain ⟨p,rfl⟩ := isFunc_iff_play.mp f
  refine ⟨Ω,ho,p,hu,fun n=>?_⟩
  obtain ⟨s,_,t,_,a,b,k⟩ := d _ (natZ_in_omega n)
  rwa [initial,initial,(cut_play _ _).mp a,(cut_play _ _).mp b]

theorem prj_iff (m : ModelsZF M) (hx : X ∈ M) (ho : Ω ∈ M)
    (t : tree (El X × El Ω)) (x : Play (El X)) :
    Prj M X (treeZ t) (playZ x) ↔ Projects t (Tracks M Ω) x := by
  constructor
  · intro h
    obtain ⟨Θ,_,p,hp,b⟩ := prj_path h
    have y : IsFunc omegaZ Ω (playZ p) := by
      refine ⟨?_,(play_isFunc p).2⟩
      intro z hz
      obtain ⟨n,k⟩ := (union_initial p z).mp hz
      obtain ⟨⟨l,_⟩,e⟩ := mem_range.mp (b n)
      have r := (pair_inj.mp e).2
      rw [← r] at k
      exact pos_subset _ k
    obtain ⟨u,e⟩ := isFunc_iff_play.mp y
    refine ⟨u,show playZ u ∈ M by rwa [e],fun n=>?_⟩
    have q : initial u n = initial p n := by
      have a : Cut Θ (natZ n) (playZ p) (initial u n) := by
        have z := (cut_play u n (s := initial u n)).mpr rfl
        rw [e] at z
        refine ⟨⟨?_,z.1.2⟩,z.2⟩
        intro r k
        obtain ⟨i,j,c,_,rfl⟩ := mem_prod.mp (z.1.1 k)
        exact pair_mem_prod.mpr ⟨j,(pair_mem_prod.mp ((play_isFunc p).1 (z.2 _ k))).2⟩
      exact ((cut_play p n).mp a).symm
    rw [← mem_treeZ,initial_pair,q]
    exact b n
  rintro ⟨u,h,b⟩
  refine path_prj m hx ho (u:=u) (fun n=>?_) h
  rw [← initial_pair,mem_treeZ]
  exact b n

def widen (h : Ω ⊆ Θ) (u : Play (El Ω)) : Play (El Θ) := fun n => ⟨_,h (u n).property⟩

theorem widen_initial (h : Ω ⊆ Θ) (u : Play (El Ω)) (n : ℕ) :
    initial (widen h u) n = initial u n := by
  ext z
  simp [initial,posZ_mem_iff,prefixAt,widen]

theorem path_joint (m : ModelsZFC M) (hx : X ∈ M) (ho : Ω ∈ M) (hj : A ∈ M)
    (ht : T ∈ M) (hu : U ∈ M)
    {x : Play (El X)} {u v : Play (El Ω)} (guard : ∀ a ∈ A, playZ x ⊆ a)
    (a : Path T x u) (b : Path U x v) :
    ∃ y : Play (El X), old M y ∧ Prj M X T (playZ y) ∧ Prj M X U (playZ y) ∧
      ∀ a ∈ A, playZ y ⊆ a := by
  let S := Space T U
  have hs : S ∈ M := m.1.product m.1.omega_mem (m.1.product ht hu)
  let d : Play (El S) := fun n => ⟨ribbon x u v n,
    pair_mem_prod.mpr ⟨natZ_in_omega _,pair_mem_prod.mpr ⟨a n,b n⟩⟩⟩
  have step (n : ℕ) : pair (d n).val (d (n+1)).val ∈ Edges M S X Ω A :=
    (edges_iff _ _).mpr (ribbon_edge m.1 hx ho x u v guard n)
  obtain ⟨f,hf,h0,h⟩ := chain_reflection m.1 m.2 hs (edges_in m.1 hs hx ho hj) d step
  have start : ∃ s t z, (f 0).val = mark (natZ 0) s t z := by
    rw [h0]
    exact ⟨_,_,_,rfl⟩
  obtain ⟨y,p,q,hr,hg⟩ := decode_chain f (fun i => (edges_iff _ _).mp (h i)) start
  obtain ⟨hy,hp,hq⟩ := old_ribbon m.1 hx ho f hf y p q hr
  have mem (n : ℕ) : pair (initial y n) (initial p n) ∈ T ∧
      pair (initial y n) (initial q n) ∈ U := by
    have hmem := (f n).property
    rw [hr n] at hmem
    exact pair_mem_prod.mp (pair_mem_prod.mp hmem).2
  exact ⟨y,hy,path_prj m.1 hx ho (fun n=>(mem n).1) hp,
    path_prj m.1 hx ho (fun n=>(mem n).2) hq,hg⟩

theorem reflect_section (m : ModelsZFC M) (hx : X ∈ M) (ho : Ω ∈ M) (ht : T ∈ M)
    {x : Play (El X)} {u : Play (El Ω)} (h : old M x) (b : Path T x u) :
    Prj M X T (playZ x) := by
  have g (a : Z) (ha : a ∈ ({playZ x} : Z)) : playZ x ⊆ a := by rw [mem_singleton.mp ha]
  obtain ⟨y,_,q,_,f⟩ := path_joint m hx ho (m.1.sing h) ht ht g b b
  have e : y = x := by
    funext n
    exact Subtype.ext ((at_nat x n).mp
      (f _ (mem_singleton.mpr rfl) ((at_nat y n).mpr rfl))).symm
  exact e ▸ q

theorem reflect_product (m : ModelsZFC M) (hx : X ∈ M) (ho : Ω ∈ M) (he : Θ ∈ M)
    (ht : T ∈ M) (hu : U ∈ M)
    {x : Play (El X)} {u : Play (El Ω)} {v : Play (El Θ)} (a : Path T x u) (b : Path U x v) :
    ∃ y : Play (El X), old M y ∧ Prj M X T (playZ y) ∧ Prj M X U (playZ y) := by
  have l : Ω ⊆ Ω ∪ Θ := fun _ h=>mem_union.mpr (.inl h)
  have r : Θ ⊆ Ω ∪ Θ := fun _ h=>mem_union.mpr (.inr h)
  have k : Ω ∪ Θ ∈ M := by rw [← sUnion_pair]; exact m.1.union _ (m.1.pair _ ho _ he)
  obtain ⟨y,h,p,q,_⟩ := path_joint m hx k m.1.empty ht hu
    (x:=x) (u:=widen l u) (v:=widen r v) (fun _ h=>(notMem_empty _ h).elim)
    (fun n=>by rw [widen_initial]; exact a n) (fun n=>by rw [widen_initial]; exact b n)
  exact ⟨y,h,p,q⟩

end
end V3Invariant
