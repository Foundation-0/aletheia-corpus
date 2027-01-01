import Continuum.WorldEnumeration
namespace CanonicalContinuum.Long
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Referee
noncomputable section
variable {M N V D K B X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ρ μ : UniversalDet.Ord} {ι : Type}
local notation "Λ" => κ.toZFSet
local notation "Κ" => ρ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {E₀ : Expanded} {L₀ : Language}
local notation "J₀" => E₀.carrier
local notation "K₀" => world V J₀ I
open CanonicalContinuum.Definition
variable {π : Z → Prop} {n : ℕ} {C : Z}
variable {C₁ C₂ D₁ D₂ q₁ q₂ c d e f g h w : Z}
local notation "Y₀" => lists V I X

theorem decode (m : ModelsZF M) (v : ModelsZFC V) (s : M ⊆ V)
    (i : I ∈ M) (x : X ∈ M) (a : A ∈ M) (l : Lists M S A) (t : S ∈ M)
    (closed : ∀ g ∈ V, IsFunc I S g → g ∈ M) (f : F ∈ V) (p : IsFunc I X F) (j : X ⊆ A) :
    F ∈ M := by
  obtain ⟨G,g,w,r⟩ := l
  let R := filterPairs (prod I S) fun b z => ∃ y ∈ A, pair b y ∈ F ∧ pair z y ∈ G
  have z : R ∈ V := by
    let c := fun n : Fin 3 => some (some (some n))
    have e : Expressible (fun _ (u : Three (Fin 3) → Z) =>
      ∃ y ∈ u (c 0), pair (u (some none)) y ∈ u (c 1) ∧ pair (u none) y ∈ u (c 2)) := by firstOrder
    exact filter_in v.1 (v.1.product (s i) (s t)) e (show InModel V ![A,F,G] by
      intro n; fin_cases n; exact s a; exact f; exact s g) (fun _ _ _ => Iff.rfl)
  have cover (b) (k : b ∈ I) : ∃ y ∈ S, pair b y ∈ R := by
    obtain ⟨y,h,d⟩ := (isFunc_iff.mp p).2.2 _ k
    obtain ⟨q,u,c⟩ := r _ (j h)
    exact ⟨q,u,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨k,u⟩,y,j h,d,c⟩⟩
  obtain ⟨H,h,fn,b⟩ := Omega.select v (s i) (s t) z cover
  have e : F = Iteration.compose I S X H G := by
    ext y
    constructor
    · intro d
      obtain ⟨u,k,y,a',rfl⟩ := mem_prod.mp (p.1 d)
      obtain ⟨q,t',z'⟩ := (isFunc_iff.mp fn).2.2 _ k
      obtain ⟨_,_,_,p',g'⟩ := pair_filterPairs.mp (b z')
      obtain rfl := isFunc_unique p d p'
      exact pair_mem_sep.mpr ⟨k,a',q,t',z',g'⟩
    intro d
    obtain ⟨u,_,y,_,rfl,_,_,h',t'⟩ := mem_pairSep.mp d
    obtain ⟨_,_,_,p',g'⟩ := pair_filterPairs.mp (b h')
    obtain rfl := w t' g'
    exact p'
  rw [e]
  exact m.compose_mem i t x (closed H h fn) g

theorem rank_enumeration (v : ModelsZF V) (c : Setup V J₀ Κ)
    (h : Search.Code.Describes L₀ V E₀) (o : ∀ i : UniversalDet.Ord, i.toZFSet ∈ V → i.toZFSet ∈ J₀)
    (m : ModelsZF (world V J₀ Κ)) (l : Ω₀ ≤ ρ) (a : A₀ ∈ V) :
    ∃ β : UniversalDet.Ord, β.toZFSet ∈ V ∧ Lists (world V J₀ Κ)
      (lists V Κ (rankIn J₀ β)) (rankIn (world V J₀ Κ) α) := by
  obtain ⟨γ,k,w⟩ := capture c h (v.rank_mem a)
  exact enumerate c o m l (m.rank_mem (c.world_ord a)) k
    (fun _ i => w _ (rankIn_iff.mpr ⟨subset (rankIn_iff.mp i).1,(rankIn_iff.mp i).2⟩)
      (rankIn_iff.mp i).1)

theorem closed (v : ModelsZFC V) (c : Setup V J₀ Κ)
    (h : Search.Code.Describes L₀ V E₀) (o : ∀ i : UniversalDet.Ord, i.toZFSet ∈ V → i.toZFSet ∈ J₀)
    (m : ModelsZF (world V J₀ Κ)) (l : Ω₀ ≤ ρ) : ListsFrom (world V J₀ Κ) V ρ := by
  have i := c.world_ord c.width
  refine ⟨m,v,subset,i,l,?_⟩
  intro F f p
  have d := v.1.rankOrdinal (v.1.union _ (v.1.union _ f))
  have a := m.rank_mem (c.world_ord d)
  obtain ⟨β,b,w⟩ := rank_enumeration v.1 c h o m l d
  have q : IsFunc Κ (rankIn (world V J₀ Κ) (⋃₀ ⋃₀ F).rank) F := by
    refine ⟨?_,p.2⟩
    intro z j
    obtain ⟨i,u,y,k,rfl⟩ := mem_prod.mp (p.1 j)
    exact pair_mem_prod.mpr ⟨u,rankIn_iff.mpr ⟨k,rank_lt_of_mem (beneath j)⟩⟩
  have t := part_in b (c.family_in b)
  exact decode m v subset i a a w t
    (fun _ y r => array_closed m v.1 subset i l (part_in b (c.rank_in b)) t y r)
    f q (fun _ j => j)

theorem list_models (v : ModelsZFC V) (a : Next V Ω₀ α) (b : Next V α β) :
    ListsFrom (listModel V α) V α ∧ ListsFrom (listModel V β) V β := by
  have o (i : UniversalDet.Ord) (k : i.toZFSet ∈ V) := Berkeley.ordinals v.1 k (isOrdinal_toZFSet _)
  obtain ⟨p,q⟩ := zf v.1 a b
  have l := (a.above v.1 v.1.omega_mem).le
  exact ⟨closed v (auxiliary v.1 a.mem) (Berkeley.describes v.1) o p l,
    closed v (auxiliary v.1 b.mem) (Berkeley.describes v.1) o q (l.trans (b.above v.1 a.mem).le)⟩

end
end CanonicalContinuum.Long
