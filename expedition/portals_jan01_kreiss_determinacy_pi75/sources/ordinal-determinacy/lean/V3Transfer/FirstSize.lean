import V3Transfer.Codes
namespace V3Transfer
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Limit.Packing
open UniversalDet.Measure UniversalDet.TA UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Collapse
open UniversalDet.Boundary
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Λ" => κ.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {Z₁ Z₂ Z₃ Z₄ : Z}

variable {ι : UniversalDet.Ord}
local notation "L₁" => ι.toZFSet
local notation "D₁" => δ.toZFSet
local notation "P₀" => CanonicalContinuum.Collapse.conditions B L₁ D₁
local notation "A₁" => extension B G
local notation "C₁" => extension A₁ H
local notation "I₁" => Tag.vertices B β
local notation "R₁" => Tag.relation B β
local notation "P₁" => poset A₁ I₁ R₁ κ.toZFSet I₁
local notation "S₁" => inclusion P₁
open CanonicalContinuum.Definition CanonicalContinuum.Recovery

local notation "J₀" => insert omegaZ omegaZ
local notation "K₀" => prod omegaZ J₀
local notation "F₀" => powers B (prod omegaZ L₁)

def Chart (I a F : Z) := (∀ y ∈ a, ∃ i ∈ omegaZ, pair i y ∈ F) ∧
  ∀ i ∈ omegaZ, ∀ x ∈ I, ∀ y ∈ I, pair i x ∈ F → pair i y ∈ F → x = y

theorem charts (u : StageOne B ι δ G) :
    ∃ H ∈ B, IsFunc L₁ F₀ H ∧ ∀ a F, pair a F ∈ H → Chart L₁ a F := by
  have m := u.ground.1
  have h := u.source.mem
  have w := m.omega_mem
  refine choose u.ground h (m.power _ (m.product w h)) (f := Chart L₁) (by unfold Pred₂ Chart; zf) ?_
  intro a t
  obtain ⟨α,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp t
  obtain ⟨F,f,j,z⟩ := u.source.small _ l
  have y := m.product w h
  refine ⟨_,mem_powers.mpr ⟨inter_in m f y,fun _ p => (mem_inter.mp p).2⟩,?_,
    fun _ _ _ _ _ _ i k => j (mem_inter.mp i).1 (mem_inter.mp k).1⟩
  intro x n
  obtain ⟨i,k,q⟩ := z _ n
  exact ⟨_,k,mem_inter.mpr ⟨q,pair_mem_prod.mpr ⟨k,sub l.le n⟩⟩⟩

def codeRow (I D Y F E p i j : Z) := ∃ x ∈ I, ∃ y ∈ D, ∃ A ∈ Y,
  pair i x ∈ F ∧ pair x y ∈ p ∧ pair y A ∈ E ∧ (j = omegaZ ∨ j ∈ A)

def coded (I D Y F E p X : Z) := ∀ i ∈ omegaZ, ∀ j ∈ J₀,
  pair i j ∈ X ↔ codeRow I D Y F E p i j

theorem code_one (c : Chart I a F) (y : Y ⊆ powers B omegaZ)
    (g : IsFunc D Y E) (r : CanonicalContinuum.Collapse.One D E)
    (v : p ∈ CanonicalContinuum.Collapse.conditions B I D) (w : q ∈ CanonicalContinuum.Collapse.conditions B I D)
    (h : BoundedAt I D p a) (l : coded I D Y F E p X) (k : coded I D Y F E q X) :
    p ⊆ q := by
  have f := (mem_sep.mp v).2.1
  have f' := (mem_sep.mp w).2.1
  intro z b
  obtain ⟨u,s,t,j,rfl⟩ := mem_prod.mp ((in_space.mp (mem_sep.mp v).1).1 b)
  obtain ⟨i,i₀,m⟩ := c.1 _ (h _ s _ j b)
  obtain ⟨A,a₀,d⟩ := (isFunc_iff.mp g).2.2 _ j
  have marker : omegaZ ∈ J₀ := mem_insert _ _
  have n : pair i omegaZ ∈ X := (l _ i₀ _ marker).mpr ⟨_,s,_,j,_,a₀,m,b,d,.inl rfl⟩
  obtain ⟨u',s',t',j',A',a',m',b',d',_⟩ := (k _ i₀ _ marker).mp n
  obtain rfl := c.2 _ i₀ _ s _ s' m m'
  have eq : A = A' := by
    apply ext_bound (mem_powers.mp (y a₀)).2 (mem_powers.mp (y a')).2
    intro z e
    have i' : z ∈ J₀ := mem_insert_iff.mpr (.inr e)
    have ne : z ≠ omegaZ := fun b => mem_irrefl _ (b ▸ e)
    constructor
    · intro g'
      obtain ⟨x,x₀,v,_,S,_,w₀,w₁,w₂,w₃⟩ := (k _ i₀ _ i').mp
        ((l _ i₀ _ i').mpr ⟨_,s,_,j,_,a₀,m,b,d,.inr g'⟩)
      obtain rfl := c.2 _ i₀ _ s _ x₀ m w₀
      obtain rfl := f' b' w₁
      obtain rfl := isFunc_unique g d' w₂
      exact w₃.resolve_left ne
    intro g'
    obtain ⟨x,x₀,v,_,S,_,w₀,w₁,w₂,w₃⟩ := (l _ i₀ _ i').mp
      ((k _ i₀ _ i').mpr ⟨_,s,_,j',_,a',m,b',d',.inr g'⟩)
    obtain rfl := c.2 _ i₀ _ s _ x₀ m w₀
    obtain rfl := f b w₁
    obtain rfl := isFunc_unique g d w₂
    exact w₃.resolve_left ne
  obtain rfl := r _ j _ j' _ d (eq.symm ▸ d')
  exact b'

theorem first_rows (u : StageOne B ι δ G) :
    Lists B (prod L₁ (powers B K₀)) P₀ := by
  have m := u.ground.1
  have h := u.source.mem
  have d := u.target.mem
  have w := m.omega_mem
  have e := m.adjoin w w
  have t := m.power _ (m.product w h)
  have y := reals_mem m
  have v := m.product w e
  have x := m.power _ v
  obtain ⟨H,b,q,r⟩ := charts u
  obtain ⟨E,z,⟨g,_⟩,l⟩ := u.target.bijection u.ground y (reals_nonempty m)
  let φ := fun (i p : Z) => ∃ a ∈ L₁, ∃ X ∈ powers B K₀, ∃ F ∈ F₀, i = pair a X ∧
    pair a F ∈ H ∧ BoundedAt L₁ D₁ p a ∧ coded L₁ D₁ (reals B) F E p X
  have enc : Pred₂ B φ := by unfold Pred₂ φ BoundedAt coded codeRow; zf
  refine list_by m (m.product h x) u.first.base.order.conditions enc ?_ ?_
  · rintro _ _ p a q' c ⟨j,_,X,_,F,_,rfl,n,s,u'⟩ ⟨j',_,X',_,F',_,m',n',s',v'⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp m'
    obtain rfl := isFunc_unique q n n'
    have i : reals B ⊆ powers B omegaZ := fun _ t => t
    ext b
    exact ⟨fun t => code_one (r _ _ n) i g l a c s u' v' t,
      fun t => code_one (r _ _ n) i g l c a s' v' u' t⟩
  intro p a
  obtain ⟨_,_,j,j₀,s⟩ := mem_sep.mp a
  have v' := m.trans _ u.first.base.order.conditions a
  obtain ⟨F,c,n⟩ := (isFunc_iff.mp q).2.2 _ j₀
  have c' := m.trans _ t c
  let X := filterPairs K₀ (codeRow L₁ D₁ (reals B) F E p)
  have i : X ∈ powers B K₀ := mem_powers.mpr
    ⟨rel_pairs m w e (by unfold Pred₂ codeRow; zf),fun _ k => (mem_sep.mp k).1⟩
  exact ⟨_,pair_mem_prod.mpr ⟨j₀,i⟩,_,j₀,_,i,_,c,rfl,n,s,
    fun _ w _ e => pair_filterPairs.trans (and_iff_right (pair_mem_prod.mpr ⟨w,e⟩))⟩

theorem first_upper (u : StageOne B ι δ G) : Lists B D₁ P₀ := by
  have m := u.ground.1
  have w := m.omega_mem
  have e := m.adjoin w w
  have h := u.source.mem
  have d := u.target.mem
  have i : ι ≤ δ := by
    by_contra! t
    exact CanonicalContinuum.Collapse.uncountable m ((u.source.small _ t).chain u.target.cover m
      w d (reals_mem m))
  have l : Lists B omegaZ J₀ := by
    have j := (u.ready.regular.limit m).succ_lt u.ready.regular.uncountable
    rw [Order.succ_eq_add_one] at j
    have y := u.source.small _ j
    rwa [Ordinal.toZFSet_add_one] at y
  have p := m.product w e
  have r := m.power _ p
  have t := (square m w le_rfl).chain (list_product m w w e l) m w (m.product w w) p
  have y := u.target.cover.chain (list_power m w p t) m d (reals_mem m) r
  have q : Lists B D₁ (prod L₁ D₁) := by
    refine (square m d (size_pos m u.target).le).adjust (fun _ x => x) ?_
    intro z j
    obtain ⟨_,k,_,x,rfl⟩ := mem_prod.mp j
    exact pair_mem_prod.mpr ⟨sub i k,x⟩
  exact (q.chain (list_product m h d r y) m d (m.product h d) (m.product h r)).chain
    (first_rows u) m d (m.product h r) u.first.base.order.conditions

theorem first_lower (u : StageOne B ι δ G) : Lists B P₀ D₁ := by
  have m := u.ground.1
  have e := m.empty
  have j : omegaZ ∈ L₁ := Ordinal.toZFSet_mem_toZFSet_iff.mpr u.ready.regular.uncountable
  have k : ∅ ∈ omegaZ := by
    rw [← Ordinal.toZFSet_zero]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
  have l := (isOrdinal_toZFSet ι).1 _ j k
  have d := u.target.mem
  have h := u.source.mem
  refine list_by m u.first.base.order.conditions d (φ := fun p y => pair ∅ y ∈ p)
    (by unfold Pred₂; zf) (fun _ a _ _ _ _ i b => (mem_sep.mp a).2.1 i b) ?_
  intro y b
  have p := pair_mem_prod.mpr ⟨l,b⟩
  have r := m.sing (m.trans _ (m.product h d) p)
  refine ⟨_,mem_sep.mpr ⟨in_space.mpr ⟨?_,r⟩,?_,_,j,?_⟩,mem_singleton.mpr rfl⟩
  · exact fun _ t => (mem_singleton.mp t).symm ▸ p
  · intro i x z a c
    exact (pair_inj.mp ((mem_singleton.mp a).trans (mem_singleton.mp c).symm)).2
  exact fun _ _ _ _ n => (pair_inj.mp (mem_singleton.mp n)).1.symm ▸ k

theorem first_size (u : StageOne B ι δ G) : Size B P₀ δ := by
  have m := u.ground
  have d := u.target.mem
  have h := u.first.base.order.conditions
  refine ⟨d,first_upper u,?_⟩
  intro α i l
  exact u.target.least _ i ((l.chain (first_lower u) m.1 (low m.1 d i) h d).chain
    u.target.cover m.1 (low m.1 d i) d (reals_mem m.1))

end
end V3Transfer
