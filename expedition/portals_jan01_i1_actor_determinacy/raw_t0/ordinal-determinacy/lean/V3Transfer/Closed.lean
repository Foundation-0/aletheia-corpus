import V3Transfer.Secure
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
open UniversalDet.MitchellChoice.Descent

open CanonicalContinuum.Arithmetic

theorem closed_subset (c : ShortLists M V γ) (k : γ.toZFSet ∈ M) (a : A ∈ M)
    (t : Short M γ A) (x : X ∈ V) (l : X ⊆ A) : X ∈ M := by
  have b := c.sub a
  exact c.small k x (fun _ y => c.src.trans _ a (l y)) (Low.shorten
    (of_short c.tgt b x (Gap.small_up c.sub t) (list_sub c.tgt b x l)))

theorem closed_ranks (m : ModelsZFC M) (c : ShortLists M V γ) (h : Omega.Big M γ)
    (r : PowerBound M γ) : rankIn V γ = rankIn M γ := by
  have old (a : Z) (b : a ∈ V) (e : a.rank < γ) : a ∈ M := by
    induction a using ZFSet.inductionOn with
    | h a ih =>
      refine closed_subset c h.card.1 (m.1.rank_mem (h.low m.1 e)) (OwnMoves.short_level m h r e) b ?_
      intro x y
      exact rankIn_iff.mpr ⟨ih _ y (c.tgt.trans _ b y) ((rank_lt_of_mem y).trans e),rank_lt_of_mem y⟩
  ext a
  rw [rankIn_iff,rankIn_iff]
  exact ⟨fun ⟨b,e⟩ => ⟨old _ b e,e⟩,fun ⟨b,e⟩ => ⟨c.sub b,e⟩⟩

theorem closed_short (c : ShortLists M V γ) (a : A ∈ M) (t : Short M γ A)
    (x : Short V δ A) : Short M δ A := by
  rcases le_total γ δ with i | i
  · exact longer t i
  obtain ⟨β,l,F,f,q,r⟩ := x
  exact ⟨_,l,F,c.func (l.trans_le i) a f q,q,r⟩

theorem closed_normal (c : ShortLists M V γ) (h : γ.toZFSet ∈ M) (k : κ < γ)
    (w : Ω₀ < κ) (u : OrdNormal M Λ U) : OrdNormal V Λ U := by
  have eq : powers V Λ = powers M Λ := c.power h k
  have t : Cutoffs.FilterOn V Λ U := by
    refine ⟨c.sub u.internal,?_,u.unit,u.proper,?_,u.inter,?_⟩
    · rw [eq]
      exact u.onAlgebra
    · rw [eq]
      exact u.upward
    · rw [eq]
      exact u.decides
  refine ⟨Cutoffs.FilterOn.measure c.tgt t (Ordinal.toZFSet_mem_toZFSet_iff.mpr w) ?_,u.tails,
    fun _ v g => u.diagonal _ (c.func k u.internal v g) g⟩
  intro J j F a p
  obtain ⟨β,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp j
  exact u.complete_below c.src (isOrdinal_toZFSet κ) _ j _ (c.func (l.trans k) u.internal a p) p

theorem no_enlargement (c : ShortLists M V γ) (h : γ.toZFSet ∈ M) (k : κ < γ)
    (u : OrdNormal M Λ U) : plus V Λ U = U := by
  ext A
  refine ⟨fun x => ?_,fun x => inside c.sub u x⟩
  obtain ⟨p,_,j,e⟩ := mem_sep.mp x
  have eq : powers V Λ = powers M Λ := c.power h k
  rw [eq] at p
  exact u.upward _ j _ p e

theorem closed_transport (m : ModelsZFC M) (v : ModelsZFC V) (c : ShortLists M V γ)
    (h : Omega.Big M γ) (r : PowerBound M γ) (k : κ < γ) (w : Ω₀ < κ) :
    Transport M V Λ := by
  have d := h.card.1
  have a := h.low m.1 k
  have eq : powers V Λ = powers M Λ := c.power d k
  have s := small_ordinal m.1 d k
  have x := m.1.power _ a
  have t := s.power m.1 d r a
  refine ⟨m,v,c.sub,a,isOrdinal_toZFSet _,?_,?_,?_⟩
  · intro U u
    rw [no_enlargement c d k u]
    exact closed_normal c d k w u
  · intro H u
    have p : H ⊆ powers M Λ := eq ▸ u.onAlgebra
    have e : restrictTo M Λ H = H := by
      ext A
      exact ⟨fun z => (mem_sep.mp z).2,fun z => mem_sep.mpr ⟨p z,z⟩⟩
    have j : restrictTo M Λ H ∈ M := e.symm ▸ closed_subset c d x t u.internal p
    have g := normal_restrict m.1 v.1 c.sub a (Ordinal.toZFSet_mem_toZFSet_iff.mpr w)
      (isOrdinal_toZFSet _) u j
    exact ⟨g,(no_enlargement c d k g).trans e⟩
  intro U H u p
  rw [no_enlargement c d k u,no_enlargement c d k p,
    order_test m.1 a (isOrdinal_toZFSet _) u p,
    order_test v.1 (c.sub a) (isOrdinal_toZFSet _) (closed_normal c d k w u) (closed_normal c d k w p)]
  have f : MitchellChoice.Descent.space V Λ = MitchellChoice.Descent.space M Λ := by
    unfold MitchellChoice.Descent.space
    rw [eq]
    ext E
    rw [mem_powers,mem_powers]
    exact ⟨fun ⟨y,z⟩ => ⟨closed_subset c d (m.1.product a x)
      (Low.short_product m.1 h r a x s t) y z,z⟩,fun ⟨y,z⟩ => ⟨c.sub y,z⟩⟩
  rw [f]
  unfold Tests
  rw [eq]

theorem closed_secure (m : ModelsZFC M) (v : ModelsZFC V) (c : ShortLists M V γ)
    (h : Omega.Big M γ) (r : PowerBound M γ) (k : κ < γ) (b : Omega.Big M κ) :
    Secure M V κ := by
  have d := h.card.1
  have a := h.low m.1 k
  have x := m.1.power _ a
  have t := (small_ordinal m.1 d k).power m.1 d r a
  have keep (X) (y : X ∈ M) (n : X.Nonempty) (l : Short M γ X) (δ) (i : Size M X δ) :
      Size V X δ := by
    have q := Lists.idle v.1 (c.sub y)
    exact same_size m v.1 c.sub y n (c.sub y) i (closed_short c y l) q q
  refine ⟨closed_transport m v c h r k b.uncountable,b,⟨c.cardinal k.le b.card,b.uncountable,
    (c.regular k.le a).mp b.reg⟩,?_,?_⟩
  · rw [show powers V Λ = powers M Λ from c.power d k]
    exact keep _ x ⟨_,empty_space m.1 _⟩ t
  intro X y z n δ _ i
  exact keep _ y n ((t.power m.1 d r x).sub m.1 (m.1.power _ x) y n z) δ i

end
end V3Transfer
