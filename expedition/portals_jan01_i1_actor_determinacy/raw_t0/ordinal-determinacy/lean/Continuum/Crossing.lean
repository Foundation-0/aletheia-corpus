import Continuum.GroundWindow
namespace CanonicalContinuum.Width
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
variable {Φ : Query}
variable {φ : Form (Fin 2)} {ι : Type} {γ ζ ξ : UniversalDet.Ord}
open UniversalDet.Foundations.Preserve
namespace Window
variable (c : Window M N P R G κ δ t T)
include c

theorem bound : ∃ θ : UniversalDet.Ord, θ.toZFSet ∈ M ∧ κ < θ ∧
    P.rank < θ ∧ R.rank < θ ∧ T.rank < θ ∧ ∀ q ∈ G, (pack P R t T q).rank < θ := by
  have m := c.model.1
  have p := c.base.order.conditions
  have r := c.base.order.order
  have h := c.base.point (c.gen.cond _ c.point)
  let B := prod ({pair P R} : Z) (prod ({pair t T} : Z) P)
  have b : B ∈ M := m.product (m.sing (m.ordered p r)) (m.product (m.sing (m.ordered h c.name)) p)
  let U := insert Λ (insert P (insert R (insert T ({B} : Z))))
  have k := Successor.old_ordinal c.base c.big.card.1
  have u : U ∈ M := m.adjoin k (m.adjoin p (m.adjoin r (m.adjoin c.name (m.sing b))))
  have y {x} (j : x ∈ U) := rank_lt_of_mem j
  refine ⟨U.rank,m.rankOrdinal u,(Ordinal.rank_toZFSet κ).symm.trans_lt (y (by simp [U])),
    y (by simp [U]),y (by simp [U]),y (by simp [U]),?_⟩
  intro q i
  have e : pack P R t T q ∈ B := pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,
    pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,c.gen.cond _ i⟩⟩
  exact (rank_lt_of_mem e).trans (y (by simp [U]))

local notation "D₀" => rankIn M ζ
local notation "Δ" => η.toZFSet
local notation "A₀" => α.toZFSet
local notation "D₁" => Thin D₀ Δ A₀ A₀

theorem crossing (d : ModelsZF D₀)
    (a : A₀ ∈ D₀) (n : (A₀).Nonempty) (k : Δ ∈ D₀) (i' : κ ≤ η)
    (p : P.rank < ζ) (r : R.rank < ζ) (u : T.rank < ζ)
    (query : ∀ q ∈ G, pack P R t T q ∈ J)
    (h : H ∈ D₁) (w : Queries (Possible visibleForm) D₀ J D₁ Δ H) : H ∈ N := by
  have j := rankIn_iff.mpr ⟨c.base.order.conditions,p⟩
  have z := rankIn_iff.mpr ⟨c.base.order.order,r⟩
  have o := rankIn_iff.mpr ⟨c.name,u⟩
  have y := c.other.ground.ordinal (c.base.ground c.gen (Preserve.low a))
  refine acquires c.model c.base c.gen c.big c.short c.other (full_rank c.model.1 d)
    a y n k i' j z c.point o query ?_ h w
  intro X x
  obtain ⟨b,g⟩ := Preserve.restrict c.base c.gen d Preserve.low j z
  obtain ⟨s',i⟩ := in_space.mp (mem_sep.mp x).1
  have f : Full (extension D₀ G) V₁ := by
    rw [ext_cut c.base c.gen d j z]
    exact full_rank (c.base.zf c.gen) (cut_zf c.base c.gen d j z)
  exact c.reads f ((eval_extension _ _ _).mpr ⟨T,o,rfl⟩) (b.ground g a) (b.ground g i) s'
end Window
end
end CanonicalContinuum.Width
