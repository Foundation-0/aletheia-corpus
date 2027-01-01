import Continuum.Crossing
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

local notation "M₀" => rankIn M θ
local notation "D₀" => rankIn M ζ
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "D₁" => Thin M₀ Δ A₀ A₀

theorem jump (s : ModelsZF M₀) (d : ModelsZF D₀)
    (e : Elementary (fun _ => False) M₀ D₀ f₁)
    (a : A₀ ∈ M₀) (k : Δ ∈ M₀) (z : Γ ∈ M₀)
    (x : γ < α) (y : γ < η) (mov : θ.toZFSet ∈ f₁ Γ)
    (i' : κ < θ) (p : P.rank < θ) (r : R.rank < θ) (u : T.rank < θ)
    (query : ∀ q ∈ G, (pack P R t T q).rank < θ)
    (h : H ∈ D₁) (w : Queries (Possible visibleForm) M₀ (rankIn M₀ γ) D₁ Δ H) :
    f₁ H ∈ N := by
  obtain ⟨j,v⟩ := transport s d e (possible_code visibleForm) k a (s.rank_mem z) h w
  let μ := (f₁ Γ).rank
  let β := (f₁ A₀).rank
  let ρ := (f₁ Δ).rank
  have low' : θ < μ := (Ordinal.rank_toZFSet θ).symm.trans_lt (rank_lt_of_mem mov)
  have lt : μ < ζ := (rankIn_iff.mp (e.maps z)).2
  have ax := (e.mem z a).mp (Ordinal.toZFSet_mem_toZFSet_iff.mpr x)
  have kx := (e.mem z k).mp (Ordinal.toZFSet_mem_toZFSet_iff.mpr y)
  have aeq : β.toZFSet = f₁ A₀ := (maps_ordinal e s.trans d.trans a (isOrdinal_toZFSet _)).toZFSet_rank_eq
  have keq : ρ.toZFSet = f₁ Δ := (maps_ordinal e s.trans d.trans k (isOrdinal_toZFSet _)).toZFSet_rank_eq
  have aa : β.toZFSet ∈ D₀ := aeq.symm ▸ e.maps a
  have kk : ρ.toZFSet ∈ D₀ := keq.symm ▸ e.maps k
  have n : β.toZFSet.Nonempty := ⟨_,(show f₁ Γ ∈ β.toZFSet by rw [aeq]; exact ax)⟩
  rw [← aeq,← keq] at j v
  rw [map_rankIn e s d.trans z] at v
  have hi := low'.trans lt
  refine c.crossing d aa n kk (i'.trans (low'.trans (rank_lt_of_mem kx))).le
    (p.trans hi) (r.trans hi) (u.trans hi) ?_ j v
  intro q i
  have m := c.model.1
  have l := c.base.order.conditions
  have f := m.ordered l c.base.order.order
  have g := m.ordered (c.base.point (c.gen.cond _ c.point)) c.name
  have qr := (query _ i).trans low'
  exact rankIn_iff.mpr ⟨rankIn_iff.mpr
    ⟨m.ordered f (m.ordered g (c.base.point (c.gen.cond _ i))),(qr.trans lt)⟩,qr⟩
end Window
end
end CanonicalContinuum.Width
