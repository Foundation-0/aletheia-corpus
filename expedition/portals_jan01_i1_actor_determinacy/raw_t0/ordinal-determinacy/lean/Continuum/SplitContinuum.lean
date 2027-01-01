import Continuum.HigherLists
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
variable {σ : Z → Z} {Δ : UniversalDet.Ord → Z} {θ : UniversalDet.Ord}
local notation "src" => rankIn V η
local notation "tgt" => rankIn V ν

variable {Ω : Cardinal.{0}}
local notation "V₀" => vonNeumann Ω.ord
open UniversalDet.Limit

variable {A₁ : ℕ → UniversalDet.Ord → Z} {F₁ R₁ : UniversalDet.Ord → UniversalDet.Ord}
local notation "D₀" => Δ 0
local notation "Good₀" => Limit.Good Ω Δ 0 A₁ F₁

variable {A₂ : ℕ → UniversalDet.Ord → Z} {φ ψ : Form (Fin 1)}
variable {S₁ S₂ : Stages.Series}

variable {s₀ s₁ : Presentation} {B₀ : UniversalDet.Ord → Prop}
variable {r₀ r₁ : Recurrence.Rule} {P₁ P₂ R₂ G₁ G₂ U₁ U₂ : Z}
open UniversalDet.Limit.Family

open UniversalDet.Successor
variable {Q T₁ : Z} {a₀ : Set Z}

local notation "S₀" => stages φ M
local notation "Sκ" => stages φ M κ

open CanonicalContinuum.Collapse
local notation "W₀" => extension M G
local notation "W₁" => extension M H

theorem column_ch (w : Restores (pres φ) U M G P R) (a : Next M Ω₀ α)
    (e : (S₀ 0).γ = α) : CH W₀ := by
  have m := w.basis.model
  have z : (0 : UniversalDet.Ord).toZFSet ∈ M := by rw [Ordinal.toZFSet_zero]; exact m.empty
  have o : ((0 : UniversalDet.Ord)+1).toZFSet ∈ M := by
    rw [Ordinal.toZFSet_add_one]
    exact m.adjoin z z
  have first := (built_at φ w.basis w.count z).valid
  have next := (built_at φ w.basis w.count o).valid
  have adv := next.advances_at first rfl
  have big : Ω₀ < (S₀ 0).γ := e.symm ▸ a.above m m.omega_mem
  have high : (reals M).rank < (S₀ (0+1)).γ := by
    have h : reals M ⊆ omegaZ.powerset := fun _ x => (mem_inter.mp x).1
    apply (rank_mono h).trans_lt
    rw [rank_powerset,omegaZ,Ordinal.rank_toZFSet]
    exact (Order.succ_le_iff.mpr big).trans_lt adv
  obtain ⟨f,h,s⟩ := first_column w (rankIn_iff.mpr ⟨reals_mem m,high⟩) (reals_nonempty m)
  have q := retained w (ρ := Ω₀) le_rfl m.omega_mem big
  have n := (q.successor m.omega_mem le_rfl).mp a
  have l : reals W₀ = reals M := reals_eq m w.zfc.1 w.present.sub w.old
  apply ch_of_list w.zfc n
  rw [l,← e]
  exact ⟨f,h,isFunc_unique s.1,s.2⟩

theorem keep_two (l : ListsFrom M V β) (r : ListsFrom M B β)
    (a : Next V Ω₀ α) (b : Next V α β) (c : Canonical.ContinuumTwo V) :
    Canonical.ContinuumTwo B := by
  obtain ⟨ι,δ,d,z,F,f,g,u⟩ := c
  obtain rfl := Rows.next_unique d a
  obtain rfl := Rows.next_unique z b
  have m := l.ground
  have y := (l.successor m.omega_mem l.infinite).mpr a
  have k := (l.successor y.mem (b.above l.outer.1 a.mem).le).mpr b
  have y' := (r.successor m.omega_mem r.infinite).mp y
  have k' := (r.successor y.mem (b.above l.outer.1 a.mem).le).mp k
  have e : reals V = reals M := reals_eq m l.outer.1 l.sub l.plays
  have j : reals B = reals M := reals_eq m r.outer.1 r.sub r.plays
  rw [e] at g
  have o := l.graphs (reals_mem m) l.width f g.1 (Lists.idle l.outer.1 (l.sub l.width))
  exact ⟨_,_,y',k',F,r.sub o,by rwa [j],u⟩

theorem wide_split (h : Linked (pres φ) (pres ψ) U M G P R H Q T)
    (l : ListsFrom M V β) (a : Next V Ω₀ α) (b : Next V α β) (u : Next V β γ)
    (x : (stages φ M 0).γ = α) (y : (stages ψ M 0).γ = γ) :
    CH W₀ ∧ ListsFrom M W₁ β ∧
    (Canonical.ContinuumTwo V → Canonical.ContinuumTwo W₁ ∧ ¬ CH W₁) := by
  have e := (l.successor l.ground.omega_mem l.infinite).mpr a
  have q := retained h.right l.infinite l.width ((u.above l.outer.1 b.mem).trans_eq y.symm)
  exact ⟨column_ch h.left e x,q,fun c => ⟨keep_two l q a b c,
    Canonical.two_not_ch h.right.zfc.1 (keep_two l q a b c)⟩⟩
end
end CanonicalContinuum.Long
