import Continuum.RefereeTwin
namespace CanonicalContinuum.RefereePlay
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {f g : ℕ → Z}
variable {w : Weak.Program M K}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "V₀" => Positions M B
local notation "b₀" => w.state
local notation "r₀" => w.rule
local notation "Z₀" => Positions M w.state
variable {σ₀ : Letter w.state} {y₀ : Letter K}


def Initial (w : Weak.Program M K) (p : Z) :=
  ∃ (y : Letter K) (r : Letter w.state), p = pair (posZ [y]) (posZ [w.start,r]) ∧
    pair r.val y.val ∈ w.ask [] w.start

theorem begin_play (w : Weak.Program M K) (m : ModelsZF M) (k : K ∈ M) :
    ∃ p, Row M K w.state 0 p ∧ Initial w p := by
  obtain ⟨_,r,_,a,i⟩ := reply w (position m k []) w.start.property
  let y : Letter K := ⟨_,a⟩
  let u : Letter w.state := ⟨_,r⟩
  exact ⟨_,⟨_,position m k [y],_,position m w.states [w.start,u],rfl,posZ_isFunc _,posZ_isFunc _⟩,
    y,u,rfl,by unfold Weak.Program.ask Weak.request; apply mem_sep.mpr; exact ⟨pair_mem_prod.mpr ⟨r,a⟩,i⟩⟩

theorem play_both (w : Weak.Program M K) (m : ModelsZF M) (dc : Forcing.DC M)
    (k : K ∈ M) (o : K.IsOrdinal) (l : Limit.NoLast K) (a : A ∈ M) :
    ∃ f g : ℕ → Z, seqZ f ∈ M ∧ seqZ g ∈ M ∧ Initial w (f 0) ∧ Initial w (g 0) ∧
      ∀ n, Twin w A n (f n) (g n) (f (n+1)) (g (n+1)) := by
  obtain ⟨p,h,t⟩ := begin_play w m k
  obtain ⟨x,r,i,e⟩ := dc _ (states_in m k w.states) _ (steps_in (w := w) m k a)
    (total m k o l) ⟨_,states_iff.mpr ⟨_,p,p,rfl,h,h⟩⟩
  choose f j g d u using fun n => mem_prod.mp (mem_sep.mp (x n).property).1
  have b : seqZ (fun n => pair (f n) (g n)) ∈ M := by
    rw [show (fun n => pair (f n) (g n)) = fun n => (x n).val from funext fun n => (u n).symm]
    exact r
  have c := cell_in m k w.states
  obtain ⟨v,z⟩ := split_seq m c c j d b
  obtain ⟨i₁,i₂⟩ := pair_inj.mp ((u 0).symm.trans (congrArg Subtype.val i))
  refine ⟨_,_,v,z,i₁.symm ▸ t,i₂.symm ▸ t,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have y : Row M K w.state n (f n) := by
      cases n with
      | zero => exact i₁.symm ▸ h
      | succ n => exact (ih n (by omega)).1
    have y₀ := e n
    rw [u n,u (n+1)] at y₀
    obtain ⟨_,j₀⟩ := steps_iff.mp y₀
    obtain rfl := j₀.rows.1.index y
    exact j₀

end
end CanonicalContinuum.RefereePlay
