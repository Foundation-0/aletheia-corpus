import V3Main.Transport
import V3Invariant.Down
import Continuum.Crossing
import Continuum.OwnLegal
import Continuum.Acquires
import V3Invariant.Positive
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
open UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
open CanonicalContinuum.Width CanonicalContinuum.Stationary CanonicalContinuum.Definition
open UniversalDet.Companion UniversalDet.Search.Code.Small CanonicalContinuum.Obstruction
open UniversalDet.ClubGame
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {κ η θ α β δ μ σ γ ρ ν : UniversalDet.Ord} {ι : Type} {φ : Form (Fin 2)}
local notation "V₁" => extension M G
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "Π₀" => ρ.toZFSet
local notation "Σ₀" => σ.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "w₀" => omegaZ

namespace Across
variable {x₁ : Play (Letter η.toZFSet)}
local notation "Υ" => μ.toZFSet

/- The own-move game uses an ordinary OD set of sequences. Its definition
    is independent of the other ground and both generics. -/
theorem from_table (w₁ : Wins M Λ (OwnMoves.payoff M Λ X) .first)
    (abs : ∀ y : Play (Letter Λ), playZ y ∈ X → playZ y ∈ N)
    (z : Omega.Big M κ) (b : Omega.Big N κ) (p : playZ x₁ ∈ M)
    (ready : ∀ C, Omega.Club M κ C → ∃ L D E F, L ⊆ C ∧
      Obstruction.Table M L D E F κ η σ ∧ Obstruction.Table N L D E F κ η σ) (m : ModelsZFC M) :
    playZ x₁ ∈ N := by
  obtain ⟨s,hs,w⟩ := w₁
  obtain ⟨C,c,q⟩ := response m z hs
  obtain ⟨L,D,E,F,sub,f,f'⟩ := ready _ c
  obtain ⟨x,t₁,s₁⟩ := f.script (V := M) (r₁ := x₁) m.1 (fun _ h => h) p
  have hh := Match.internal m.1 z.card.1 hs (enum_mem m.1 z.card.1 x t₁)
  obtain ⟨legal,decode⟩ := f.challenge (r₁ := x₁) (x₃ := x) (s₁ := s) (fun _ h => q _ (sub h)) s₁
    (against_first s (enumerator x)) (against_second _ _)
  obtain ⟨inc,hx⟩ := OwnMoves.first_wins (X := X) m.1 (w _ hh (against_first _ _)) legal
  have read := abs _ hx
  exact f'.extract b.card.1 (decode inc) read (f := fun n => 2*n) (by intro i j h; dsimp; omega)
    (fun _ => rfl)

theorem from_game (u : SharedBook M N (rankIn M γ) μ) 
    (w₁ : Wins M Λ (OwnMoves.payoff M Λ X) .first)
    (abs : ∀ y : Play (Letter Λ), playZ y ∈ X → playZ y ∈ N)
    (a : I ⊆ M) (v : I ⊆ N) (i : ModelsZFC I) (n : ModelsZFC N)
    (k : Λ ∈ I) (z : Omega.Big M κ) (b : Omega.Big N κ) (l : μ < κ)
    (e : Δ ∈ I) (h : Collapse.Size I (Positions I Δ) σ) (y : σ < κ)
    (p : playZ x₁ ∈ M) : playZ x₁ ∈ N := by
  have m := u.model
  refine from_table (η := η) (σ := σ) w₁ abs z b p ?_ m
  intro C c
  obtain ⟨H,h₀,qq,c₀,sub⟩ := u.toBundle.find z l c visibleForm
  have cross := u.crossing κ z.card.1 b.card.1 ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr l⟩
  have cn := cluster_mem n.1 b.card.1 (above_mem n.1 b.card.1 (cross H h₀ qq))
  obtain ⟨D,E,F,f,f'⟩ := both m n i a v k e z b h y c₀ cn
  exact ⟨_,D,E,F,sub,f,f'⟩

theorem force_copy (u : SharedBook M N (rankIn M γ) μ) (r : Γ ∈ M)
    (d : UniversalOD M) (a : I ⊆ M) (v : I ⊆ N) (i : ModelsZFC I) (n : ModelsZFC N)
    (k : Λ ∈ I) (z : Omega.Big M κ) (b : Omega.Big N κ) (l : μ < κ)
    (e : Δ ∈ I) (h : Collapse.Size I (Positions I Δ) σ) (y : σ < κ)
    (p : playZ x₁ ∈ M) : playZ x₁ ∈ N := by
  have m := u.model
  have j := book_od m.1 z.card.1 u.big.card.1 r visibleForm
  have t := u.toBundle.meets z l visibleForm
  obtain ⟨pay,g⟩ := OwnMoves.defined m.1 z.card.1 j
  have w₁ : Wins M Λ (OwnMoves.payoff M Λ (book visibleForm M Υ Λ (rankIn M γ))) .first :=
    (d κ z.card.1 (Ordinal.omega0_pos.trans z.uncountable) _ pay g).resolve_right
      (OwnMoves.regular_no_second m z t)
  have cross := u.crossing κ z.card.1 b.card.1 ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr l⟩
  exact from_game u w₁ (fun _ hx => book_sub m.1 n z.card.1 b hx cross) a v i n k z b l e h y p

/-- Countable ordinal sequences in an OD-determined ground survive in
    any competing ground when both contain the same inner ZFC model. -/
theorem old (s : Geology.Ground M V) (n : Geology.Ground N V) (d : UniversalOD M)
    (a : I ⊆ M) (v : I ⊆ N) (i : ModelsZFC I)
    (o : ∀ τ : UniversalDet.Ord, τ.toZFSet ∈ M → τ.toZFSet ∈ I)
    (e : Δ ∈ M) (p : playZ x₁ ∈ M) : playZ x₁ ∈ N := by
  obtain ⟨γ,μ,r,w⟩ := shared s n
  obtain ⟨σ,h⟩ := Collapse.size_exists i (positions_in i.1 (o _ e)) ⟨_,position i.1 (o _ e) []⟩
  have t := Width.max_mem (s.sub w.big.card.1) (s.sub (a h.mem))
  obtain ⟨κ,k⟩ := next_exists s.zfc.1 t
  have g := k.above s.zfc.1 t
  have z := w.big.uncountable.le.trans (le_max_left μ σ)
  have b : Omega.Big V κ :=
    ⟨k.initial s.zfc.1 t,z.trans_lt g,k.regular s.zfc.1 t z (history s.zfc t)⟩
  have u := s.ordinal k.mem
  exact force_copy w r d a v i n.1 (o _ u) (big_down s.sub u b)
    (big_down n.sub (n.ordinal k.mem) b) ((le_max_left _ _).trans_lt g) (o _ e) h
    ((le_max_right _ _).trans_lt g) p

end Across
end
end V3Main
