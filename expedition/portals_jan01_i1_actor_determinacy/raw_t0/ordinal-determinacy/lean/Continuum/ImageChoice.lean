import Continuum.LabelLocal
namespace CanonicalContinuum.Images
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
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
local notation "I₀" => Parameters.hereditary M T
local notation "π" => Params T
local notation "ℜ" => space M omegaZ
local notation "Γ" => Parameters.realSets M
local notation "o₁" => natZ 1
open UniversalDet.Approx
local notation "Θ" => γ.toZFSet

theorem count_choice (m : ModelsZF M) (d : Forcing.DC M) (b : B ∈ M) (e : E ∈ M)
    (h : ∀ i ∈ w₀, ∃ y ∈ B, pair i y ∈ E) :
    ∃ G ∈ M, IsFunc w₀ B G ∧ G ⊆ E := by
  let X := prod w₀ B
  let R := filterPairs (prod X X) fun a c => ∃ i ∈ w₀, ∃ j ∈ w₀, Succ i j ∧
    ∃ x ∈ B, ∃ y ∈ B, a = pair i x ∧ c = pair j y ∧ c ∈ E
  let w := fun j : Fin 3 => some (some (some j))
  have v := m.product m.omega_mem b
  have q : Expressible (fun _ (r : Three (Fin 3) → Z) =>
      ∃ i ∈ r (w 0), ∃ j ∈ r (w 0), Succ i j ∧ ∃ x ∈ r (w 1), ∃ y ∈ r (w 1),
        r (some none) = pair i x ∧ r none = pair j y ∧ r none ∈ r (w 2)) := by
    unfold Succ; firstOrder
  have r : R ∈ M := Long.filter_in m (m.product v v) q (i := ![w₀,B,E])
    (by intro z; fin_cases z; exact m.omega_mem; exact b; exact e) (fun _ _ _ => Iff.rfl)
  have t (p) (k : p ∈ X) : ∃ q ∈ X, pair p q ∈ R := by
    obtain ⟨i,l,z,s,rfl⟩ := mem_prod.mp k
    obtain ⟨n,rfl⟩ := omegaZ_cases l
    obtain ⟨y,u,g⟩ := h _ (natZ_in_omega (n+1))
    have f := pair_mem_prod.mpr ⟨natZ_in_omega (n+1),u⟩
    exact ⟨_,f,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨k,f⟩,_,l,_,natZ_in_omega _,
      (succ_iff _ _).mpr rfl,_,s,_,u,rfl,rfl,g⟩⟩
  obtain ⟨y,l,y₀⟩ := h _ (natZ_in_omega 0)
  obtain ⟨p,g,s,j⟩ := d _ v _ r t ⟨_,pair_mem_prod.mpr ⟨natZ_in_omega 0,l⟩⟩
  choose f u k z a using fun n => mem_prod.mp (p n).property
  have eq : playZ p = seqZ (fun n => pair (f n) (k n)) := congrArg seqZ (funext a)
  have v₀ := (RefereePlay.split_seq m m.omega_mem b u z (eq ▸ g)).2
  refine ⟨_,v₀,play_isFunc (fun n => ⟨_,z n⟩),?_⟩
  have t₀ (n) : f n = natZ n ∧ (p n).val ∈ E := by
    induction n with
    | zero =>
      have i : (p 0).val = pair o₀ y := congrArg Subtype.val s
      exact ⟨(pair_inj.mp ((a 0).symm.trans i)).1,i.symm ▸ y₀⟩
    | succ n ih =>
      obtain ⟨_,_,_,_,_,o,_,_,_,_,i,j,r⟩ := pair_filterPairs.mp (j n)
      obtain ⟨rfl,rfl⟩ := pair_inj.mp ((a n).symm.trans i)
      obtain ⟨rfl,rfl⟩ := pair_inj.mp ((a (n+1)).symm.trans j)
      rw [ih.1] at o
      exact ⟨((succ_iff n _).mp o).symm,r⟩
  intro c r
  obtain ⟨n,rfl⟩ := mem_range.mp r
  have l := (t₀ n).2
  rw [a,(t₀ n).1] at l
  exact l

end
end CanonicalContinuum.Images
