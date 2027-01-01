import Continuum.LabelStep
namespace CanonicalContinuum.Labels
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

theorem labelled_chain (m : ModelsZF M) (d : Forcing.DC M) (i : x ∈ M)
    (j : B ∈ Inner M x) (l : E ∈ M) (h : ∀ b ∈ B, ∃ y ∈ B, pair b y ∈ E) (a : Letter B) :
    ∃ (v : Play (Letter B)) (u : Play (Letter Γ)), playZ v ∈ M ∧ playZ u ∈ M ∧
      v 0 = a ∧ ∀ n, Accepts M x B E (v n).val (u (n+1)).val (v (n+1)).val := by
  let X := prod B Γ
  let R := filterPairs (prod X X) (Step M x B E Γ)
  have b := Parameters.sub j
  have c := (Parameters.real_sets_od m).1
  have v := m.product b c
  let w := fun j : Fin 4 => some (some (some j))
  have r : R ∈ M := Long.filter_in m (m.product v v)
    (step_code (w 0) (w 1) (w 2) (w 3) (some none) none) (i := ![x,B,E,Γ])
    (by intro z; fin_cases z; exact i; exact b; exact l; exact c) (fun _ _ _ => Iff.rfl)
  have t (p) (k : p ∈ X) : ∃ q ∈ X, pair p q ∈ R := by
    obtain ⟨y,e,z,s,rfl⟩ := mem_prod.mp k
    obtain ⟨A,u,q,o,g⟩ := allowed m i j l (h y e) e
    have f := pair_mem_prod.mpr ⟨o,u⟩
    exact ⟨_,f,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨k,f⟩,_,e,_,s,rfl,_,o,_,u,rfl,g⟩⟩
  have e : (∅ : Z) ∈ Γ := in_space.mpr ⟨fun _ y => (notMem_empty _ y).elim,m.empty⟩
  obtain ⟨p,g,s,q⟩ := d _ v _ r t ⟨_,pair_mem_prod.mpr ⟨a.property,e⟩⟩
  choose f u k z y using fun n => mem_prod.mp (p n).property
  have eq : playZ p = seqZ (fun n => pair (f n) (k n)) :=
    congrArg seqZ (funext y)
  obtain ⟨g₁,g₂⟩ := RefereePlay.split_seq m b c u z (eq ▸ g)
  refine ⟨fun n => ⟨_,u n⟩,fun n => ⟨_,z n⟩,g₁,g₂,Subtype.ext ?_,?_⟩
  · exact (pair_inj.mp ((y 0).symm.trans (congrArg Subtype.val s))).1
  intro n
  have p₀ := (pair_filterPairs.mp (q n)).2
  rw [y,y] at p₀
  exact step_read p₀

end
end CanonicalContinuum.Labels
