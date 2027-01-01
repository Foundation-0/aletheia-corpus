import Continuum.RefereeAgree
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
local notation "game" => OwnMoves.payoff

theorem maps (m : ModelsZF D) (t : γ.toZFSet ∈ D) (n : Next D γ κ) :
    InitialMaps D Λ γ.toZFSet := by
  intro y i
  obtain ⟨η,h,rfl⟩ := Ordinal.mem_toZFSet_iff.mp i
  exact (Star.inject m t (isOrdinal_toZFSet _) (m.trans _ n.mem i)).mp (n.small _ h)

def Embeds (Y T F : Z) :=
  (∀ x ∈ Y, ∃ j ∈ T, pair x j ∈ F) ∧
    ∀ x ∈ Y, ∀ y ∈ Y, ∀ j ∈ T, pair x j ∈ F → pair y j ∈ F → x = y

def Simultaneous (D K T : Z) := ∃ B ∈ D, ∃ S ∈ D, IsFunc K B S ∧
  ∀ y ∈ K, ∀ F, pair y F ∈ S → Embeds y T F

theorem simultaneous (m : ModelsZFC D) (k : K ∈ D) (o : K.IsOrdinal) (t : T ∈ D)
    (n : InitialMaps D K T) : Simultaneous D K T := by
  let B := space D (prod K T)
  let R := filterPairs (prod K B) fun y F => Embeds y T F
  have b : B ∈ D := m.1.power _ (m.1.product k t)
  have e : Expressible (fun _ (v : Three (Fin 1) → Z) =>
      Embeds (v (some none)) (v (some (some (some 0)))) (v none)) := by
    unfold Embeds; firstOrder
  have r : R ∈ D := Long.filter_in m.1 (m.1.product k b) e (i := fun _ => T) (fun _ => t)
    (fun _ _ _ => Iff.rfl)
  have a (y) (j : y ∈ K) : ∃ F ∈ B, pair y F ∈ R := by
    obtain ⟨F,i,f,u⟩ := n y j
    have p : F ∈ B := by
      refine mem_inter.mpr ⟨mem_powerset.mpr ?_,i⟩
      intro z h
      obtain ⟨_,q,_,d,rfl⟩ := mem_prod.mp (f.1 h)
      exact pair_mem_prod.mpr ⟨o.isTransitive _ j q,d⟩
    exact ⟨F,p,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,p⟩,(isFunc_iff.mp f).2.2,
      fun x v z w j _ => u x v z w j⟩⟩
  obtain ⟨_,h,g,s⟩ := Omega.select m k b r a
  exact ⟨_,b,_,h,g,fun _ _ _ p => (pair_filterPairs.mp (s p)).2⟩

theorem Simultaneous.up (h : Simultaneous D K T) (s : D ⊆ V) : Simultaneous V K T := by
  obtain ⟨_,b,_,a,f,p⟩ := h
  exact ⟨_,s b,_,s a,f,p⟩

end
end CanonicalContinuum.RefereePlay
