import Continuum.LabelLine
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
open CanonicalContinuum.RefereePlay
variable {xs : Play (Letter K)} {rs : Play (Letter w.state)}
local notation "S₀" => Positions M w.state

theorem act_code (k b h v r w o i j p q : ι) :
    Expressible (fun M a => Act M (a k) (a b) (a h) (a v) (a r) (a w) (a o) (a i) (a j)
      (a p) (a q)) := by
  unfold Act RightTurn Doubling Succ AddAt
  iterate 2 apply Expressible.bounded
  iterate 3 apply Expressible.conj (by firstOrder)
  iterate 2 apply Expressible.bounded
  apply Expressible.conj (by firstOrder)
  iterate 3 apply Expressible.bounded
  iterate 3 apply Expressible.conj (by firstOrder)
  apply Expressible.disj
  · exact Expressible.conj (by firstOrder) (instructions_code _ _ _ _ _)
  firstOrder

theorem walks_in (m : ModelsZF M) (k : K ∈ M) : walks w ∈ M := by
  let c := fun i : Fin 7 => some (some (some i))
  have e : Expressible (fun M (v : Three (Fin 7) → Z) =>
      ∃ i ∈ v (c 0), ∃ j ∈ v (c 0), Succ i j ∧
      Act M (v (c 1)) (v (c 2)) (v (c 3)) (v (c 4)) (v (c 5)) (v (c 0)) (v (c 6)) i j
        (v (some none)) (v none)) := by
    unfold Succ
    iterate 2 apply Expressible.bounded
    apply Expressible.conj (by firstOrder)
    apply act_code
  have r := records_in m k w.states
  exact Long.filter_in m (m.product r r) e (i := ![omegaZ,K,b₀,H₀,S₀,r₀,o₀]) (by
    intro i; fin_cases i
    · exact m.omega_mem
    · exact k
    · exact w.states
    · exact positions_in m k
    · exact positions_in m w.states
    · exact w.instructions
    exact natZ_mem m 0) (fun _ _ _ => Iff.rfl)

theorem walk_total (m : ModelsZF M) (k : K ∈ M) :
    ∀ p ∈ records M K b₀, ∃ q ∈ records M K b₀, pair p q ∈ walks w := by
  intro p h
  have j := h
  obtain ⟨n,X,i,Y,t,rfl,f,g⟩ := records_iff.mp h
  obtain ⟨u,a,e⟩ := (isFunc_iff.mp g).2.2 _ (natZ_lt.mpr (Nat.lt_succ_self n))
  obtain ⟨v,b,z₁,l,d⟩ := reply w i a
  obtain ⟨_,s,c,o⟩ := RefereePlay.append m k f l
  have step : ∃ v ∈ b₀, (RightTurn M w₀ o₀ (natZ n) ∧ pair (pair X u)
      (pair v z₁) ∈ r₀) ∨ (¬ RightTurn M w₀ o₀ (natZ n) ∧ v = u) := by
    by_cases r : RightTurn M w₀ o₀ (natZ n)
    · exact ⟨_,b,.inl ⟨r,d⟩⟩
    exact ⟨_,a,.inr ⟨r,rfl⟩⟩
  obtain ⟨_,y,z⟩ := step
  obtain ⟨_,x,r,q⟩ := RefereePlay.append m w.states g y
  have w' := (records_iff (M := M) (K := K) (B := b₀)).mpr ⟨n+1,_,s,_,x,rfl,c,r⟩
  exact ⟨_,w',pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,w'⟩,_,natZ_in_omega n,
    _,natZ_in_omega _,(succ_iff _ _).mpr rfl,_,i,_,t,rfl,f,g,_,s,_,x,rfl,_,l,_,a,_,y,e,o,q,z⟩⟩

end
end CanonicalContinuum.Labels
