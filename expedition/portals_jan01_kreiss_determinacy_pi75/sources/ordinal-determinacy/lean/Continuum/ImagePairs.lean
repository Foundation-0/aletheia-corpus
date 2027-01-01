import Continuum.ListGraph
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

theorem enumerated_graph (m : ModelsZF K) (e : Elementary π M N σ)
    (s : M.IsTransitive) (t : N.IsTransitive) (a : A ∈ M) (f : F ∈ M)
    (w : UniqueValues F) (c : Iteration.Covers S A F) (ka : A ∈ K) (kb : σ A ∈ K)
    (u : S ∈ K) (kf : F ∈ K) (kh : σ F ∈ K) (hg : graphOn S σ ∈ K) :
    graphOn A σ ∈ K := by
  let G := graphOn S σ
  let P := fun x y => ∃ p ∈ S, ∃ q ∈ ⋃₀ ⋃₀ G,
    pair p q ∈ G ∧ pair p x ∈ F ∧ pair q y ∈ σ F
  have z : filterPairs (prod A (σ A)) P ∈ K := by
    let i := fun n : Fin 5 => some (some (some n))
    have r : Expressible (fun _ (v : Three (Fin 5) → Z) =>
      ∃ p ∈ v (i 0), ∃ q ∈ v (i 1), pair p q ∈ v (i 2) ∧ pair p (v (some none)) ∈ v (i 3) ∧
        pair q (v none) ∈ v (i 4)) := by firstOrder
    exact filter_in m (m.product ka kb) r
      (show InModel K ![S,⋃₀ ⋃₀ G,G,F,σ F] by
        intro n; fin_cases n
        exact u
        exact m.union _ (m.union _ hg)
        exact hg
        exact kf
        exact kh) (fun _ _ _ => Iff.rfl)
  have uniq : UniqueValues (σ F) :=
    ((Search.Code.Collapse.unique_expressible (0 : Fin 1)).transfer e s t ![F] (by
      intro i; fin_cases i; exact f)).mp w
  have move (p x : Z) (h : pair p x ∈ F) : pair (σ p) (σ x) ∈ σ F := by
    have d := s _ f h
    exact ((Expressible.link 0 1 2).transfer e s t ![p,x,F] (by
      intro i; fin_cases i; exact fst_in s d; exact snd_in s d; exact f)).mp h
  apply graph_by_pairs s e a z
  intro x hx y _
  constructor
  · rintro ⟨p,_,q,_,b,g,h⟩
    obtain rfl := (pair_graphOn.mp b).2
    exact uniq h (move _ _ g)
  rintro rfl
  obtain ⟨p,k,r⟩ := c _ hx
  have d : pair p (σ p) ∈ G := pair_graphOn.mpr ⟨k,rfl⟩
  exact ⟨_,k,_,beneath d,d,r,move _ _ r⟩
end
end CanonicalContinuum.Long
