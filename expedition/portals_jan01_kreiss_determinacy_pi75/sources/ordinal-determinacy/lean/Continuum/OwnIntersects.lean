import Continuum.OwnAvoids
namespace CanonicalContinuum.OwnMoves
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0
open CanonicalContinuum.Obstruction UniversalDet.ClubGame
variable {seat : Seat} {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {σ₁ σ₂ : Strategy (Letter K)}
variable {s₁ : Strategy (Letter κ.toZFSet)} {p₁ p₂ : Play (Letter κ.toZFSet)}
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "U₀" => sequences M K
variable {b₀ : List (Letter K)} {d₀ : List (Letter κ.toZFSet)}
variable {i₀ : Seat} {w : Z}

def intersects (K Y : Z) := filterPairs (prod K K) fun x y =>
  x ∈ y ∧ ∀ C ∈ Y, Omega.Closed K C → ∃ t ∈ y, x ∈ t ∧ t ∈ C

theorem intersects_in (m : ModelsZF M) (k : K ∈ M) (a : Y ∈ M) :
    intersects K Y ∈ M := by
  let f := fun i : Fin 2 => some (some (some i))
  have e : Expressible (fun _ (v : Three (Fin 2) → Z) =>
      v (some none) ∈ v none ∧ ∀ C ∈ v (f 0), Omega.Closed (v (f 1)) C →
        ∃ t ∈ v none, v (some none) ∈ t ∧ t ∈ C) := by
    unfold Omega.Closed Omega.Unbounded Limit.NoLast; firstOrder
  exact Long.filter_in m (m.product k k) e (i := ![Y,K])
    (by intro i; fin_cases i; exact a; exact k) (fun _ _ _ => Iff.rfl)

theorem intersects_total (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal) (l : Limit.NoLast K)
    (a : Y ∈ M) (s : SmallAt M K Y) (i : x ∈ K) :
    ∃ y ∈ K, pair x y ∈ intersects K Y := by
  let T := Y.sep (Omega.Closed K)
  have t : T ∈ M := (Omega.closed_code (some (0 : Fin 1)) none).sep m a (fun _ => K)
    (fun _ => k)
  let R := filterPairs (prod Y K) fun C z => x ∈ z ∧ z ∈ C
  have e : Expressible (fun _ (v : Three (Fin 1) → Z) =>
      v (some (some (some 0))) ∈ v none ∧ v none ∈ v (some none)) := by firstOrder
  have j : R ∈ M := Long.filter_in m (m.product a k) e (i := fun _ => x)
    (fun _ => m.trans _ k i) (fun _ _ _ => Iff.rfl)
  have p (C) (h : C ∈ T) : ∃ y ∈ K, pair C y ∈ R := by
    obtain ⟨b,v⟩ := mem_sep.mp h
    obtain ⟨_,w,g⟩ := v.2.1 _ i
    exact ⟨_,w,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨b,w⟩,g⟩⟩
  obtain ⟨z,b,g⟩ := (s.sub (T := T) sep_subset).select m k o t j p
  obtain ⟨_,v,q⟩ := finite_top o l (f := ![z,x]) (by intro n; fin_cases n; exact b; exact i)
  refine ⟨_,v,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i,v⟩,q 1,?_⟩⟩
  intro C h w
  obtain ⟨_,c,r⟩ := g C (mem_sep.mpr ⟨h,w⟩)
  exact ⟨_,(o.mem v).mem_trans c (q 0),(pair_filterPairs.mp r).2⟩

end
end CanonicalContinuum.OwnMoves
