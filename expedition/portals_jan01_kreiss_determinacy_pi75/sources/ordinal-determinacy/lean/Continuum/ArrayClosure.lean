import Continuum.Spread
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

theorem restore (m : ModelsZF M) (i : I ∈ M) (x : X ∈ M) (t : S ∈ M)
    (s : ∀ p ∈ S, IsFunc I X p) (f : F ∈ M) (r : Approx.Surjects I (prod I I) F)
    (w : IsFunc I S H) (z : spread I X S F H ∈ M) : H ∈ M := by
  let g := spread I X S F H
  have e : H = filterPairs (prod I S) (Row I X F g) := by
    ext a
    constructor
    · intro h
      obtain ⟨i,l,p,k,rfl⟩ := mem_prod.mp (w.1 h)
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨l,k⟩,spread_row r.1 w h⟩
    intro h
    obtain ⟨d,j,q,rfl,u⟩ := mem_sep.mp h
    obtain ⟨l,k⟩ := pair_mem_prod.mp d
    obtain ⟨p,b,a⟩ := (isFunc_iff.mp w).2.2 _ l
    obtain rfl := row_unique r l (s _ k) (s _ b) u (spread_row r.1 w a)
    exact a
  rw [e]
  let a := fun j : Fin 4 => some (some (some j))
  exact filter_in m (m.product i t) (row_code (a 0) (a 1) (a 2) (a 3) (some none) none)
    (show InModel M ![I,X,F,g] by intro j; fin_cases j; exact i; exact x; exact f; exact z)
    (fun _ _ _ => Iff.rfl)

theorem square_map (m : ModelsZF M) (k : Κ ∈ M) (l : Ω₀ ≤ ρ) :
    ∃ F ∈ M, Approx.Surjects Κ (prod Κ Κ) F := by
  have a : natZ 0 ∈ Κ := sub l (natZ_in_omega _)
  obtain ⟨G,h,v,c⟩ := Limit.Packing.square m k l
  exact Columns.total m k (m.product k k) ⟨_,pair_mem_prod.mpr ⟨a,a⟩⟩ h v c

theorem array_closed (m : ModelsZF M) (v : ModelsZF V) (h : M ⊆ V)
    (k : Κ ∈ M) (l : Ω₀ ≤ ρ) (x : X ∈ M) (t : lists V Κ X ∈ M)
    (w : H ∈ V) (y : IsFunc Κ (lists V Κ X) H) : H ∈ M := by
  obtain ⟨F,f,p⟩ := square_map m k l
  have a : ∀ p ∈ lists V Κ X, IsFunc Κ X p := fun _ j => (lists_iff.mp j).2
  have b := spread_mem v (h k) (h x) (h t) (h f) w
  have u := spread_func a p.1 y
  exact restore m k x t a f p y (m.trans _ t (lists_iff.mpr ⟨b,u⟩))

def two (I S a p q : Z) := filterPairs (prod I S) fun i y =>
  (i = a ∧ y = p) ∨ (i ≠ a ∧ y = q)

theorem two_mem (m : ModelsZF M) (i : I ∈ M) (s : S ∈ M) (a' : a ∈ I)
    (b : p ∈ S) (c : q ∈ S) : two I S a p q ∈ M := by
  let d := fun j : Fin 3 => some (some (some j))
  have e : Expressible (fun _ (v : Three (Fin 3) → Z) =>
    (v (some none) = v (d 0) ∧ v none = v (d 1)) ∨
    (v (some none) ≠ v (d 0) ∧ v none = v (d 2))) := by firstOrder
  exact filter_in m (m.product i s) e (show InModel M ![a,p,q] by
    intro j; fin_cases j; exact m.trans _ i a'; exact m.trans _ s b; exact m.trans _ s c)
    (fun _ _ _ => Iff.rfl)

theorem two_func (b : p ∈ S) (c : q ∈ S) : IsFunc I S (two I S a p q) := by
  refine ⟨by unfold two filterPairs; exact sep_subset,?_⟩
  intro i l
  by_cases h : i = a
  · refine ⟨p,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨l,b⟩,.inl ⟨h,rfl⟩⟩,?_⟩
    intro y j
    exact (pair_filterPairs.mp j).2.elim And.right (fun u => (u.1 h).elim)
  refine ⟨q,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨l,c⟩,.inr ⟨h,rfl⟩⟩,?_⟩
  intro y j
  exact (pair_filterPairs.mp j).2.elim (fun u => (h u.1).elim) And.right

end
end CanonicalContinuum.Long
