import Continuum.OwnPlace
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
variable {f g : ℕ → ℕ} {c : Play (Letter K)} {c₁ : Play (Letter κ.toZFSet)}

open Classical in
def lane (A : Z) (d : Bool) (n : ℕ) :=
  if natZ n ∈ A ↔ d = true then 2*n else 2*n+1

def Index (M w o A i j : Z) (d : Bool) :=
  ((i ∈ A ↔ d = true) ∧ Doubling M w o i j) ∨
  (¬(i ∈ A ↔ d = true) ∧ RightTurnAt M w o i j)
where
  RightTurnAt (M w o i j : Z) := ∃ y ∈ w, Doubling M w o i y ∧ Succ y j

theorem index_code (w o a i j : ι) (d : Bool) :
    Expressible (fun M v => Index M (v w) (v o) (v a) (v i) (v j) d) := by
  unfold Index Index.RightTurnAt Doubling Succ
  cases d <;> simp <;> firstOrder

theorem index_iff (m : ModelsZF M) (d : Bool) :
    Index M w₀ o₀ A (natZ n) j d ↔ natZ (lane A d n) = j := by
  unfold Index Index.RightTurnAt lane
  split
  · rename_i h
    simp only [h,true_and,not_true_eq_false,false_and,or_false]
    exact doubling_iff m _ _
  rename_i h
  simp only [h,false_and,not_false_eq_true,true_and,false_or]
  constructor
  · rintro ⟨y,_,l,r⟩
    obtain rfl := (doubling_iff m _ _).mp l
    exact (succ_iff _ _).mp r
  exact fun r => ⟨_,natZ_in_omega _,(doubling_iff m _ _).mpr rfl,(succ_iff _ _).mpr r⟩

theorem lane_strict (A : Z) (d : Bool) : StrictMono (lane A d) := by
  intro x y h
  unfold lane
  split_ifs <;> omega

theorem reindex (m : ModelsZF M) (k : K ∈ M) (v : playZ c ∈ M)
    {D : Z → Env (Option (Option (Fin n))) → Prop} (e : Expressible D)
    {u : Env (Fin n)} (h : InModel M u)
    (p : ∀ l j, D M (bindVar j (bindVar (natZ l) u)) ↔ natZ (f l) = j) :
    playZ (c ∘ f) ∈ M := by
  let F := filterPairs (prod omegaZ omegaZ) fun i j => D M (bindVar j (bindVar i u))
  have s : F ∈ M := by
    have t := parameter (T := fun _ => True) m.omega_mem trivial
    exact (Parameters.pairs m t t
      (Parameters.substitute (Pred.of_code m e) (v := u) (fun j => parameter (h j) trivial))).1
  let R := filterPairs (prod omegaZ K) fun i x => ∃ j ∈ omegaZ, pair i j ∈ F ∧ pair j x ∈ playZ c
  let g := fun l : Fin 3 => some (some (some l))
  have l : Expressible (fun _ (w : Three (Fin 3) → Z) =>
      ∃ j ∈ w (g 0), pair (w (some none)) j ∈ w (g 1) ∧ pair j (w none) ∈ w (g 2)) := by firstOrder
  have a : R ∈ M := Long.filter_in m (m.product m.omega_mem k) l (i := ![omegaZ,F,playZ c])
    (by intro i; fin_cases i; exact m.omega_mem; exact s; exact v) (fun _ _ _ => Iff.rfl)
  have eq : playZ (c ∘ f) = R := by
    ext x
    constructor
    · intro i
      obtain ⟨b,rfl⟩ := mem_range.mp i
      exact pair_filterPairs.mpr ⟨(play_isFunc _).1 i,_,natZ_in_omega (f b),
        pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨natZ_in_omega b,natZ_in_omega _⟩,
          (p b _).mpr rfl⟩,(at_nat c _).mpr rfl⟩
    intro i
    have w : R ⊆ prod omegaZ K := by unfold R filterPairs; exact sep_subset
    obtain ⟨j,t,_,_,rfl⟩ := mem_prod.mp (w i)
    obtain ⟨b,rfl⟩ := omegaZ_cases t
    obtain ⟨_,_,_,q,r⟩ := pair_filterPairs.mp i
    obtain rfl := (p _ _).mp (pair_filterPairs.mp q).2
    exact (at_nat _ _).mpr ((at_nat c _).mp r)
  rwa [eq]

end
end CanonicalContinuum.OwnMoves
