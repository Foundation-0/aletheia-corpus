import V3Reflection.DirectCoding
namespace V3Reflection
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "T₀" => Fixed M x

namespace Direct
open UniversalDet.Stronger.Cone UniversalDet.Boundary
variable {f g h : ℕ → ℕ}

open CanonicalContinuum.Arithmetic CanonicalContinuum.Collapse
variable {x y : Play (Letter K)} (s : W₀ ⊆ K)

open Classical
local notation "O" => natZ 0
local notation "E₂" => rounds Seat.first
local notation "O₂" => rounds Seat.second
variable {F₁ : Strategy (Letter K)}

local notation "I₀" => programs M
local notation "P₀" => Positions M W₀
local notation "B₀" => Book M


local notation "Sq" => prod K K
variable {σ : Strategy (Letter (prod K K))}

/-- A well formed component request has one tag (0 or 1) followed by
zero or more completed pairs. -/
def QueryShape (w K S o a p : Z) :=
  (pair o o ∈ p ∨ pair o a ∈ p) ∧
    ∃ i ∈ w, ∃ j ∈ w, pair i j ∈ S ∧ IsFunc j K p

def valid (l : List (Letter K)) :=
  (l[0]? = some (letter s 0) ∨ l[0]? = some (letter s 1)) ∧ ∃ i, l.length = 2*i+1

theorem shape (l : List (Letter K)) :
    QueryShape W₀ K O₂ O (natZ 1) (posZ l) ↔ valid s l := by
  have t (n : ℕ) : pair O (natZ n) ∈ posZ l ↔ l[0]? = some (letter s n) := by
    rw [posZ_iff]
    cases l with
    | nil => simp
    | cons x l =>
      simp only [List.getElem?_cons_zero, Option.some.injEq]
      exact ⟨fun h => Subtype.ext h.choose_spec.symm,fun h => ⟨by simp,congrArg Subtype.val h.symm⟩⟩
  rw [QueryShape,t,t,valid]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨i,j,_,_,e,h⟩
    obtain ⟨i,rfl⟩ := omegaZ_cases j
    obtain rfl := (rounds_at _ _ _).mp e
    have u : natZ l.length = natZ (2*i+1) := by
      ext a
      constructor
      · intro r
        obtain ⟨_,_,f⟩ := (isFunc_iff.mp (posZ_isFunc l)).2.2 _ r
        exact (pair_mem_prod.mp (h.1 f)).1
      intro r
      obtain ⟨_,_,f⟩ := (isFunc_iff.mp h).2.2 _ r
      exact (pair_mem_prod.mp ((posZ_isFunc l).1 f)).1
    exact ⟨i,natZ_inj.mp u⟩
  rintro ⟨i,e⟩
  exact ⟨_,natZ_in_omega i,_,natZ_in_omega l.length,(rounds_at .second _ _).mpr
    (congrArg natZ e.symm),posZ_isFunc _⟩

def strict (M : Z) (σ : Strategy (Letter Sq)) : Strategy (Letter K) :=
  fun l => if valid s l then packer s M σ l else letter s 0

theorem strict_mem (m : ModelsZF M) (k : K ∈ M) (h : strategyZ σ ∈ M) :
    strategyZ (strict s M σ) ∈ M := by
  let Q := QueryShape W₀ K O₂ O (natZ 1)
  let G := strategyZ (packer s M σ)
  let R := filterPairs (prod (Positions M K) K) fun l a =>
    (Q l ∧ pair l a ∈ G) ∨ (¬ Q l ∧ a = O)
  have e : R ∈ M := by
    let w := fun j : Fin 6 => some (some (some j))
    let P := fun (_ : Z) (v : Forcing.Three (Fin 6) → Z) =>
      let q := QueryShape (v (w 0)) (v (w 1)) (v (w 2)) (v (w 3)) (v (w 4)) (v (some none))
      (q ∧ pair (v (some none)) (v none) ∈ v (w 5)) ∨ (¬ q ∧ v none = v (w 3))
    have u : Expressible P := by unfold P;dsimp only; unfold QueryShape;firstOrder
    have r : InModel M ![W₀,K,O₂,O,natZ 1,G] := by
      intro j;fin_cases j;exact m.omega_mem;exact k;exact rounds_mem m _
      exact natZ_mem m _;exact natZ_mem m _;exact packer_mem s m k h
    exact Long.filter_in m (m.product (positions_in m k) k) u r (fun _ _ _ => Iff.rfl)
  suffices b : strategyZ (strict s M σ) = R by rwa [b]
  ext t
  have q (l : List (Letter K)) (a) (b : a ∈ K) :
      pair (posZ l) a ∈ R ↔ pair (posZ l) a ∈ strategyZ (strict s M σ) := by
    rw [show R = _ from rfl,pair_filterPairs,and_iff_right (pair_mem_prod.mpr ⟨position m k _,b⟩),
      strategyZ_at]
    unfold Q strict
    rw [shape s,strategyZ_at]
    by_cases v : valid s l
    · simp [v]
    simp only [v,ite_false,false_and,not_false_eq_true,true_and,false_or]
    exact eq_comm
  constructor
  · intro a
    obtain ⟨l,rfl⟩ := mem_range.mp a
    exact (q _ _ (strict s M σ l).property).mpr a
  intro a
  obtain ⟨_,l,_,b,rfl⟩ := mem_prod.mp (mem_sep.mp a).1
  obtain ⟨_,rfl⟩ := as_list l
  exact (q _ _ b).mp a

theorem strict_pack (m : ModelsZF M) (k : K ∈ M) (h : strategyZ σ ∈ M) :
    ∃ F : Strategy (Letter K), strategyZ F ∈ M ∧ Packed s F σ ∧
      ∀ l, ¬ valid s l → F l = letter s 0 := by
  refine ⟨_,strict_mem s m k h,?_,fun _ j => ite_eq_right j⟩
  intro z n
  let p := prefixAt (flatten z) (2*n)
  have a : valid s (letter s 0 :: p) := ⟨.inl rfl,n,by simp [p,Search.prefix_length]⟩
  have b : valid s (letter s 1 :: p) := ⟨.inr rfl,n,by simp [p,Search.prefix_length]⟩
  unfold strict
  rw [ite_eq_left a,ite_eq_left b]
  exact packed s m k σ z n
end Direct

end
end V3Reflection
