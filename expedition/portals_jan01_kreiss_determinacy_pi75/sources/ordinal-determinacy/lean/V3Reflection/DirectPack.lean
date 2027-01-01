import V3Reflection.DirectEval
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
variable {F₁ : Strategy (Letter K)} {z : Play (Letter K)}

local notation "Sq" => prod K K
variable {σ : Strategy (Letter (prod K K))}
def left (u : Letter Sq) := (Companion.unpack u).1
def right (u : Letter Sq) := (Companion.unpack u).2
theorem join_left (a b : Letter K) : left (move a b) = a := by rw [left,unpack_move]
theorem join_right (a b : Letter K) : right (move a b) = b := by rw [right,unpack_move]
theorem both (u : Letter Sq) : move (left u) (right u) = u := Subtype.ext (parts u).symm


def dropOne (K p : Z) := (prod W₀ K).sep fun t =>
  ∃ i ∈ W₀, ∃ a ∈ K, t = pair i a ∧ pair (insert i i) a ∈ p
def ask (K H p : Z) := ev H (pair (ev p O) (dropOne K p))

theorem ask_fn (m : ModelsZF M) (k : K ∈ M) (h : H ∈ M) :
    Fn M (ask K H) := by
  have w := m.omega_mem
  have o := natZ_mem m 0
  have e := m.empty
  unfold ask dropOne
  model
  apply Tm.adjoin m <;> model

theorem shifted (a : Letter K) (l : List (Letter K)) :
    dropOne K (posZ (a::l)) = posZ l := by
  ext t
  constructor
  · intro u
    obtain ⟨i,v,b,_,rfl,w⟩ := (mem_sep.mp u).2
    obtain ⟨i,rfl⟩ := omegaZ_cases v
    rw [← natZ_step,posZ_iff] at w
    obtain ⟨h,rfl⟩ := w
    exact posZ_at l i (by simpa using h)
  intro u
  obtain ⟨i,v,rfl⟩ := (posZ_mem_iff _ _).mp u
  apply mem_sep.mpr
  refine ⟨pair_mem_prod.mpr ⟨natZ_in_omega i,l[i].property⟩,_,natZ_in_omega i,_,l[i].property,rfl,?_⟩
  rw [← natZ_step]
  exact posZ_at (a::l) (i+1) (by simpa)

theorem ask_eq {G : Z} (a : Letter K) (l : List (Letter K)) :
    ask K G (posZ (a::l)) = ev G (pair a.val (posZ l)) := by
  have e := ev_eq (isFunc_unique (posZ_isFunc (a::l))) (posZ_at _ 0 (by simp))
  rw [ask,shifted,e];rfl

theorem ask_valid (s : W₀ ⊆ K) (h : H = requests M K (strategyZ σ)) (p : Z) :
    ask K H p ∈ K := by
  subst H
  let u := pair (ev p O) (dropOne K p)
  let G := requests M K (strategyZ σ)
  by_cases b : ∃ y, pair u y ∈ G
  · obtain ⟨y,t⟩ := b
    have e := (pair_mem_prod.mp (pair_filterPairs.mp t).1).2
    change ev G u ∈ K
    rw [ev_eq (requests_unique (strategy_unique σ)) t]
    exact e
  have a : ev G u = ∅ := by
    ext y
    refine iff_of_false ?_ (notMem_empty _)
    intro t
    obtain ⟨z,i,_⟩ := mem_sUnion.mp t
    exact b ⟨z,(mem_sep.mp i).2⟩
  have j := s (natZ_in_omega 0)
  have e : O = ∅ := by simp [natZ]
  change ev G u ∈ K
  rw [a,← e]
  exact j

def packer (M : Z) (σ : Strategy (Letter Sq)) : Strategy (Letter K) :=
  fun p => ⟨_,ask_valid s (M := M) (σ := σ) rfl (posZ p)⟩

theorem packer_mem (m : ModelsZF M) (k : K ∈ M) (h : strategyZ σ ∈ M) :
    strategyZ (packer s M σ) ∈ M := by
  let G := requests M K (strategyZ σ)
  suffices e : strategyZ (packer s M σ) = graphOn (Positions M K) (ask K G) by
    rw [e];exact graph_mem (q := ask K G) m (positions_in m k) (ask_fn m k (requests_mem m k h))
  ext t
  rw [strategyZ,mem_range,mem_graphOn]
  constructor
  · rintro ⟨l,rfl⟩;exact ⟨_,position m k l,rfl⟩
  rintro ⟨p,v,rfl⟩
  obtain ⟨l,rfl⟩ := as_list v
  exact ⟨l,rfl⟩

def Packed (F : Strategy (Letter K)) (σ : Strategy (Letter Sq)) :=
  ∀ z : Play (Letter Sq), ∀ n,
    F (letter s 0 :: prefixAt (flatten z) (2*n)) = left (σ (prefixAt z n)) ∧
    F (letter s 1 :: prefixAt (flatten z) (2*n)) = right (σ (prefixAt z n))

theorem packed (m : ModelsZF M) (k : K ∈ M) (σ : Strategy (Letter Sq)) :
    Packed s (packer s M σ) σ := by
  intro z n
  let p := prefixAt z n
  let q := prefixAt (flatten z) (2*n)
  let u := σ p
  have h (i : ℕ) (y : Letter K)
      (v : (natZ i = O ∧ y.val = (left u).val) ∨
        (natZ i ≠ O ∧ y.val = (right u).val)) :
      packer s M σ (letter s i :: q) = y := by
    apply Subtype.ext
    change ask K (requests M K (strategyZ σ)) (posZ (letter s i :: q)) = _
    rw [ask_eq]
    apply ev_eq (requests_unique (strategy_unique σ))
    have g := natZ_in_omega i
    have d := position m k q
    exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨g,d⟩,y.property⟩,
      _,g,_,d,rfl,_,position m (m.product k k) p,flat z n,_,u.property,
      _,(left u).property,_,(right u).property,(strategyZ_at σ p _).mpr rfl,parts u,v⟩
  exact ⟨h 0 _ (.inl ⟨rfl,rfl⟩),h 1 _ (.inr ⟨by simp [natZ_inj],rfl⟩)⟩

theorem packed_evaluation (m : ModelsZF M) (k : K ∈ M) (h : strategyZ σ ∈ M) (b : playZ z ∈ M) :
    ∃ F : Strategy (Letter K), strategyZ F ∈ M ∧ Packed s F σ ∧
    ∃ x : Play (Letter K), playZ x ∈ M ∧ (∀ n, x (2*n) = z n) ∧ Evaluates s F x ∧
      ∀ l, enum s x (4*d l+2) = F (l.map (enum s x)) := by
  have i := packer_mem s m k h
  obtain ⟨x,j,r,a,v,_⟩ := evaluate s m k i b
  exact ⟨_,i,packed s m k σ,x,j,r,a,v⟩
end Direct

end
end V3Reflection
