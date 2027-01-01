import V3Reflection.DirectHistory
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

def NextAnswer (w K R S o P Q H F Z₀ p a : Z) :=
  ∃ n ∈ w, IsFunc n K p ∧ ∃ i ∈ w, (pair i n ∈ R ∧ pair i a ∈ Z₀) ∨
    (pair i n ∈ S ∧ answer w K R S o P Q H F p a i)

def solver (F : Strategy (Letter K)) (z : Play (Letter K)) : Strategy (Letter K) :=
  fun p => alternate z (call s F p) p.length

theorem next_iff (m : ModelsZF M) (k : K ∈ M) (F : Strategy (Letter K))
    (p : List (Letter K)) (a : Z) :
    NextAnswer W₀ K E₂ O₂ O (Positions M W₀) (Positions M K) (Book M) (strategyZ F) (playZ z)
      (posZ p) a ↔ (solver s F z p).val = a := by
  constructor
  · rintro ⟨n,b,t,i,j,h⟩
    obtain ⟨n,rfl⟩ := omegaZ_cases b
    obtain ⟨u,q,w⟩ := posZ_onto t
    obtain rfl := posZ_injective w
    obtain ⟨i,rfl⟩ := omegaZ_cases j
    rw [solver,q]
    rcases h with ⟨l,v⟩|⟨l,v⟩
    · rw [← natZ_inj.mp ((rounds_at .first i _).mp l),playerIndex,even]
      exact (at_nat _ _).mp v
    rw [← natZ_inj.mp ((rounds_at .second i _).mp l),playerIndex,odd]
    exact (answer_iff s m k F _ i a).mp v
  intro h
  refine ⟨_,natZ_in_omega _,posZ_isFunc _,_,natZ_in_omega (p.length/2),?_⟩
  change (alternate z (call s F p) p.length).val = _ at h
  rcases (show 2*(p.length / 2) = p.length ∨ 2*(p.length/2)+1 = p.length by omega) with e|e
  · refine .inl ⟨(rounds_at .first _ _).mpr (congrArg natZ e),(at_nat _ _).mpr ?_⟩
    rwa [← e,even] at h
  refine .inr ⟨(rounds_at .second _ _).mpr (congrArg natZ e),(answer_iff s m k _ _ _ _).mpr ?_⟩
  rwa [← e,odd] at h

set_option maxHeartbeats 1600000 in
theorem solver_mem (m : ModelsZF M) (k : K ∈ M) (a : strategyZ F₁ ∈ M) (h : playZ z ∈ M) :
    strategyZ (solver s F₁ z) ∈ M := by
  let V := ![W₀,K,E₂,O₂,O,Positions M W₀,Positions M K,Book M,strategyZ F₁,playZ z]
  have i : InModel M V := by
    intro j;fin_cases j;exact m.omega_mem;exact k;exact rounds_mem m _;exact rounds_mem m _
    exact natZ_mem m _;exact positions_in m m.omega_mem;exact positions_in m k
    exact book_mem m;exact a;exact h
  let P := fun (_ : Z) (v : Option (Fin 10) → Z) =>
    ∃ p ∈ v (some 6), ∃ t ∈ v (some 1), v none = pair p t ∧
      NextAnswer (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4))
        (v (some 5)) (v (some 6)) (v (some 7)) (v (some 8)) (v (some 9)) p t
  have c : Expressible P := by unfold P NextAnswer answer rewriteList readAt; firstOrder
  suffices e : strategyZ (solver s F₁ z) = (prod (Positions M K) K).sep fun b => P M (bindVar b V) by
    rw [e]
    exact c.sep m (m.product (positions_in m k) k) V i
  ext b
  rw [mem_sep]
  constructor
  · intro h
    obtain ⟨l,rfl⟩ := mem_range.mp h
    have x := position m k l
    have y := (solver s F₁ z l).property
    exact ⟨pair_mem_prod.mpr ⟨x,y⟩,_,x,_,y,rfl,(next_iff s m k F₁ _ _).mpr rfl⟩
  rintro ⟨_,p,j,t,_,e,u⟩
  obtain ⟨p,rfl⟩ := as_list (show p ∈ Positions M K from j)
  change b = _ at e
  rw [e]
  exact (strategyZ_at _ _ _).mpr ((next_iff s m k F₁ _ _).mp u)

def Evaluates (F : Strategy (Letter K)) (x : Play (Letter K)) :=
  ∀ l : List ℕ, x (2*d l+1) = F (l.map (enum s x))

def output (l : List ℕ) := 4 * d l + 2
theorem output_prim : Primrec output :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 4) d_prim) (.const 2)

theorem index_at (e : Evaluates s F₁ x) (l : List ℕ) :
    enum s x (output l) = F₁ (l.map (enum s x)) := by
  rw [output,show 4*d l+2 = 2*(2*d l+1) by omega,enum,even]
  exact e l

theorem evaluate (m : ModelsZF M) (k : K ∈ M) (a : strategyZ F₁ ∈ M) (h : playZ z ∈ M) :
    ∃ x : Play (Letter K), playZ x ∈ M ∧ (∀ n, x (2*n) = z n) ∧ Evaluates s F₁ x ∧
      (∀ l, enum s x (output l) = F₁ (l.map (enum s x))) ∧
      (∀ i, (¬ ∃ l, d l = i) → x (2*i+1) = letter s 0) := by
  let t := solver s F₁ z
  let x := against t t
  have j := solver_mem s m k a h
  have v (n : ℕ) : x n = alternate z (call s F₁ (prefixAt x n)) n := by
    suffices q : x n = t (prefixAt x n) by
      rw [q]; unfold t solver;rw [Search.prefix_length]
    cases c : turn n with
    | first => exact against_first t t n c
    | second => exact against_second t t n c
  have e : Evaluates s F₁ x := by
    intro l
    rw [v,odd,call_at]
    refine congrArg F₁ (List.map_congr_left fun i b => ?_)
    have u : i/2 < 2*d l+1 := by have := d_lt b;omega
    unfold enum alternate
    split
    · rw [pad,List.getD_eq_getElem?_getD,List.getD_getElem?,dite_eq_left
        (show i/2 < (prefixAt x (2*d l+1)).length by rw [Search.prefix_length];exact u)]
      simp only [prefixAt,List.getElem_ofFn]
    rfl
  refine ⟨x,Match.internal m k j j,fun n => (v _).trans (even _ _ n),e,index_at s e,?_⟩
  intro i b
  rw [v,odd,call,dite_eq_right b]
end Direct

end
end V3Reflection
