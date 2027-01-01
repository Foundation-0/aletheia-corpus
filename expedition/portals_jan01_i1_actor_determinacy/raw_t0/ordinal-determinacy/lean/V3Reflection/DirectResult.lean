import V3Reflection.DirectPayoff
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


/-- Exact rule codes without a seat or sign. For each seat, any total recursive
finite-list program is covered. Values of its tape outside the image of d may vary. -/
def rules (M K Y : Z) :=
  prod (Y.sep (fun y => Generates W₀ K E₂ O₂ (programs M) y Y)) (programs M)

theorem rules_mem (m : ModelsZF M) (k : K ∈ M) (a : Y ∈ M) : rules M K Y ∈ M := by
  let v := ![W₀,K,E₂,O₂,I₀,Y]
  have t := (generates_code (some 0) (some 1) (some 2) (some 3) (some 4) none
    (some 5)).sep m a v (by intro j;fin_cases j;exact m.omega_mem;exact k;exact rounds_mem m _
                            exact rounds_mem m _;exact programs_in m;exact a)
  exact m.product t (programs_in m)

theorem rules_iff (m : ModelsZF M) :
    q ∈ rules M K (words s x) ↔ ∃ y : Play (Letter K), words s y = words s x ∧
      ∃ g : ℕ → ℕ, Computable g ∧ q = pair (playZ y) (tape g) := by
  rw [rules,mem_prod]
  constructor
  · rintro ⟨y,b,p,c,rfl⟩
    obtain ⟨j,h⟩ := mem_sep.mp b
    obtain ⟨_,_,rfl⟩ := (word_eq s).mp j
    obtain ⟨_,u,rfl⟩ := (recursive m).mp c
    exact ⟨_,((generates_iff s m).mp h).symm,_,u,rfl⟩
  rintro ⟨y,e,g,c,rfl⟩
  rw [← e]
  exact ⟨_,mem_sep.mpr ⟨includes s y,(generates_iff s m).mpr rfl⟩,
    _,(recursive m).mpr ⟨_,c,rfl⟩,rfl⟩

theorem rules_in_fixed (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal)
    (a : playZ x ∈ M) :
    rules M K (words s x) ∈ Fixed M (playZ x) ∧
    Lists (Fixed M (playZ x)) W₀ (rules M K (words s x)) := by
  have t := fixedZF m a
  have kk := Parameters.ord_mem (T := {playZ x}) m k o
  have j := (graph_iff m a k o (play_isFunc x)).mpr (own a)
  have u := words_in s t kk j
  have c := Referee.list_product t t.omega_mem le_rfl u (programs_in t)
    (list_upper s t kk j) (list_lower t (zero_in t))
  rw [rules,abstracted m t]
  refine ⟨rules_mem t kk u,c.adjust (fun _ r => r) ?_⟩
  intro y h
  obtain ⟨_,i,_,v,rfl⟩ := mem_prod.mp h
  exact pair_mem_prod.mpr ⟨(mem_sep.mp i).1,v⟩

theorem recursive_extension {z : Play (Letter ν.toZFSet)}
    (m : ModelsZF M) (k : ν.toZFSet ∈ M) (o : Ω₀ ≤ ν)
    (d : DeterminedOD M ν.toZFSet) (b : playZ z ∈ M) :
    let s := Ordinal.toZFSet_subset_toZFSet_iff.mpr o
    ∃ x : Play (Letter ν.toZFSet), playZ x ∈ M ∧ (∀ n, x (2*n) = z n) ∧
      (∀ B ∈ family M (words s x), ∀ C ∈ family M (words s x),
        ∃ y : Play (Letter ν.toZFSet), words s y = words s x ∧
          ∃ p : List ℕ → ℕ, Computable p ∧ ∃ i, Signed s y i p B C) ∧
      ∃ α, Next (Fixed M (playZ x)) Ω₀ α ∧
        EqualSize (Fixed M (playZ x)) α.toZFSet (space (Fixed M (playZ x)) W₀) := by
  intro w
  obtain ⟨a,l⟩ := payoff_od m k (isOrdinal_toZFSet _)
  obtain ⟨i,g,x,j,e,h⟩ := selected_pair m k o d b a l (guarded w m k)
  have u := comparisons w m k j ((comp_iff w m).mpr ⟨_,rfl,_,g.to_comp,i,h⟩)
  exact ⟨x,j,e,fun B b C c => (comp_iff w m).mp (u B b C c),
    direct_arithmetic w m k (isOrdinal_toZFSet _) j u⟩

theorem direct_ordinal_games (m : ModelsZFC M) (k : ν.toZFSet ∈ M) (o : Ω₀ ≤ ν)
    (d : DeterminedOD M ν.toZFSet) (a : z ∈ sequences M ν.toZFSet) :
    (∃ x ∈ sequences M ν.toZFSet,
      (∀ (n : ℕ) t, pair (natZ (2*n)) t ∈ x ↔ pair (natZ n) t ∈ z) ∧
      Fixed M z ⊆ Fixed M x ∧ ModelsZFC (Fixed M x) ∧
      ∃ α, Next (Fixed M x) Ω₀ α ∧
        EqualSize (Fixed M x) α.toZFSet (space (Fixed M x) W₀) ∧
        ∀ β, Next M Ω₀ β → α ≤ β) ∧
    ∀ β, Next M Ω₀ β → Lists M β.toZFSet (DefinableReals M z) := by
  obtain ⟨b,r⟩ := word.mp a
  obtain ⟨z,rfl⟩ := isFunc_iff_play.mp r
  obtain ⟨x,j,e,_,α,n,p⟩ := recursive_extension m.1 k o d b
  have h : ∀ (n : ℕ) t, pair (natZ (2*n)) t ∈ playZ x ↔ pair (natZ n) t ∈ playZ z := by
    intro i t
    rw [at_nat,at_nat,e]
  have v := (play_mem _).mpr j
  have l := even_inclusion m.1 k (isOrdinal_toZFSet _) a v h
  refine ⟨⟨_,v,h,l,fixedZFC m.1 j,α,n,p,fun _ q => omega1_le n q⟩,?_⟩
  intro β q
  rw [definable_reals_eq m.1 b]
  apply V3Main.ambient m j _ n p q
  intro t u
  exact word.mpr ⟨l (word.mp u).1,(word.mp u).2⟩
end Direct

end
end V3Reflection
