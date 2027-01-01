import V3Reflection.DirectChoice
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
variable {z : Play (Letter (prod K K))}
def Record (w K T R S z d : Z) :=
  ∀ i ∈ w, ∀ b ∈ T, pair i b ∈ z → ∃ a ∈ K, ∃ c ∈ K, b = pair a c ∧
    ∃ j ∈ w, ∃ k ∈ w, pair i j ∈ R ∧ pair i k ∈ S ∧ pair j a ∈ d ∧ pair k c ∈ d

theorem record_iff :
    Record W₀ K Sq E₂ O₂ (playZ z) (playZ x) ↔ x = flatten z := by
  have w : flatten z = alternate (left ∘ z) (right ∘ z) := rfl
  rw [w]
  constructor
  · intro h
    funext n
    let i := n/2
    obtain ⟨_,_,_,_,e,_,_,_,_,r,t,a,b⟩ :=
      h _ (natZ_in_omega i) _ (z i).property ((at_nat z i).mpr rfl)
    obtain ⟨rfl,rfl⟩ := pair_inj.mp ((parts (z i)).symm.trans e)
    obtain rfl := (rounds_at .first _ _).mp r
    obtain rfl := (rounds_at .second _ _).mp t
    rcases (show n = 2*i ∨ n = 2*i+1 by unfold i;omega) with e|e
    · rw [e,even]; exact Subtype.ext ((at_nat _ _).mp a)
    rw [e,odd];exact Subtype.ext ((at_nat _ _).mp b)
  rintro rfl _ u _ _ a
  obtain ⟨i,rfl⟩ := omegaZ_cases u
  obtain rfl := (at_nat _ _).mp a
  exact ⟨_,(left (z i)).property,_,(right (z i)).property,parts _,_,natZ_in_omega _,
    _,natZ_in_omega _,(rounds_at .first _ _).mpr rfl,(rounds_at .second _ _).mpr rfl,
    (at_nat _ (2*i)).mpr (congrArg Subtype.val (even _ _ _)),
    (at_nat _ (2*i+1)).mpr (congrArg Subtype.val (odd _ _ _))⟩

theorem side_mem (m : ModelsZF M) (k : K ∈ M) (a : playZ z ∈ M) (j : Bool) :
    playZ ((if j then left else right) ∘ z) ∈ M := by
  let f (b d : Z) := ∃ p ∈ K, ∃ q ∈ K, b = pair p q ∧ (if j then p = d else q = d)
  let F := filterPairs (prod Sq K) f
  have g : F ∈ M := by
    let P := fun (_ : Z) (v : Forcing.Three (Fin 1) → Z) =>
      ∃ p ∈ v (some (some (some 0))), ∃ q ∈ v (some (some (some 0))),
        v (some none) = pair p q ∧ (if j then p = v none else q = v none)
    have c : Expressible P := by cases j <;> simp only [P, Bool.false_eq_true,ite_false,ite_true] <;> firstOrder
    exact Long.filter_in m (m.product (m.product k k) k) c
      (show InModel M ![K] by intro h;fin_cases h;exact k) (fun _ _ _ => Iff.rfl)
  apply decoded_mem m (m.product k k) k g _ a
  intro b d u
  rw [show F = filterPairs (prod Sq K) f by rfl,pair_filterPairs,
    and_iff_right (pair_mem_prod.mpr ⟨b.property,u⟩)]
  constructor
  · rintro ⟨_,_,_,_,e,t⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp ((parts b).symm.trans e)
    cases j <;> exact t
  intro h
  exact ⟨_,(left b).property,_,(right b).property,parts b,by cases j <;> exact h⟩

theorem flattened (m : ModelsZF M) (k : K ∈ M) (a : playZ z ∈ M) :
    playZ (flatten z) ∈ M := woven m k (x := left ∘ z) (y := right ∘ z)
      (side_mem m k a true) (side_mem m k a false)

def Round (M w K T R S I P H z : Z) :=
  ∃ d ∈ M, IsFunc w K d ∧ Record w K T R S z d ∧
    ∃ Y ∈ M, Generates w K R S I d Y ∧
      ∃ r ∈ Y, Trace w K R d r ∧ ∃ u ∈ Y, ∃ v ∈ Y,
        Trace w K R r u ∧ Trace w K S r v ∧ Score M w K R S I P H Y u v

theorem round_code (w k t r q i p h z : ι) :
    Expressible (fun M a => Round M (a w) (a k) (a t) (a r) (a q) (a i) (a p) (a h) (a z)) := by
  unfold Round
  apply Expressible.bound
  apply Expressible.conj (by firstOrder)
  apply Expressible.conj (by unfold Record;firstOrder)
  apply Expressible.bound
  apply Expressible.conj (generates_code _ _ _ _ _ _ _)
  apply Expressible.bounded
  apply Expressible.conj (by unfold Trace;firstOrder)
  iterate 2 apply Expressible.bounded
  iterate 2 apply Expressible.conj (by unfold Trace;firstOrder)
  apply score_code

def payoff (M K : Z) := (sequences M (prod K K)).sep
  (Round M W₀ K (prod K K) E₂ O₂ (programs M) (Positions M W₀) (Book M))

theorem payoff_od (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal) :
    IsPayoff M Sq (payoff M K) ∧ OD M (payoff M K) := by
  have a : Def M (Params {∅}) K := parameter k (.inl o)
  have q := a.product a m
  have b := words_def m q
  have d : Def M (Params {∅}) (payoff M K) := by
    let P := fun M (v : Option (Fin 9) → Z) =>
      v none ∈ v (some 0) ∧ Round M (v (some 1)) (v (some 2)) (v (some 3))
        (v (some 4)) (v (some 5)) (v (some 6)) (v (some 7)) (v (some 8)) (v none)
    have c : Expressible P := by unfold P;apply Expressible.conj (by firstOrder);apply round_code
    apply Def.subsets m b (show payoff M K ⊆ sequences M Sq from sep_subset)
      c ![sequences M Sq,W₀,K,Sq,E₂,O₂,I₀,P₀,B₀]
    · intro j;fin_cases j;exact b;exact omega_def m;exact a;exact q
      exact plain (rounds_od m _);exact plain (rounds_od m _);exact plain (programs_od m)
      exact plain (positions_od m);exact plain (book_od m)
    intro z _
    rw [payoff,mem_sep]
    rfl
  exact ⟨payoff_of_sub m d.1 sep_subset,unparam m d⟩

theorem guarded (m : ModelsZF M) (k : K ∈ M) :
    Guard s M (payoff M K) (fun Y => (result M K Y).1) (fun Y => (result M K Y).2) := by
  intro z h
  have j := flattened m k h
  have g := words_in s m k j
  have e : track .first (flatten z) = left ∘ z := funext fun n =>
    even (left ∘ z) (right ∘ z) n
  rw [payoff,mem_sep,and_iff_right ((play_mem _).mpr h),← score_iff m k g,← e]
  constructor
  · rintro ⟨d,_,p,t,Y,_,r,a,b,l,u,c,v,f,m₁,m₂,w⟩
    obtain ⟨_,rfl⟩ := isFunc_iff_play.mp p
    obtain rfl := record_iff.mp t
    obtain rfl := (generates_iff s m).mp r
    obtain ⟨_,_,rfl⟩ := (word_eq s).mp b
    obtain ⟨_,_,rfl⟩ := (word_eq s).mp c
    obtain ⟨_,_,rfl⟩ := (word_eq s).mp f
    rw [(trace_iff _ _ _).mp m₁,(trace_iff _ _ _).mp m₂,(trace_iff _ _ _).mp l] at w
    exact w
  intro w
  have j := closed s .first (includes s (flatten z))
  exact ⟨_,flattened m k h,play_isFunc _,record_iff.mpr rfl,_,g,(generates_iff s m).mpr rfl,
    _,j,(trace_iff _ _ _).mpr rfl,_,closed s .first j,_,closed s .second j,
    (trace_iff _ _ _).mpr rfl,(trace_iff _ _ _).mpr rfl,w⟩
end Direct

end
end V3Reflection
