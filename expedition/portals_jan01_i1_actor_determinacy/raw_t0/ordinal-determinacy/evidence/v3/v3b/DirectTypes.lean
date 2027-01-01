import V3Reflection.DirectStrict

namespace CheckDirect
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Arithmetic CanonicalContinuum.Collapse
open UniversalDet.Search.Code.Small CanonicalContinuum.Long CanonicalContinuum.Labels
open CanonicalContinuum UniversalDet.OrdinalDefinition V3Reflection V3Reflection.Direct

variable {M D K A B C z₀ : Z} {ν : UniversalDet.Ord}
variable {x y z : Play (Letter K)} {i : Seat} {f : ℕ → ℕ}
variable {F : Strategy (Letter K)} {σ : Strategy (Letter (prod K K))}
variable {u : Play (Letter (prod K K))} (s : omegaZ ⊆ K)
local notation "w₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0

example (x : Play (Letter K)) (n : ℕ) :
    enum s x (2*n) = x n ∧ enum s x (2*n+1) = letter s n :=
  ⟨even _ _ _,odd _ _ _⟩

example (a : Computable f) (x : Play (Letter K)) :
    Computable (alternate f (fun n => 2*n+1)) ∧
      enum s (enum s x ∘ f) = enum s x ∘ alternate f (fun n => 2*n+1) :=
  translation s a x

example (h : playZ y ∈ words s x) : words s y ⊆ words s x := nested s h

example (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal) (a : playZ x ∈ M) :
    words s x ∈ Fixed M (playZ x) ∧ EqualSize (Fixed M (playZ x)) w₀ (words s x) ∧
      Interleaves (words s x) := in_fixed s m k o a

example : Primrec d ∧ Function.Injective d ∧ ∀ l : List ℕ, ∀ n ∈ l, n < d l :=
  ⟨d_prim,d_injective,fun _ _ h => d_lt h⟩

example (m : ModelsZF M) (k : K ∈ M) (h : strategyZ F ∈ M) (a : playZ z ∈ M) :
    ∃ x : Play (Letter K), playZ x ∈ M ∧ (∀ n, x (2*n) = z n) ∧
      (∀ l, x (2*d l+1) = F (l.map (enum s x))) ∧
      (∀ l, enum s x (4*d l+2) = F (l.map (enum s x))) ∧
      (∀ n, (¬ ∃ l, d l = n) → x (2*n+1) = letter s 0) :=
  evaluate s m k h a

example (m : ModelsZF M) (k : ν.toZFSet ∈ M) (o : Ω₀ ≤ ν) :
    ∃ G ∈ Construct.sectionL M ∅ ∅, OD M G ∧
      Approx.Surjects ν.toZFSet (prod ν.toZFSet ν.toZFSet) G ∧ One ν.toZFSet G :=
  constructible_coding m k o

example (m : ModelsZF M) (k : K ∈ M) (h : strategyZ σ ∈ M) :
    ∃ H : Strategy (Letter K), strategyZ H ∈ M ∧
      (∀ v : Play (Letter (prod K K)), ∀ n,
        H (letter s 0 :: prefixAt (flatten v) (2*n)) = left (σ (prefixAt v n)) ∧
        H (letter s 1 :: prefixAt (flatten v) (2*n)) = right (σ (prefixAt v n))) ∧
      ∀ l, ¬ valid s l → H l = letter s 0 :=
  strict_pack s m k h

example (h : Packed s F σ) (e : Evaluates s F x) (c : Computable f)
    (r : Runs i σ (send x) (enum s x ∘ f) u) :
    (track (other i) (left ∘ u) = enum s x ∘ f ∧
      track i (left ∘ u) = enum s x ∘ responses i (reply i) f ∧
      track (other i) (right ∘ u) = x) ∧
    playZ (flatten u) ∈ words s x ∧ playZ x ∈ words s (flatten u) ∧
      words s (flatten u) = words s x :=
  ⟨Direct.projection s h e r,full_record s h e c r⟩

example (m : ModelsZF M) (k : K ∈ M) (a : playZ z ∈ M)
    {P Q : Z → Z} (g : Guard s M A P Q) (w : Wins M (prod K K) A i) :
    Primrec (reply i) ∧ ∃ x : Play (Letter K), playZ x ∈ M ∧ (∀ n, x (2*n) = z n) ∧
    ∀ f : ℕ → ℕ, Computable f →
      let input := playZ (enum s x ∘ f)
      let result := playZ (enum s x ∘ responses i (reply i) f)
      match i with
      | .first => (input ∈ Q (words s x) ↔ result ∉ P (words s x))
      | .second => (input ∈ P (words s x) ↔ result ∈ Q (words s x)) :=
  by cases i <;> exact score_on_all_indices s m k a g w

example {p : List ℕ → ℕ} :
    Computable p ↔ ∃ g : ℕ → ℕ, Computable g ∧ g ∘ d = p := total_iff

example (m : ModelsZF M) (p f g : ℕ → ℕ) :
    (programRule w₀ (Positions M w₀) (Book M) (tape p) (tape f) (tape g) .first ↔
      (fun n => p (d (prefixAt f n))) = g) ∧
    (programRule w₀ (Positions M w₀) (Book M) (tape p) (tape f) (tape g) .second ↔
      (fun n => p (d (prefixAt f (n+1)))) = g) :=
  ⟨rule_iff m .first p f g,rule_iff m .second p f g⟩

example (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal) (a : playZ x ∈ M) :
    Direct.rules M K (words s x) ∈ Fixed M (playZ x) ∧
      Lists (Fixed M (playZ x)) w₀ (Direct.rules M K (words s x)) :=
  rules_in_fixed s m k o a

example (m : ModelsZF M) (t : ModelsZF D) :
    Comp M K (words s x) B C ↔ Comp D K (words s x) B C := comp_same m t

example (m : ModelsZF M) :
    Comp M K (words s x) B C ↔
      ∃ y : Play (Letter K), words s y = words s x ∧
        ∃ p : List ℕ → ℕ, Computable p ∧ ∃ i, Signed s y i p B C := comp_iff s m

example (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal) :
    IsPayoff M (prod K K) (payoff M K) ∧ OD M (payoff M K) := payoff_od m k o

example {z₀' : Play (Letter ν.toZFSet)} (m : ModelsZF M) (k : ν.toZFSet ∈ M) (o : Ω₀ ≤ ν) (a : playZ z₀' ∈ M)
    (det : DeterminedOD M ν.toZFSet) :
    let r := Ordinal.toZFSet_subset_toZFSet_iff.mpr o
    ∃ x : Play (Letter ν.toZFSet), playZ x ∈ M ∧ (∀ n, x (2*n) = z₀' n) ∧
      (∀ B ∈ family M (words r x), ∀ C ∈ family M (words r x),
        ∃ y : Play (Letter ν.toZFSet), words r y = words r x ∧
          ∃ p : List ℕ → ℕ, Computable p ∧ ∃ i, Signed r y i p B C) ∧
      ∃ α, Next (Fixed M (playZ x)) Ω₀ α ∧
        EqualSize (Fixed M (playZ x)) α.toZFSet (space (Fixed M (playZ x)) w₀) :=
  recursive_extension m k o det a

example (m : ModelsZFC M) (k : ν.toZFSet ∈ M) (o : Ω₀ ≤ ν)
    (det : ∀ A, IsPayoff M ν.toZFSet A → OD M A → WinnerIn M ν.toZFSet A)
    (a : z₀ ∈ sequences M ν.toZFSet) :
    (∃ x ∈ sequences M ν.toZFSet,
      (∀ (n : ℕ) t, pair (natZ (2*n)) t ∈ x ↔ pair (natZ n) t ∈ z₀) ∧
      Fixed M z₀ ⊆ Fixed M x ∧ ModelsZFC (Fixed M x) ∧
      ∃ α, Next (Fixed M x) Ω₀ α ∧
        EqualSize (Fixed M x) α.toZFSet (space (Fixed M x) w₀) ∧
        ∀ β, Next M Ω₀ β → α ≤ β) ∧
    ∀ β, Next M Ω₀ β → Lists M β.toZFSet (DefinableReals M z₀) :=
  direct_ordinal_games m k o det a

end CheckDirect

