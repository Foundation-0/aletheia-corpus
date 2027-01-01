import V3Reflection.DirectProgram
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
variable {σ : Strategy (Letter (prod K K))} {i : Seat} {u : Play (Letter (prod K K))}

def Guard (M A : Z) (B C : Z → Z) :=
  ∀ w : Play (Letter Sq), playZ w ∈ M →
    (playZ w ∈ A ↔
      (playZ (track .first (left ∘ w)) ∈ B (words s (flatten w)) ↔
        playZ (track .second (left ∘ w)) ∉ C (words s (flatten w))))

def Signed (x : Play (Letter K)) (i : Seat) (p : List ℕ → ℕ) (B C : Z) :=
  ∀ f : ℕ → ℕ, Computable f →
    let input := playZ (enum s x ∘ f)
    let result := playZ (enum s x ∘ responses i p f)
    match i with
    | .first => (input ∈ C ↔ result ∉ B)
    | .second => (input ∈ B ↔ result ∈ C)

theorem outputs {p : List ℕ → ℕ} (c : Computable p) (a : Computable f) (x : Play (Letter K))
    (i : Seat) :
    playZ (enum s x ∘ f) ∈ words s x ∧ playZ (enum s x ∘ responses i p f) ∈ words s x :=
  ⟨(word_iff s).mpr ⟨_,a,rfl⟩,(word_iff s).mpr ⟨_,recursive_output c a i,rfl⟩⟩

theorem signed_unique {p₁ : List ℕ → ℕ} (q : Signed s x i p₁ B C) (t : Signed s x i p₁ D U)
    (u : B ⊆ words s x) (v : C ⊆ words s x) (a : D ⊆ words s x) (b : U ⊆ words s x) :
    ((i = .first ∧ B = D) → C = U) ∧ ((i = .second ∧ C = U) → B = D) := by
  constructor
  · rintro ⟨rfl,rfl⟩
    ext y
    by_cases h : y ∈ words s x
    · obtain ⟨f,c,rfl⟩ := (word_eq s).mp h
      exact (q f c).trans (t f c).symm
    exact iff_of_false (fun j => h (v j)) (fun j => h (b j))
  rintro ⟨rfl,rfl⟩
  ext y
  by_cases h : y ∈ words s x
  · obtain ⟨f,c,rfl⟩ := (word_eq s).mp h
    exact (q f c).trans (t f c).symm
  exact iff_of_false (fun j => h (u j)) (fun j => h (a j))

theorem send_internal (m : ModelsZF M) (k : K ∈ M) (a : playZ x ∈ M) :
    scriptZ (send x) ∈ M :=
  feed_mem m k k (fun _ j => j) a

theorem tested {B C : Z → Z}
    (m : ModelsZF M) (k : K ∈ M) (h : strategyZ σ ∈ M)
    (j : playZ x ∈ M) (v : Packed s F₁ σ) (e : Evaluates s F₁ x)
    (g : Guard s M A B C)
    (w : ∀ u : Play (Letter Sq), playZ u ∈ M →
      UniversalDet.Follows i σ u → Companion.Outcome i A (playZ u)) :
    Signed s x i (reply i) (B (words s x)) (C (words s x)) := by
  intro f c
  have t : playZ (enum s x ∘ f) ∈ M :=
    m.trans _ (words_in s m k j) ((word_iff s).mpr ⟨_,c,rfl⟩)
  obtain ⟨u,l,r⟩ := run_exists m k (m.product k k) (send_internal m k j) i h t
  have p := projection s v e r
  have y := (full_record s v e c r).2.2
  have b := g u l
  rw [y] at b
  have z := w u l r.1
  cases i with
  | first =>
    have q := b.mp z
    rw [p.2.1,show track .second (left ∘ u) = _ from p.1] at q
    change _ ↔ _
    exact ⟨fun a d => q.mp d a,fun a => Classical.byContradiction fun d => a (q.mpr d)⟩
  | second =>
    have q := mt b.mpr z
    rw [p.2.1,show track .first (left ∘ u) = _ from p.1] at q
    change _ ↔ _
    tauto

theorem score_on_all_indices {B C : Z → Z}
    (m : ModelsZF M) (k : K ∈ M) (b : playZ z ∈ M) (g : Guard s M A B C)
    (w : Wins M Sq A i) :
    Primrec (reply i) ∧ ∃ x : Play (Letter K), playZ x ∈ M ∧ (∀ n, x (2*n) = z n) ∧
      Signed s x i (reply i) (B (words s x)) (C (words s x)) := by
  obtain ⟨σ,h,w⟩ := w
  obtain ⟨_,_,v,x,j,r,e,_⟩ := packed_evaluation s m k h b
  exact ⟨reply_prim _,x,j,r,tested s m k h j v e g w⟩

theorem selected_pair {z : Play (Letter κ.toZFSet)} {B C : Z → Z}
    (m : ModelsZF M) (k : κ.toZFSet ∈ M) (l : Ω₀ ≤ κ)
    (d : DeterminedOD M κ.toZFSet)
    (b : playZ z ∈ M) (a : IsPayoff M (prod κ.toZFSet κ.toZFSet) A) (o : OD M A)
    (g : Guard (Ordinal.toZFSet_subset_toZFSet_iff.mpr l) M A B C) :
    let s := Ordinal.toZFSet_subset_toZFSet_iff.mpr l
    ∃ i, Primrec (reply i) ∧ ∃ x : Play (Letter κ.toZFSet), playZ x ∈ M ∧
      (∀ n, x (2*n) = z n) ∧ Signed s x i (reply i) (B (words s x)) (C (words s x)) := by
  obtain ⟨i,w⟩ := wins_iff.mp (two_letters m k l d _ a (plain o))
  exact ⟨i,score_on_all_indices _ m k b g w⟩
end Direct

end
end V3Reflection
