import Continuum.LotteryLevel
namespace CanonicalContinuum.Parameters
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
open CanonicalContinuum.Validation
variable {u' t' P' R' L' : Z}
local notation "O₀" => lot L
local notation "R₁" => prior L
variable {d : Bool} {J₀ : Z} {v : Env (Fin n)}
local notation "F₁" => prod (insert s (∅ : Z)) G

def input (d : Bool) (i y : Z) := if d then pair i y else i

def term (d : Bool) (t y : Z) := if d then t else y

def atomForm : Form (Fin 2) := .mem 0 1

def Asked (N P R q u i y : Z) :=
  ∃ a ∈ N, Trace Collects N u i a ∧ forces N P R q atomForm ![a,y]

theorem asked_code (p r q u i y : ι) :
    Expressible (fun N v => Asked N (v p) (v r) (v q) (v u) (v i) (v y)) := by
  unfold Asked
  apply Expressible.bound
  apply Expressible.conj (trace_code collects_code _ _ _)
  have h := Forcing.forces_code atomForm (some p) (some r) (some q) ![none,some y]
  have eq (v : Env (Option ι)) : v ∘ ![none,some y] = ![v none,v (some y)] := by
    funext j; fin_cases j <;> rfl
  simp only [eq] at h
  exact h

theorem asked_mono (b : Base N P R) (h : relates R p q) (w : Asked N P R q u i y) :
    Asked N P R p u i y := by
  obtain ⟨_,k,l,a⟩ := w
  exact ⟨_,k,l,b.monotone h a⟩

theorem asked_truth (b : Base N P R) (g : Generic N P R G) (k : u ∈ G)
    (a : i ∈ N) (h : y ∈ N) : i ∈ val G y ↔ ∃ q ∈ G, Asked N P R q u i y := by
  have n := b.model
  have z₀ := b.point (g.cond _ k)
  have c := check_mem n z₀ a
  have f := b.truth g atomForm ![check u i,y] (by intro j; fin_cases j; exact c; exact h)
  change val G (check u i) ∈ val G y ↔ _ at f
  rw [val_check k] at f
  rw [f]
  apply exists_congr
  intro q
  apply and_congr_right
  intro _
  constructor
  · exact fun w => ⟨_,c,(check_iff n z₀ a c).mpr rfl,w⟩
  rintro ⟨_,r,s,v⟩
  rwa [← (check_iff n z₀ a r).mp s]

def Test (d : Bool) (N L x i y : Z) :=
  ∃ s ∈ L, ∃ q ∈ L, x = pair s q ∧ ∃ P ∈ L, ∃ R ∈ L, ∃ t ∈ L, ∃ u ∈ L,
    Site L s P R t u ∧ q ∈ P ∧ ∃ a ∈ N, a = input d i y ∧ Asked N P R q u a (term d t y)

theorem test_code (d : Bool) (l x i y : ι) :
    Expressible (fun N v => Test d N (v l) (v x) (v i) (v y)) := by
  unfold Test
  iterate 2 apply Expressible.bounded
  apply Expressible.conj
  · firstOrder
  iterate 4 apply Expressible.bounded
  apply Expressible.conj (site_code _ _ _ _ _ _)
  apply Expressible.conj
  · firstOrder
  apply Expressible.bound
  apply Expressible.conj
  · cases d <;> simp only [input, Bool.false_eq_true, ite_false, ite_true] <;> firstOrder
  cases d <;> exact asked_code _ _ _ _ _ _

end
end CanonicalContinuum.Parameters
