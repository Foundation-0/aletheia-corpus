import GaussianModel.Foundations.Theta.Defs

noncomputable section

namespace PCurvatureTheory.Hull.Thin
open GaussianFoundations Lin.Sub Finset
open Ideles (Place pnorm IsRadius)
open scoped Classical BigOperators

structure Responses (K : Type) [Field K] [NumberField K] (L : Lin) [World L] extends PrimeDivisors L (Spot K) where
  site : Site
  sections (pts : Finset K) (mark : K → L.Sub Unit) (m D : ℕ) : L.Sub (Fin D)
  step (pts : Finset K) (mark : K → L.Sub Unit) (m : ℕ) (a : K) (D : ℕ) : L.Sub Unit

variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] (𝓜 : Responses K L)

@[ext] structure Line where
  pts : Finset K
  mark : K → L.Sub Unit
  off (b) : On {𝓜.site}ᶜ (mark b)
  neutral (b) : Neutral (mark b)
  mark_eq_top {b} : b ∉ pts → mark b = ⊤

namespace Line
variable {𝓜} (X : Line 𝓜)

def readers : Finset K := {a ∈ X.pts | X.mark a = ⊤}

@[simp] theorem mem_readers {a} : a ∈ X.readers ↔ a ∈ X.pts ∧ X.mark a = ⊤ := mem_filter

theorem readers_subset : X.readers ⊆ X.pts := filter_subset ..

def sections (m D : ℕ) : L.Sub (Fin D) := 𝓜.sections X.pts X.mark m D

def step (m : ℕ) (a : K) (D : ℕ) : L.Sub Unit := 𝓜.step X.pts X.mark m a D

def value (m : ℕ) (a : K) (i : ℕ) : L.Sub Unit := X.step m a (i * #X.pts)

def count (g k : ℕ) : ℝ :=
  𝔼 α ∈ range (g * k), 𝔼 l ∈ range (g + 1), rk (X.sections (g * k) (α * #X.pts - l * k * #X.readers)) / (g * k * #X.pts)

def share : ℝ := #X.readers / #X.pts

@[simps] def restrict (P : K → Prop) : Line 𝓜 where
  pts := X.pts.filter P
  mark b := if P b then X.mark b else ⊤
  off b := by split; exacts [X.off b, Class.top _]
  neutral b := by split; exacts [X.neutral b, Class.top _]
  mark_eq_top {b} h := ite_eq_right_iff.2 fun p => X.mark_eq_top fun m => h (mem_filter.2 ⟨m, p⟩)

def bubble (p : Place K) (θ : ℤ) (a : K) : Line 𝓜 := X.restrict fun b => p.valuation K (b - a) ≤ .exp θ

structure Bubbling (ρ : Kˣ) (p : Place K) (θ : ℤ) (m : ℕ) (s h : ℝ) : Prop where
  s_pos : 0 < s
  h_pos : 0 < h
  one_le : 1 ≤ h * m * s
  valuation_le : p.valuation K ρ ≤ .exp θ
  le_card : ∀ a ∈ X.pts, s ≤ #(X.bubble p θ a).pts
  radius : ∀ a ∈ X.pts, ∃ ρ' : Kˣ, p.valuation K ρ' = p.valuation K ρ ∧
    IsRadius (X.bubble p θ a).pts ρ' (h ^ 2 * s * Real.log (pnorm p))

def drop (g k : ℕ) (p : Place K) (θ : ℤ) : ℝ := 𝔼 a ∈ X.pts, (X.bubble p θ a).count g k - X.count g k

end Line

class Lines : Prop where
  step_mono (X : Line 𝓜) (m a) : Monotone (X.step m a)
  step_le_mark (X : Line 𝓜) {m D} (a b) : D < m → X.step m a D ≤ X.mark b
  step_eq_top (X : Line 𝓜) {m a D} : X.mark a = ⊤ → m * (#X.pts - #X.readers) ≤ D → X.step m a D = ⊤
  rk_sections (X : Line 𝓜) {m D} : m * (#X.pts - #X.readers) ≤ D → rk (X.sections m D) = D - m * ∑ b ∈ X.pts, (1 - rk (X.mark b))
  sum_rk_step (X : Line 𝓜) {a} (m D) : X.mark a = ⊤ → ∑ j ∈ range D, rk (X.step m a j) = rk (X.sections m D)
  sum_dist_step (X X' : Line 𝓜) {a} (m D) : X.mark a = ⊤ → X'.mark a = ⊤ →
    ∑ j ∈ range D, dist (X.step m a j) (X'.step m a j) ≤ m * ∑ b ∈ X.pts ∪ X'.pts, dist (X.mark b) (X'.mark b)
  sum_exc_step (X : Line 𝓜) {a} {Z : L.Sub Unit} (m D) : X.mark a = ⊤ → On {𝓜.site}ᶜ Z →
    ∑ j ∈ range D, exc Z (X.step m a j) ≤ m * ∑ b ∈ X.pts, exc Z (X.mark b)
  step_translate (X X' : Line 𝓜) {a} (m) : (∀ b, X'.mark b = X.mark (a + b)) → X'.step m 0 = X.step m a
  step_dilate (X X' : Line 𝓜) {c} (m D) : c ≠ 0 → (∀ b, X'.mark b = X.mark (c * b)) → 0 ∈ X.readers →
    X'.step m 0 D ≤ X.step m 0 (D + #X.pts)
  rk_sections_affine (X X' : Line 𝓜) {a c} (m D) : c ≠ 0 → (∀ b, X'.mark b = X.mark (a + c * b)) →
    rk (X'.sections m D) = rk (X.sections m D)

structure Bubbles (C : ℝ) : Prop where
  one_le : 1 ≤ C
  exists_low (X : Line 𝓜) {ρ r} (m : ℕ) : IsRadius X.pts ρ r → 0 ≤ r → ∃ B : K → ℕ → L.Sub Unit, (∀ a i, Bdl (B a i)) ∧
    (∀ a ∈ X.readers, ∑ i ∈ range m, dist (B a i) (X.value m a i) ≤ C) ∧
    ∑ a ∈ X.readers, ∑ i ∈ range m, ht (B a i) ≤ C * r * #X.pts
  rk_le (X : Line 𝓜) {ρ r p θ s h m α} : IsRadius X.pts ρ r → X.Bubbling ρ p θ m s h → α ≤ m → rk (X.sections m (α * #X.pts)) ≤
    ∑ a ∈ X.pts, (rk ((X.bubble p θ a).sections m (α * #(X.bubble p θ a).pts)) / #(X.bubble p θ a).pts + C * h * m)
  drop_nonneg (X : Line 𝓜) {ρ r p θ s h} (g k) : IsRadius X.pts ρ r → X.Bubbling ρ p θ (g * k) s h → 0 ≤ X.drop g k p θ + C * h
  sum_drop (X : Line 𝓜) {ρ r h} {θ : Place K → ℤ} {s : Place K → ℝ} (g k) (S : Finset _) : IsRadius X.pts ρ r → 0 ≤ r →
    (∀ p ∈ S, X.Bubbling ρ p (θ p) (g * k) (s p) h) → ∑ p ∈ S, h * s p * Real.log (pnorm p) * (X.drop g k p (θ p) - C * h) ≤ C * r
  congruent (X : Line 𝓜) {ρ r p θ s h h'} {g k : ℕ} : IsRadius X.pts ρ r → X.Bubbling ρ p θ (g * k) s h → h ≤ h' →
    (∀ a ∈ X.pts, |(X.bubble p θ a).share - X.share| ≤ (g : ℝ)⁻¹) →
    ∑ a ∈ X.readers, 𝔼 i ∈ range (g * k), distAt ((h' / (g * k) * s * Real.log (pnorm p)) • 𝓜.div (some p))
      (X.value (g * k) a i) ((X.bubble p θ a).value (g * k) a i) ≤ C * #X.pts * ((g : ℝ)⁻¹ + h' + g * (X.drop g k p θ + C * h))

end PCurvatureTheory.Hull.Thin
