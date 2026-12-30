import AbcConjecture.NumberFields.AllDegrees.SingleScale.Implications
import AbcConjecture.NumberFields.AllDegrees.SingleScale.UnitArithmetic
import AbcConjecture.NumberFields.Effective.IntegerVariables.Main

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt Res ConfigurationResidues ExistsHat ConfigurationAdd ConfigurationExistsRenaming)
open AbcNumberFields.E.Scale (app)

namespace BoxFacts

variable {𝒜 : Type}

def addOn [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → IVar) (t : Finset 𝒜) : 𝒜 → IVar :=
  fun α ω => Z α ω + if α ∈ t then f (fun β => Z β ω) α else 0

theorem addOn_empty [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → IVar) : addOn f Z ∅ = Z := by
  funext α ω
  simp [addOn]

theorem addOn_univ [Fintype 𝒜] [DecidableEq 𝒜] (f : (𝒜 → ℤ) → 𝒜 → ℤ) (Z : 𝒜 → IVar) :
    addOn f Z Finset.univ = app (fun v => v + f v) Z := by
  funext α ω
  simp [addOn, app]

theorem addOn_of_notMem [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hf0 : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → IVar) (t : Finset 𝒜) (ω : NameSampleSpace) {β : 𝒜} (hβ : β ∉ s) : addOn f Z t β ω = Z β ω := by
  simp [addOn, hf0 _ β hβ]

theorem addOn_insert [DecidableEq 𝒜] {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hfs : ∀ α, DependsOn (fun v => f v α) sᶜ) (hf0 : ∀ v, ∀ α ∉ s, f v α = 0)
    (Z : 𝒜 → IVar) {a : 𝒜} {t : Finset 𝒜} (ha : a ∉ t) :
    addOn f Z (insert a t) = Function.update (addOn f Z t) a
      (fun ω => addOn f Z t a ω + f (fun β => addOn f Z t β ω) a) := by
  funext α ω
  have key : f (fun β => addOn f Z t β ω) a = f (fun β => Z β ω) a :=
    hfs a fun β hβ => addOn_of_notMem hf0 Z t ω hβ
  by_cases h : α = a
  · subst h
    simp only [Function.update_self]
    rw [key]
    simp [addOn, ha]
  · simp [addOn, h]

theorem dependsOn_compl_singleton {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hfs : ∀ α, DependsOn (fun v => f v α) sᶜ) (hf0 : ∀ v, ∀ α ∉ s, f v α = 0) (a : 𝒜) :
    DependsOn (fun v => f v a) ({a}ᶜ : Set 𝒜) := by
  by_cases ha : a ∈ s
  · refine (hfs a).mono fun β hβ => ?_
    rintro rfl
    exact hβ ha
  · intro v w _
    simp only [hf0 v a ha, hf0 w a ha]

theorem configuration_addOn [Fintype 𝒜] [DecidableEq 𝒜] (hAdd : ConfigurationAdd) {Z : 𝒜 → IVar} {z : 𝒜 → ℝ} {x : ℝ}
    (hZ : IsConfiguration₂ Z z 0)
    {s : Set 𝒜} {f : (𝒜 → ℤ) → 𝒜 → ℤ}
    (hfs : ∀ α, DependsOn (fun v => f v α) sᶜ) (hf0 : ∀ v, ∀ α ∉ s, f v α = 0)
    (hbox : ∀ v : 𝒜 → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) →
      ∀ α, |(f v α : ℝ)| ≤ Real.exp (z α - x))
    (t : Finset 𝒜) : IsConfiguration₂ (addOn f Z t) z (t.card * (2 * Real.exp (-x))) := by
  induction t using Finset.induction_on with
  | empty => simpa [addOn_empty] using hZ
  | insert a t ha ih =>
    have h := hAdd (addOn f Z t) z _ ih a (fun v => f v a)
      (dependsOn_compl_singleton hfs hf0 a) (Real.exp (z a - x)) fun v hv => hbox v hv a
    rw [← addOn_insert hfs hf0 Z ha] at h
    have e : 2 * Real.exp (z a - x) / Real.exp (z a) = 2 * Real.exp (-x) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
    refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
    rw [e, Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem pow_le_exp {p : ℕ} (hp : 0 < p) {lP : ℝ} (h : Real.log p ≤ lP) (n : ℕ) :
    ((p ^ n : ℕ) : ℝ) ≤ Real.exp (n * lP) := by
  have h1 : (p : ℝ) ≤ Real.exp lP := (Real.log_le_iff_le_exp (by exact_mod_cast hp)).1 h
  rw [Real.exp_nat_mul]
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h1 n

theorem sum_res_le [Fintype 𝒜] {z : 𝒜 → ℝ} {x L : ℝ} (hx : ∀ α, x ≤ z α) {q : ℕ}
    (hq : (q : ℝ) ≤ Real.exp L) :
    ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Fintype.card 𝒜 * Real.exp (L - x) := by
  have term : ∀ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α)) ≤
      2 * Real.exp (L - x) := by
    intro α
    split_ifs
    · positivity
    · calc 2 * (q : ℝ) / Real.exp (z α) ≤ 2 * (q : ℝ) / Real.exp x :=
            div_le_div_of_nonneg_left (by positivity) (Real.exp_pos x)
              (Real.exp_le_exp.2 (hx α))
        _ ≤ 2 * Real.exp L / Real.exp x := by gcongr
        _ = 2 * Real.exp (L - x) := by rw [Real.exp_sub]; ring
  calc ∑ α : 𝒜, (if q = 1 then 0 else 2 * (q : ℝ) / Real.exp (z α))
      ≤ ∑ _α : 𝒜, 2 * Real.exp (L - x) := Finset.sum_le_sum fun α _ => term α
    _ = 2 * Fintype.card 𝒜 * Real.exp (L - x) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

end BoxFacts

open BoxFacts in
theorem boxFactsOf : BoxFactsOf := by
  obtain ⟨-, -, -, -, -, -, hAdd, -, -, -, -, -, -, -, hRes, hHat, -, -, -, -, -, -, -, -, -, -, -,
    -, -, hExMv⟩ := AbcNumberFields.E.varTop
  intro 𝒜 _ _ Z z x hZ
  refine ⟨fun {A} {n} S hx => ?_, fun s f hfs hf0 hbox => ?_⟩
  · intro P hP
    have hp : 0 < (P.1 : ℕ) := P.1.2.pos
    have hR := hRes Z z 0 hZ (fun _ => (P.1 : ℕ) ^ n) fun _ => Nat.one_le_pow _ _ hp
    have hR' : Res Z (fun _ => (P.1 : ℕ) ^ n) (2 * Fintype.card 𝒜 * Real.exp (n * S.lP - x)) := by
      unfold Res at hR ⊢
      refine hR.trans ?_
      rw [zero_add]
      exact sum_res_le hx (pow_le_exp hp (S.hP P hP).2 n)
    exact hHat _ Z _ hZ.1 hR'
  · obtain ⟨g, hg⟩ := hExMv Z _ z 0 _ hZ (configuration_addOn hAdd hZ hfs hf0 hbox Finset.univ)
    refine ⟨g, ?_⟩
    rw [addOn_univ] at hg
    unfold Off at hg ⊢
    refine hg.trans (le_of_eq ?_)
    rw [Finset.card_univ]
    ring

end AbcNumberFields.DegreeFree.Layer
