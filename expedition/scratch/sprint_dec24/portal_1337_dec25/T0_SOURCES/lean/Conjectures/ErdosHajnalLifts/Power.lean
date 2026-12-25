import Conjectures.ErdosHajnalLifts.Dens
import Conjectures.ErdosHajnalLifts.Count
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The starting graph: lexicographic powers force a stable copy or a clique
-/

namespace EHLifts

open Finset

theorem Bnd_le (f : ℕ) (hf : 2 ≤ f) :
    ∀ m s : ℕ, Bnd f m s ≤ (m + 1) ^ s * (f - 1) ^ m := by
  intro m
  induction m with
  | zero =>
    intro s
    cases s <;> simp [Bnd]
  | succ m ih =>
    intro s
    cases s with
    | zero => simp [Bnd]
    | succ s =>
      have h1 := ih (s + 1)
      have h2 := ih s
      show (f - 1) * Bnd f m (s + 1) + Bnd f m s ≤ _
      calc (f - 1) * Bnd f m (s + 1) + Bnd f m s
          ≤ (f - 1) * ((m + 1) ^ (s + 1) * (f - 1) ^ m) + (m + 1) ^ s * (f - 1) ^ m :=
            Nat.add_le_add (Nat.mul_le_mul_left _ h1) h2
        _ = (f - 1) ^ m * (m + 1) ^ s * ((f - 1) * (m + 1) + 1) := by ring
        _ ≤ (f - 1) ^ m * (m + 1) ^ s * ((f - 1) * (m + 2)) := by
            refine Nat.mul_le_mul_left _ ?_
            have : 1 ≤ f - 1 := by omega
            nlinarith
        _ ≤ (m + 1 + 1) ^ (s + 1) * (f - 1) ^ (m + 1) := by
            have : (m + 1) ^ s ≤ (m + 1 + 1) ^ s :=
              Nat.pow_le_pow_left (by omega) _
            calc (f - 1) ^ m * (m + 1) ^ s * ((f - 1) * (m + 2))
                = ((m + 1) ^ s * (m + 2)) * (f - 1) ^ (m + 1) := by ring
              _ ≤ ((m + 1 + 1) ^ s * (m + 1 + 1)) * (f - 1) ^ (m + 1) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
              _ = _ := by ring

theorem exists_m (f s : ℕ) (hf : 2 ≤ f) :
    ∃ m : ℕ, f * (f - 1) * Bnd f m s < f ^ m := by
  have hf1 : (1 : ℝ) < (f : ℝ) / ((f - 1 : ℕ) : ℝ) := by
    have h1 : (0 : ℝ) < ((f - 1 : ℕ) : ℝ) := by
      have : 0 < f - 1 := by omega
      exact_mod_cast this
    rw [lt_div_iff₀ h1]
    have : (f - 1 : ℕ) < f := by omega
    simpa using (by exact_mod_cast this : ((f - 1 : ℕ) : ℝ) < (f : ℝ))
  have ht := tendsto_pow_const_div_const_pow_of_one_lt s hf1
  have ht2 := (Filter.tendsto_add_atTop_iff_nat 1).mpr ht
  set r : ℝ := (f : ℝ) / ((f - 1 : ℕ) : ℝ) with hr
  have hc : (0 : ℝ) < (f : ℝ) * ((f - 1 : ℕ) : ℝ) * r := by
    have h1 : (0 : ℝ) < ((f - 1 : ℕ) : ℝ) := by
      have : 0 < f - 1 := by omega
      exact_mod_cast this
    have h2 : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
    positivity
  have hev := ht2.eventually (gt_mem_nhds (inv_pos.mpr hc))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  refine ⟨M, ?_⟩
  have h := hM M le_rfl
  have hq : (0 : ℝ) < ((f - 1 : ℕ) : ℝ) := by
    have : 0 < f - 1 := by omega
    exact_mod_cast this
  have hrpos : 0 < r := by rw [hr]; positivity
  have hrp : 0 < r ^ (M + 1) := pow_pos hrpos _
  -- (M+1)^s / r^(M+1) < 1/(f (f-1) r)
  rw [div_lt_iff₀ hrp] at h
  have key : (f : ℝ) * ((f - 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) ^ s < r ^ M := by
    have h' : ((M + 1 : ℕ) : ℝ) ^ s * ((f : ℝ) * ((f - 1 : ℕ) : ℝ) * r) < r ^ (M + 1) := by
      have := h
      rw [inv_mul_eq_div, lt_div_iff₀ hc] at this
      linarith
    rw [pow_succ] at h'
    have : (f : ℝ) * ((f - 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) ^ s * r < r ^ M * r := by nlinarith
    exact lt_of_mul_lt_mul_right this hrpos.le
  have hb := Bnd_le f hf M s
  have hbR : ((Bnd f M s : ℕ) : ℝ) ≤ ((M : ℝ) + 1) ^ s * ((f - 1 : ℕ) : ℝ) ^ M := by
    exact_mod_cast hb
  have hrM : r ^ M * ((f - 1 : ℕ) : ℝ) ^ M = (f : ℝ) ^ M := by
    rw [hr, div_pow, div_mul_cancel₀]
    exact pow_ne_zero _ hq.ne'
  have hfin : (f : ℝ) * ((f - 1 : ℕ) : ℝ) * (Bnd f M s : ℝ) < (f : ℝ) ^ M := by
    calc (f : ℝ) * ((f - 1 : ℕ) : ℝ) * (Bnd f M s : ℝ)
        ≤ (f : ℝ) * ((f - 1 : ℕ) : ℝ) * (((M : ℝ) + 1) ^ s * ((f - 1 : ℕ) : ℝ) ^ M) := by
          gcongr
      _ = ((f : ℝ) * ((f - 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) ^ s) * ((f - 1 : ℕ) : ℝ) ^ M := by
          push_cast; ring
      _ < r ^ M * ((f - 1 : ℕ) : ℝ) ^ M := by
          exact mul_lt_mul_of_pos_right key (pow_pos hq _)
      _ = (f : ℝ) ^ M := hrM
  exact_mod_cast hfin


variable {α : Type} [Fintype α] [DecidableEq α]

/-- Transversal embedding of `F` into the top fibers of the next power. -/
def transvEmb (F : SimpleGraph α) {m : ℕ} (τ : α → PwV α m) : F ↪g lexPow F (m + 1) where
  toFun a := (a, τ a)
  inj' := fun a b h => (Prod.ext_iff.mp h).1
  map_rel_iff' := by
    intro a b
    show F.Adj a b ∨ (a = b ∧ (lexPow F m).Adj (τ a) (τ b)) ↔ F.Adj a b
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact h
      · subst h1; exact absurd h2 ((lexPow F m).loopless.irrefl _)
    · exact Or.inl

/-- **Starting graph claim.** For every `k` there is a lexicographic power `F^[m]` such that
every auxiliary graph `R` on its vertices has a `k`-clique or an `R`-stable induced copy of `F`. -/
theorem power_claim (F : SimpleGraph α) (hf : 2 ≤ Fintype.card α) :
    ∀ k : ℕ, ∃ m : ℕ, ∀ R : SimpleGraph (PwV α m),
      (∃ s : Finset (PwV α m), R.IsNClique k s) ∨
      ∃ e : F ↪g lexPow F m, ∀ a b, a ≠ b → ¬ R.Adj (e a) (e b) := by
  intro k
  induction k with
  | zero =>
    exact ⟨0, fun R => Or.inl ⟨∅, by simp⟩⟩
  | succ k ih =>
    obtain ⟨m0, hm0⟩ := ih
    obtain ⟨m, hm⟩ := exists_m (Fintype.card α) m0 hf
    refine ⟨m + 1, fun R => ?_⟩
    by_cases hst : ∃ τ : α → PwV α m, ∀ a b, a ≠ b → ¬ R.Adj (a, τ a) (b, τ b)
    · obtain ⟨τ, hτ⟩ := hst
      exact Or.inr ⟨transvEmb F τ, hτ⟩
    · have hbad : ∀ τ : α → PwV α m, ∃ a b, a ≠ b ∧ R.Adj (a, τ a) (b, τ b) := by
        intro τ
        by_contra h
        apply hst
        refine ⟨τ, fun a b hab hR => h ⟨a, b, hab, hR⟩⟩
      have hB : Fintype.card α * (Fintype.card α - 1) * Bnd (Fintype.card α) m m0 <
          Fintype.card (PwV α m) := by
        rw [card_pw]; exact hm
      obtain ⟨a, b, y0, hab, hdeg⟩ := exists_dense_pair
        (fun a b (x y : PwV α m) => R.Adj (a, x) (b, y)) _ hB hbad
      classical
      obtain ⟨e, he⟩ := dens F m m0
        (Finset.univ.filter (fun y => R.Adj (a, y0) (b, y))) hdeg
      let e' := fiberEmb F b e
      have hadj : ∀ x, R.Adj (a, y0) (e' x) := by
        intro x
        have := he x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this
      rcases hm0 (R.comap e') with ⟨s0, hs0⟩ | ⟨e'', he''⟩
      · left
        refine ⟨insert (a, y0) (s0.map e'.toEmbedding), ?_⟩
        have hnot : (a, y0) ∉ s0.map e'.toEmbedding := by
          intro h
          rw [Finset.mem_map] at h
          obtain ⟨x, _, hx⟩ := h
          have : a = b := (Prod.ext_iff.mp hx).1.symm
          exact hab this
        have hcl : R.IsNClique k (s0.map e'.toEmbedding) := by
          refine ⟨?_, by simpa using hs0.card_eq⟩
          intro u hu v hv huv
          rw [Finset.mem_coe, Finset.mem_map] at hu hv
          obtain ⟨x, hx, rfl⟩ := hu
          obtain ⟨y, hy, rfl⟩ := hv
          have hxy : x ≠ y := fun h => huv (by rw [h])
          exact hs0.isClique hx hy hxy
        exact hcl.insert (fun v hv => by
          rw [Finset.mem_map] at hv
          obtain ⟨x, _, rfl⟩ := hv
          exact hadj x)
      · exact Or.inr ⟨e''.trans e', fun a b hab h => he'' a b hab h⟩

end EHLifts
