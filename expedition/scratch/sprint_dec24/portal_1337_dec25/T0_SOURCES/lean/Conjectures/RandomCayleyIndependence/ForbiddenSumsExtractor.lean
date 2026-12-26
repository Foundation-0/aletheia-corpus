import Conjectures.RandomCayleyIndependence.ForbiddenSumsReconstruct

/-!
# Forbidden sums: extractor

Extractor lemma: a family of at most `2^seedBits` linear maps that make two large sets both cover more than half of the image.
-/

open Finset

set_option linter.unusedSectionVars false

namespace RandomCayleyIndependence.ForbiddenSums

/-- Number of bits of a position of the code. -/
def ell (p d : ℕ) : ℕ := Nat.clog 2 (2 ^ 16 * (d + 1) ^ 5 * p ^ 4)

/-- Seed length bound of the extractor family. -/
def seedBits (p d : ℕ) : ℕ := 4 * (ell p d) ^ 2 * (Nat.log 2 d + 1)

variable {p : ℕ} [Fact p.Prime] {d r ℓ : ℕ} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]

/-- The seeded linear map as an additive homomorphism. -/
def outHom (a : (Fin ℓ → Bool) → (Fin d → ZMod p)) (e : Fin r → Fin ℓ → Idx) (y : Idx → Bool) :
    (Fin d → ZMod p) →+ (Fin r → ZMod p) where
  toFun := outMap a e y
  map_zero' := by funext i; simp [outMap]
  map_add' x x' := by funext i; simp [outMap, dotProduct_add]

lemma outHom_apply (a : (Fin ℓ → Bool) → (Fin d → ZMod p)) (e : Fin r → Fin ℓ → Idx)
    (y : Idx → Bool) (x : Fin d → ZMod p) : outHom a e y x = outMap a e y x := rfl

/-- Few seeds give a small image of a large set. -/
lemma few_bad (a : (Fin ℓ → Bool) → (Fin d → ZMod p)) (e : Fin r → Fin ℓ → Idx)
    (hr : 1 ≤ r) (hdes : IsDesign e)
    (hcode : ∀ m : Fin d → ZMod p, m ≠ 0 →
      ((univ.filter fun u => a u ⬝ᵥ m = 0).card : ℝ)
        ≤ (1 / p + (1 / (8 * r * p : ℝ)) ^ 2 / 2) * Fintype.card (Fin ℓ → Bool))
    (U : Finset (Fin d → ZMod p)) (hU : 1024 * r ^ 3 * p ^ (r + 2) < U.card) :
    2 * (univ.filter fun y : Idx → Bool => 2 * (U.image (outMap a e y)).card ≤ p ^ r).card
      < Fintype.card (Idx → Bool) := by
  classical
  by_contra hcon
  push Not at hcon
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨i, g, hg⟩ := hybrid (p := p) (r := r) U hr (fun y x => outMap a e y x) (by
    exact_mod_cast hcon)
  set h : ℝ := 1 / (8 * r * p) with hh
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 := by
    rw [hh, div_le_one (by positivity)]; nlinarith
  have key := reconstruct a e hdes (h ^ 2 / 2) h hh0 hh1 (by positivity) le_rfl hcode U i g (by
    have : (1 / (p : ℝ) + 2 * h) = 1 / p + 1 / (4 * r * p) := by
      rw [hh]; field_simp; ring
    rw [this]; exact hg)
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hU' : (1024 : ℝ) * (r' + 1 : ℕ) ^ 3 * (p : ℝ) ^ (r' + 1 + 2) < U.card := by exact_mod_cast hU
  simp only [Nat.add_sub_cancel] at key
  have hpow : (p : ℝ) ^ (r' + 1 + 2) = p ^ r' * p ^ 3 := by ring
  have h3 : h ^ 3 = 1 / (512 * ((r' + 1 : ℕ) : ℝ) ^ 3 * (p : ℝ) ^ 3) := by
    rw [hh]; push_cast; field_simp; ring
  have hpos : (0 : ℝ) < 512 * ((r' + 1 : ℕ) : ℝ) ^ 3 * (p : ℝ) ^ 3 := by positivity
  rw [h3] at key
  rw [hpow] at hU'
  have : (U.card : ℝ) * (1 / (512 * ((r' + 1 : ℕ) : ℝ) ^ 3 * (p : ℝ) ^ 3)) ≤ 2 * (p : ℝ) ^ r' := key
  rw [mul_one_div, div_le_iff₀ hpos] at this
  nlinarith

/-- **The extractor family**: for two large sets, some map of the family sends each onto more than
half the codomain. -/
theorem extractor (p : ℕ) [Fact p.Prime] (d r : ℕ) (hr : 1 ≤ r) (hrd : r ≤ d) :
    ∃ F : Finset ((Fin d → ZMod p) →+ (Fin r → ZMod p)),
      F.card ≤ 2 ^ seedBits p d ∧
      ∀ U V : Finset (Fin d → ZMod p), 1024 * r ^ 3 * p ^ (r + 2) < U.card →
        1024 * r ^ 3 * p ^ (r + 2) < V.card →
        ∃ P ∈ F, p ^ r < 2 * (U.image P).card ∧ p ^ r < 2 * (V.image P).card := by
  classical
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set ℓ := ell p d with hℓdef
  have hℓ2 : 2 ^ 16 * (d + 1) ^ 5 * p ^ 4 ≤ 2 ^ ℓ := Nat.le_pow_clog (by norm_num) _
  have hℓ1 : 1 ≤ ℓ := by
    by_contra h0
    have : ℓ = 0 := by omega
    rw [this] at hℓ2
    have : 1 ≤ (d + 1) ^ 5 * p ^ 4 := Nat.one_le_iff_ne_zero.2 (by positivity)
    nlinarith
  obtain ⟨e, hdes⟩ := exists_design r ℓ hℓ1
  set h : ℝ := 1 / (8 * r * p) with hh
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hh0 : 0 < h := by positivity
  obtain ⟨a, ha⟩ := exists_code p d (Fin ℓ → Bool) ((h) ^ 2 / 2) (by positivity) (by
    have : h ≤ 1 / 16 := by
      rw [hh, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hp8 : h * p ≤ 1 / 8 := by
      rw [hh, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ r - 1) (by linarith : (0:ℝ) ≤ p)]
    have : h ^ 2 / 2 * p = h * (h * p) / 2 := by ring
    rw [this]
    nlinarith) (by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hrd' : (r : ℝ) ≤ d := by exact_mod_cast hrd
    have hd1 : (1 : ℝ) ≤ d := by linarith
    have hlog : Real.log p < p := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < p by linarith)
      linarith
    have h2ℓ : (2 : ℝ) ^ 16 * ((d : ℝ) + 1) ^ 5 * (p : ℝ) ^ 4 ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast hℓ2
    have hη : h ^ 2 / 2 = 1 / (128 * (r : ℝ) ^ 2 * (p : ℝ) ^ 2) := by
      rw [hh]; field_simp; ring
    have hη2 : (h ^ 2 / 2) ^ 2 = 1 / (16384 * (r : ℝ) ^ 4 * (p : ℝ) ^ 4) := by
      rw [hη]; field_simp; ring
    rw [hη2]
    have hd0 : (0 : ℝ) ≤ d := by positivity
    have hpos : (0 : ℝ) < 16384 * (r : ℝ) ^ 4 * (p : ℝ) ^ 4 := by positivity
    have hd5 : (d : ℝ) * p * (16384 * (r : ℝ) ^ 4 * (p : ℝ) ^ 4) ≤ 2 ^ ℓ * p / 4 * 1 := by
      have h3 : (r : ℝ) ^ 4 ≤ ((d : ℝ) + 1) ^ 4 := by gcongr; linarith
      have h4 : (d : ℝ) * (r : ℝ) ^ 4 ≤ ((d : ℝ) + 1) ^ 5 := by
        calc (d : ℝ) * (r : ℝ) ^ 4 ≤ ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ 4 := by gcongr; linarith
          _ = _ := by ring
      have hp0 : (0 : ℝ) < p := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ 16384 * (p : ℝ) ^ 5 by positivity)]
    push_cast
    have hp0 : (0 : ℝ) < p := by linarith
    have e : (2 : ℝ) ^ ℓ * p * (1 / (16384 * (r : ℝ) ^ 4 * (p : ℝ) ^ 4)) / 4
        = ((2 : ℝ) ^ ℓ * p) / (4 * (16384 * (r : ℝ) ^ 4 * (p : ℝ) ^ 4)) := by
      field_simp
    rw [e, lt_div_iff₀ (by positivity)]
    have hd0' : (0 : ℝ) < (d : ℝ) * (4 * (16384 * (r : ℝ) ^ 4 * (p : ℝ) ^ 4)) := by positivity
    have : (d : ℝ) * Real.log p * (4 * (16384 * (r : ℝ) ^ 4 * (p : ℝ) ^ 4))
        < (d : ℝ) * p * (4 * (16384 * (r : ℝ) ^ 4 * (p : ℝ) ^ 4)) := by
      nlinarith
    nlinarith)
  refine ⟨(univ : Finset (Fin (Nat.log 2 r + 1) × Fin ℓ × Fin (4 * ℓ) → Bool)).image
    (outHom a e), ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
    refine Nat.pow_le_pow_right (by norm_num) ?_
    simp only [Fintype.card_prod, Fintype.card_fin, seedBits]
    have hlog : Nat.log 2 r ≤ Nat.log 2 d := Nat.log_mono_right hrd
    calc (Nat.log 2 r + 1) * (ℓ * (4 * ℓ)) ≤ (Nat.log 2 d + 1) * (ℓ * (4 * ℓ)) := by gcongr
      _ = 4 * (ell p d) ^ 2 * (Nat.log 2 d + 1) := by rw [hℓdef]; ring
  · intro U V hU hV
    have hcode := ha
    have bU := few_bad a e hr hdes ha U hU
    have bV := few_bad a e hr hdes ha V hV
    set Y := Fintype.card (Fin (Nat.log 2 r + 1) × Fin ℓ × Fin (4 * ℓ) → Bool) with hY
    have hsplit : ∀ W : Finset (Fin d → ZMod p),
        (univ.filter fun y : Fin (Nat.log 2 r + 1) × Fin ℓ × Fin (4 * ℓ) → Bool =>
          2 * (W.image (outMap a e y)).card ≤ p ^ r).card +
        (univ.filter fun y : Fin (Nat.log 2 r + 1) × Fin ℓ × Fin (4 * ℓ) → Bool =>
          ¬ 2 * (W.image (outMap a e y)).card ≤ p ^ r).card = Y := by
      intro W
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
    have hsU := hsplit U
    have hsV := hsplit V
    have hne : ((univ.filter fun y : Fin (Nat.log 2 r + 1) × Fin ℓ × Fin (4 * ℓ) → Bool =>
          ¬ 2 * (U.image (outMap a e y)).card ≤ p ^ r) ∩
        (univ.filter fun y : Fin (Nat.log 2 r + 1) × Fin ℓ × Fin (4 * ℓ) → Bool =>
          ¬ 2 * (V.image (outMap a e y)).card ≤ p ^ r)).Nonempty := by
      refine Finset.inter_nonempty_of_card_lt_card_add_card (s := univ)
        (Finset.filter_subset _ _) (Finset.filter_subset _ _) ?_
      rw [Finset.card_univ]
      omega
    obtain ⟨y, hy⟩ := hne
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hy
    refine ⟨outHom a e y, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_, ?_⟩
    · have := hy.1.2
      push Not at this
      exact this
    · have := hy.2.2
      push Not at this
      exact this

end RandomCayleyIndependence.ForbiddenSums
