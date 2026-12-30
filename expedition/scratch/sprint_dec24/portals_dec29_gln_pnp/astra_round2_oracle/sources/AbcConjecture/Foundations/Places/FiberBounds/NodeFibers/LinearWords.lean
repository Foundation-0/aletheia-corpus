module

public import AbcConjecture.Foundations.Places.FiberBounds.SectionHeight.Graph
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthBasic
import AbcConjecture.Foundations.Preliminaries.ValuedLattices.Inequalities

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace NodeFibers
open Arith PP.Sub Matrix
variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

section Sums
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

theorem d1_copies (S T : M.Sub ι) :
    ValLat.d1 (PP.Sub.pi fun _ : J => S : M.Sub (ι × J)) (PP.Sub.pi fun _ : J => T) =
      Fintype.card J * ValLat.d1 S T := by
  simp only [ValLat.d1, FiniteLengthSystem.val_eq_length, ← pi_sup, ← pi_inf, FiniteLengthSystem.length_pi₂, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_sub]

theorem d1_top_oplus (S T : M.Sub κ) :
    ValLat.d1 ((⊤ : M.Sub ι).oplus S : M.Sub (ι ⊕ κ)) ((⊤ : M.Sub ι).oplus T) = ValLat.d1 S T := by
  simp only [ValLat.d1, FiniteLengthSystem.val_eq_length, ← oplus_sup, oplus_inf, FiniteLengthSystem.length_oplus, sup_idem, inf_idem,
    add_sub_add_left_eq_sub]
end Sums

def loss (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 2 * mg (m + n)

variable {A : Arith} (d : Degree A) {I : Nat.Primes → Type}

structure Track (S : A.M.Sub ι) (X : ∀ P, I P → (A.res P).M.Sub ι) (ε : Nat.Primes → ℝ) (β : ℝ) : Prop where
  word : A.Word S
  nonneg : ∀ P, 0 ≤ ε P
  sumLogSubDegLeBudget : ∀ s : Finset Nat.Primes, ∑ P ∈ s, ε P * Real.log P - d.deg S ≤ β
  near : ∀ P i, ValLat.d1 (A.red P S) (X P i) ≤ 2 * ε P

theorem deg_step {S : A.M.Sub ι} (hS : A.Word S) (t : Matrix κ ι ℤ) {N : ℝ} (hN : 1 ≤ N)
    (ht : NormLe (intCastMatrix₂ ℚ t) N) (s : Finset Nat.Primes) :
    d.deg S + ∑ P ∈ s, A.tauAt P t S * Real.log P - loss (Fintype.card ι) (Fintype.card κ) N ≤
      d.deg (img t S) + d.deg (ker t S) := by
  have vol := d.degTw_le_vol (Twist.triv A) t hS s (Finset.disjoint_empty_right _)
  have law := d.ratVolume_le hS (zero_lt_one.trans_le hN) ht
  have rank : FiniteLengthSystem.lg (img t S) ≤ Fintype.card κ :=
    (FiniteLengthSystem.length_mono₂ le_top).trans_eq (by rw [FiniteLengthSystem.length_top_eq, A.mass, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)
  simp only [d.degTw_triv, mul_comm (Real.log _) (A.tauAt _ _ _)] at vol
  rw [d.ratVolume_cast hS] at law
  rw [loss]
  linarith

namespace Track
variable {d} {S : A.M.Sub ι} {X : ∀ P, I P → (A.res P).M.Sub ι} {ε : Nat.Primes → ℝ} {β β' : ℝ}

theorem mono (h : Track d S X ε β) (le : β ≤ β') : Track d S X ε β' :=
  ⟨h.word, h.nonneg, fun s => (h.sumLogSubDegLeBudget s).trans le, h.near⟩

theorem congr {X' : ∀ P, I P → (A.res P).M.Sub ι} (h : Track d S X ε β) (eq : ∀ P i, X' P i = X P i) :
    Track d S X' ε β :=
  ⟨h.word, h.nonneg, h.sumLogSubDegLeBudget, fun P i => eq P i ▸ h.near P i⟩

theorem neg_deg_le (h : Track d S X ε β) : -d.deg S ≤ β := by simpa using h.sumLogSubDegLeBudget ∅

theorem sum_le (h : Track d S X ε β) (s : Finset Nat.Primes) : ∑ P ∈ s, ε P * Real.log P ≤ β := by
  linarith [h.sumLogSubDegLeBudget s, d.nonpos S h.word]

theorem copies (h : Track d S X ε β) (J : Type) [Fintype J] :
    Track d (PP.Sub.pi fun _ : J => S : A.M.Sub (ι × J)) (fun P i => PP.Sub.pi fun _ : J => X P i)
      (fun P => Fintype.card J * ε P) (Fintype.card J * β) where
  word := word_pi fun _ => h.word
  nonneg P := mul_nonneg (Nat.cast_nonneg _) (h.nonneg P)
  sumLogSubDegLeBudget s := by
    simp only [d.deg_pi fun _ : J => h.word, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc,
      ← Finset.mul_sum, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (h.sumLogSubDegLeBudget s) (Nat.cast_nonneg _)
  near P i := by
    rw [red_pi, d1_copies, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.near P i) (Nat.cast_nonneg _)

theorem track_top_directSum (h : Track d S X ε β) (κ : Type) [Fintype κ] :
    Track d (subDirectSum (⊤ : A.M.Sub κ) S) (fun P i => (⊤ : (A.res P).M.Sub κ).oplus (X P i)) ε β where
  word := word_osum_of_word word_top h.word
  nonneg := h.nonneg
  sumLogSubDegLeBudget s := by
    rw [d.oplus _ _ word_top h.word, d.deg_top, zero_add]
    exact h.sumLogSubDegLeBudget s
  near P i := by
    rw [subDirectSum, A.red_oplus, red_top, d1_top_oplus]
    exact h.near P i

variable (t : Matrix κ ι ℤ) {N : ℝ}

theorem img (h : Track d S X ε β) (hN : 1 ≤ N) (ht : NormLe (intCastMatrix₂ ℚ t) N) :
    Track d (img t S) (fun P i => (X P i).map (intCastMatrix₂ _ t)) (fun P => ε P + A.tauAt P t S)
      (β + loss (Fintype.card ι) (Fintype.card κ) N) where
  word := word_map _ h.word
  nonneg P := add_nonneg (h.nonneg P) ENNReal.toReal_nonneg
  sumLogSubDegLeBudget s := by
    simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.sumLogSubDegLeBudget s, deg_step d h.word t hN ht s, d.nonpos _ (word_ker t h.word)]
  near P i := by
    linarith [red_step P t S (X P i) (tauAtE_ne_top P (d.summable t S h.word)), h.near P i,
      ValLat.d1_nonneg (A.red P (ker t S)) (X P i ⊓ comap (intCastMatrix₂ _ t) ⊥)]

theorem ker (h : Track d S X ε β) (hN : 1 ≤ N) (ht : NormLe (intCastMatrix₂ ℚ t) N) :
    Track d (ker t S) (fun P i => X P i ⊓ comap (intCastMatrix₂ _ t) ⊥) (fun P => ε P + A.tauAt P t S)
      (β + loss (Fintype.card ι) (Fintype.card κ) N) where
  word := word_ker t h.word
  nonneg P := add_nonneg (h.nonneg P) ENNReal.toReal_nonneg
  sumLogSubDegLeBudget s := by
    simp only [add_mul, Finset.sum_add_distrib]
    linarith [h.sumLogSubDegLeBudget s, deg_step d h.word t hN ht s, d.nonpos _ (word_map (intCastMatrix₂ ℚ t) h.word)]
  near P i := by
    linarith [red_step P t S (X P i) (tauAtE_ne_top P (d.summable t S h.word)), h.near P i,
      ValLat.d1_nonneg (A.red P (Arith.img t S)) ((X P i).map (intCastMatrix₂ _ t) : (A.res P).M.Sub κ)]

theorem comap (t : Matrix ι κ ℤ) (h : Track d S X ε β) (hN : 1 ≤ N) (ht : NormLe (intCastMatrix₂ ℚ t) N) :
    ∃ ε', Track d (S.comap (intCastMatrix₂ ℚ t) : A.M.Sub κ) (fun P i => (X P i).comap (intCastMatrix₂ _ t)) ε'
      (β + loss (Fintype.card κ + Fintype.card ι) (Fintype.card ι) N +
        loss (Fintype.card κ + Fintype.card ι) (Fintype.card κ) 1) := by
  classical
  have gate : NormLe (intCastMatrix₂ ℚ (SectionHeight.gate t)) N := by
    rintro k (i | j)
    · simpa [SectionHeight.gate] using ht k i
    · by_cases h : k = j
      · simpa [SectionHeight.gate, h] using hN
      · simpa [SectionHeight.gate, h] using zero_le_one.trans hN
  have cast : ∀ (R : Type) [CommRing R],
      intCastMatrix₂ R (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ)) = fromCols 1 0 := fun R _ => by
    ext i (j | j) <;> simp [one_apply]
  have proj : NormLe (intCastMatrix₂ ℚ (fromCols (1 : Matrix κ κ ℤ) (0 : Matrix κ ι ℤ))) 1 := by
    rintro k (i | j)
    · by_cases h : k = i <;> simp [h]
    · simp
  have track := ((h.track_top_directSum κ).ker (SectionHeight.gate t) hN gate).img _ le_rfl proj
  simp only [Arith.img, SectionHeight.ker_gate_eq_graph, cast, SectionHeight.castM_gate_eq_gate_castM, SectionHeight.map_graph, Fintype.card_sum] at track
  exact ⟨_, track⟩

end Track
end NodeFibers
end AbcFoundations
