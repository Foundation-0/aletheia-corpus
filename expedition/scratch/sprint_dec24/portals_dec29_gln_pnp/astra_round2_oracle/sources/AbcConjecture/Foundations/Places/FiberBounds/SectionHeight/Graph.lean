module

public import AbcConjecture.Foundations.Places.FiltrationHeights
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Calculus
import AbcConjecture.Foundations.Places.VolumeMonotonicity
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthBasic

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace SectionHeight
open Arith PP.Sub Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def gate {R : Type} [CommRing R] (t : Matrix κ ι R) : Matrix κ (ι ⊕ κ) R := fromCols t (-1)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem castM_gate_eq_gate_castM (R : Type) [CommRing R] (t : Matrix κ ι ℤ) : intCastMatrix₂ R (gate t) = gate (intCastMatrix₂ R t) := by
  ext k (i | j) <;> simp [gate, one_apply]

section Graph
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (t : Matrix κ ι K) (Λ : M.Sub κ)

abbrev graph : M.Sub (ι ⊕ κ) := (⊤ : M.Sub ι).oplus Λ ⊓ comap (gate t) ⊥

omit [DecidableEq ι] in
theorem mem_graph {x : ι ⊕ κ → M.W} : x ∈ (graph t Λ).1 ↔
    (fun k => x (.inr k)) ∈ Λ.1 ∧ act M.W t (fun i => x (.inl i)) = fun k => x (.inr k) := by
  simp only [mem_inf, mem_oplus, mem_top, true_and, mem_comap, mem_bot, gate, act_fromCols, act_neg, act_one,
    add_neg_eq_zero]

theorem map_graph : (graph t Λ).map (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) = Λ.comap t := by
  refine ext_mem fun y => ?_
  simp only [mem_map, mem_graph, mem_comap, act_fromCols, act_one, act_zero, add_zero]
  constructor
  · rintro ⟨x, ⟨hx, e⟩, rfl⟩
    exact e ▸ hx
  · exact fun hy => ⟨Sum.elim y (act M.W t y), ⟨hy, rfl⟩, rfl⟩

theorem ker_graph : graph t Λ ⊓ comap (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) ⊥ = ⊥ := by
  refine le_bot_iff.1 fun x hx => mem_bot.2 ?_
  obtain ⟨hx, h₀⟩ := mem_inf.1 hx
  rw [mem_comap, mem_bot, act_fromCols, act_one, act_zero, add_zero] at h₀
  have h₁ := ((mem_graph t Λ).1 hx).2
  rw [h₀, map_zero] at h₁
  funext j
  cases j with
  | inl i => exact congrFun h₀ i
  | inr k => exact (congrFun h₁ k).symm

theorem length_graph : FiniteLengthSystem.lg (graph t Λ) = FiniteLengthSystem.lg (M := M) (Λ.comap t) := by
  rw [FiniteLengthSystem.length_eq_map_add_ker (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)), map_graph, ker_graph, FiniteLengthSystem.length_bot₂, add_zero]

omit [DecidableEq ι] in
theorem map_gate_top_oplus_eq_top (h : (⊤ : M.Sub ι).map t = ⊤) : ((⊤ : M.Sub ι).oplus Λ).map (gate t) = ⊤ := by
  rw [gate, map_fromCols, h, top_sup_eq]
end Graph

variable {A : Arith} (t : Matrix κ ι ℤ) {Λ : A.M.Sub κ}

omit [DecidableEq ι] in
theorem ker_gate_eq_graph (Λ : A.M.Sub κ) : ker (gate t) (subDirectSum ⊤ Λ) = graph (intCastMatrix₂ ℚ t) Λ := by
  rw [ker, castM_gate_eq_gate_castM]

theorem length_comap_reduction_le (d : Degree A) (hΛ : A.Word Λ) (P : Nat.Primes) :
    FiniteLengthSystem.lg (M := (A.res P).M) ((A.red P Λ).comap (intCastMatrix₂ _ t)) - FiniteLengthSystem.lg (M := A.M) (Λ.comap (intCastMatrix₂ ℚ t)) ≤
      A.tauAt P (gate t) (subDirectSum ⊤ Λ) := by
  obtain ⟨hle, hrel⟩ := A.red_map P (gate t) (subDirectSum ⊤ Λ)
  have image := ENNReal.toReal_mono (tauAtE_ne_top P (d.summable (gate t) _ (word_osum_of_word word_top hΛ))) hrel
  have below := FiniteLengthSystem.length_eq_map_add_ker (intCastMatrix₂ ℚ (gate t)) (subDirectSum (⊤ : A.M.Sub ι) Λ)
  have above := FiniteLengthSystem.length_eq_map_add_ker (intCastMatrix₂ (Kbar P) (gate t)) (A.red P (subDirectSum (⊤ : A.M.Sub ι) Λ))
  rw [FiniteLengthSystem.toReal_rel_of_le hle, A.reduction_length, ← tauAt_eq] at image
  rw [A.reduction_length] at above
  rw [← length_graph, ← length_graph, graph, graph, ← castM_gate_eq_gate_castM, ← castM_gate_eq_gate_castM, ← red_top P, ← A.red_oplus]
  linarith

variable (d : Degree A) (ν : Twist A)

theorem degTw_graph_le (hΛ : A.Word Λ) : d.degTw ν (ker (gate t) (subDirectSum ⊤ Λ)) ≤
    d.degTw ν (Λ.comap (intCastMatrix₂ ℚ t) : A.M.Sub ι) + mg (Fintype.card ι + Fintype.card κ) := by
  have hK := word_ker (gate t) (word_osum_of_word word_top hΛ)
  have cast : intCastMatrix₂ ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
    ext i (j | j) <;> simp [one_apply]
  have vol := d.degTw_le_vol ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅ (Finset.disjoint_empty_left _)
  have cut := d.ratVolume_fst_le hK
  rw [← cast, d.ratVolume_cast hK] at cut
  rw [ker_gate_eq_graph] at vol cut ⊢
  rw [ker, img, cast, ker_graph, map_graph, d.degTw_bot, Finset.sum_empty] at vol
  linarith

def margin (m n : ℕ) (N : ℝ) : ℝ := n * Real.log N + 3 * mg (m + 2 * n)

theorem le_degTw_comap (hΛ : A.Word Λ) {N : ℝ} (hN : 1 ≤ N) (ht : NormLe (intCastMatrix₂ ℚ t) N) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp) :
    d.degTw ν Λ - d.degTw ν (img (gate t) (subDirectSum ⊤ Λ)) + ∑ ℓ ∈ s, Real.log ℓ * A.tauAt ℓ (gate t) (subDirectSum ⊤ Λ) -
      margin (Fintype.card ι) (Fintype.card κ) N ≤ d.degTw ν (Λ.comap (intCastMatrix₂ ℚ t) : A.M.Sub ι) := by
  have hS : A.Word (subDirectSum (⊤ : A.M.Sub ι) Λ) := word_osum_of_word word_top hΛ
  have norm : NormLe (intCastMatrix₂ ℚ (gate t)) N := by
    rintro k (i | j)
    · simpa [gate] using ht k i
    · by_cases h : k = j
      · simpa [gate, h] using hN
      · simpa [gate, h] using zero_le_one.trans hN
  have vol := d.degTw_le_vol ν (gate t) hS s hs
  have law := d.ratVolume_le hS (zero_lt_one.trans_le hN) norm
  have cut := degTw_graph_le t d ν hΛ
  have rank : FiniteLengthSystem.lg (img (gate t) (subDirectSum ⊤ Λ)) ≤ Fintype.card κ :=
    (FiniteLengthSystem.length_mono₂ le_top).trans_eq (by rw [FiniteLengthSystem.length_top_eq, A.mass, mul_one])
  have scale := mul_le_mul_of_nonneg_right rank (Real.log_nonneg hN)
  have mono : mg (Fintype.card ι + Fintype.card κ) ≤ mg (Fintype.card ι + 2 * Fintype.card κ) := margin_mono₂ (by omega)
  rw [d.ratVolume_cast hS, Fintype.card_sum, add_assoc, ← two_mul] at law
  rw [d.degTw_directSum ν word_top hΛ, d.degTw_top, zero_add] at vol
  rw [margin]
  linarith

end SectionHeight
end AbcFoundations
