module

public import AbcConjecture.Foundations.Tiling.GeneralizedTiles.EvenCover
public import AbcConjecture.Foundations.Tiling.Plane

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.TileContexts
open Flat (V1)
variable {E : Finset ℝ}

structure Levels (E : Finset ℝ) (n : ℕ) (e : Fin (n + 1) → ℝ) : Prop where
  mono : StrictMono e
  zero : e 0 = 0
  image : (univ.image fun α : Fin n => e α.succ) = E

theorem exists_levels (hE : ∀ a ∈ E, 0 < a) : ∃ n e, Levels E n e := by
  refine ⟨#E, Fin.cons 0 (E.orderEmbOfFin rfl), Fin.strictMono_cons.2 ⟨fun _ => hE _ (by simp), ?_⟩, rfl, ?_⟩
  · exact (E.orderEmbOfFin rfl).strictMono
  · simp

namespace Levels
variable {n : ℕ} {e : Fin (n + 1) → ℝ} (h : Levels E n e)
include h

theorem exists_eq {a : ℝ} (ha : a ∈ E) : ∃ α : Fin n, e α.succ = a := by simpa [← h.image] using ha

theorem nonneg (k : Fin (n + 1)) : 0 ≤ e k := h.zero ▸ h.mono.monotone (Fin.zero_le k)

theorem pos (a : ℝ) (ha : a ∈ E) : 0 < a := by
  obtain ⟨α, rfl⟩ := h.exists_eq ha
  exact h.zero ▸ h.mono (Fin.succ_pos α)

theorem le_last (a : ℝ) (ha : a ∈ E) : a ≤ e (Fin.last n) := by
  obtain ⟨α, rfl⟩ := h.exists_eq ha
  exact h.mono.monotone (Fin.le_last _)

theorem zero_or_mem (k : Fin (n + 1)) : e k = 0 ∨ e k ∈ E := by
  cases k using Fin.cases with
  | zero => exact .inl h.zero
  | succ α => exact .inr (h.image ▸ mem_image_of_mem _ (mem_univ α))

theorem sum_steps : ∑ α : Fin n, (e α.succ - e α.castSucc) = e (Fin.last n) := by
  have h1 := Fin.sum_univ_succ e
  have h2 := Fin.sum_univ_castSucc e
  rw [sum_sub_distrib]
  linarith [h.zero]

theorem abel (l : Fin (n + 2) → ℝ) (hl : l (Fin.last _) = 0) :
    ∑ k : Fin (n + 1), e k * (l k.castSucc - l k.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * l α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc fun k => e k * l k.succ, h.zero, Fin.succ_last, hl]
  simp only [zero_mul, mul_zero, zero_add, add_zero, Fin.succ_castSucc]

end Levels

open Classical in
def upTo (E : Finset ℝ) (y : ℝ) : Finset (TileParty E) := {p | ∀ a, p = .inr a → (a : ℝ) ≤ y}

theorem inl_mem_upTo {y : ℝ} (b : Bool) : .inl b ∈ upTo E y := by simp [upTo]

theorem inr_mem_upTo {y : ℝ} {a : E} : .inr a ∈ upTo E y ↔ (a : ℝ) ≤ y := by
  simp only [upTo, mem_filter, mem_univ, true_and, Sum.inr.injEq, forall_eq']

theorem ends_eq (hE : ∀ a ∈ E, 0 < a) : ends E = upTo E 0 := by
  ext (b | a)
  · cases b <;> simp [ends, inl_mem_upTo]
  · simp [ends, inr_mem_upTo, hE a a.2]

theorem univ_eq {y : ℝ} (hy : ∀ a ∈ E, a ≤ y) : univ = upTo E y := by
  ext (b | a)
  · simp [inl_mem_upTo]
  · simp [inr_mem_upTo, hy a a.2]

theorem wd_nonneg (j : ℕ) : 0 ≤ wd j := Real.sqrt_nonneg _

private theorem mem_segment {a y : ℝ} (ha : 0 < a) (hy : a ≤ y) (w : ℝ) :
    (!₂[a * w, 0] : E2) ∈ segment ℝ 0 !₂[y * w, 0] := by
  have h0 : 0 < y := ha.trans_le hy
  refine ⟨1 - a / y, a / y, sub_nonneg.2 ((div_le_one h0).2 hy), by positivity, by ring, ?_⟩
  ext i
  fin_cases i
  · simp
    field_simp
  · simp

private theorem dist_mk (a b c d : ℝ) : dist (!₂[a, b] : E2) !₂[c, d] = √((a - c) ^ 2 + (b - d) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Real.dist_eq]

private theorem zero_mk : (0 : E2) = !₂[0, 0] := by
  ext i
  fin_cases i <;> rfl

variable (hE : ∀ a ∈ E, 0 < a) (j : ℕ) {L y : ℝ}
include hE

theorem V1_upTo (hL : 0 ≤ L) (hy : y = 0 ∨ y ∈ E) :
    V1 (fun v : upTo E y => tilePlace E j L v) = (L + y * wd j + √(L ^ 2 + (y * wd j) ^ 2)) / 2 := by
  have hy0 : 0 ≤ y * wd j := mul_nonneg (hy.elim ge_of_eq fun h => (hE y h).le) (wd_nonneg j)
  have h1 : V1 (fun v : upTo E y => tilePlace E j L v) = V1 ![0, !₂[0, L], !₂[y * wd j, 0]] := by
    refine le_antisymm (V1_le_of_mem_hull _ _ ?_) (V1_le_of_mem_hull _ _ fun v => subset_convexHull _ _ ?_)
    · rintro ⟨(_ | _) | a, hv⟩
      · exact subset_convexHull _ _ ⟨0, rfl⟩
      · exact subset_convexHull _ _ ⟨1, rfl⟩
      · exact segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 2)
          (mem_segment (hE a a.2) (inr_mem_upTo.1 hv) _)
    · fin_cases v
      · exact ⟨⟨_, inl_mem_upTo false⟩, rfl⟩
      · exact ⟨⟨_, inl_mem_upTo true⟩, rfl⟩
      · rcases hy with rfl | hy
        · exact ⟨⟨_, inl_mem_upTo false⟩, by simpa [tilePlace] using zero_mk⟩
        · exact ⟨⟨.inr ⟨y, hy⟩, inr_mem_upTo.2 le_rfl⟩, rfl⟩
  rw [h1, V1_triangle, zero_mk, dist_mk, dist_mk, dist_mk]
  simp only [sub_self, zero_sub, sub_zero, even_two, Even.neg_pow, zero_pow two_ne_zero, zero_add, add_zero]
  rw [Real.sqrt_sq hL, Real.sqrt_sq hy0, add_comm (_ ^ 2)]
  ring

theorem V1_base_le (hy0 : 0 ≤ y) (hy : ∀ a ∈ E, a ≤ y) :
    V1 (fun v : base E => tilePlace E j L v) ≤ y * wd j := by
  refine (V1_le_of_mem_hull _ ![0, !₂[y * wd j, 0]] ?_).trans_eq ?_
  · rintro ⟨(_ | _) | a, hv⟩
    · exact subset_convexHull _ _ ⟨0, rfl⟩
    · simp [base] at hv
    · exact segment_subset_convexHull (Set.mem_range_self 0) (Set.mem_range_self 1)
        (mem_segment (hE a a.2) (hy a a.2) _)
  · rw [V1_pair, zero_mk, dist_mk]
    simpa using Real.sqrt_sq (mul_nonneg hy0 (wd_nonneg j))

omit hE

def HasPlanarUnitExponentsPrice (φ : IntegralFunctional (TileParty E)) (j : ℕ) (L : ℝ) : Prop :=
  ∀ S : Finset (TileParty E), .inl false ∈ S → φ.g S = V1 fun v : S => tilePlace E j L v

namespace HasPlanarUnitExponentsPrice
variable {j} {φ : IntegralFunctional (TileParty E)} (h : HasPlanarUnitExponentsPrice φ j L) {n : ℕ} {e : Fin (n + 1) → ℝ} (he : Levels E n e) (hL : 0 < L)
include h he hL

theorem upTo_mem (k : Fin (n + 1)) : L + e k * wd j / 2 ≤ φ.g (upTo E (e k)) ∧
    φ.g (upTo E (e k)) ≤ L + e k * wd j / 2 + (e (Fin.last n) * wd j) ^ 2 / (4 * L) := by
  rw [h _ (inl_mem_upTo _), V1_upTo he.pos j hL.le (he.zero_or_mem k)]
  have h1 : L ≤ √(L ^ 2 + (e k * wd j) ^ 2) := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (e k * wd j)])
  have h2 := (sqrt_expand (x := e k * wd j) hL).2
  have h3 : (e k * wd j) ^ 2 / (2 * L) ≤ (e (Fin.last n) * wd j) ^ 2 / (2 * L) := by
    have := he.nonneg k
    have := wd_nonneg j
    have := he.mono.monotone (Fin.le_last k)
    gcongr
  have h4 : (e (Fin.last n) * wd j) ^ 2 / (2 * L) = 2 * ((e (Fin.last n) * wd j) ^ 2 / (4 * L)) := by
    field_simp
    ring
  constructor <;> linarith

theorem ends_eq : φ.g (ends E) = L := by
  rw [TileContexts.ends_eq he.pos, h _ (inl_mem_upTo _), V1_upTo he.pos j hL.le (.inl rfl)]
  simp [Real.sqrt_sq hL.le]

theorem univ_le : φ.g univ ≤ L + e (Fin.last n) * wd j := by
  rw [univ_eq he.le_last, h _ (inl_mem_upTo _), V1_upTo he.pos j hL.le (he.zero_or_mem _)]
  have h0 := mul_nonneg (he.nonneg (Fin.last n)) (wd_nonneg j)
  have : √(L ^ 2 + (e (Fin.last n) * wd j) ^ 2) ≤ L + e (Fin.last n) * wd j :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  linarith

omit hL in
theorem base_le : φ.g (base E) ≤ e (Fin.last n) * wd j :=
  (h _ o_mem_base).trans_le (V1_base_le he.pos j (he.nonneg _) he.le_last)

end HasPlanarUnitExponentsPrice
end AbcFoundations.Tiling.TileContexts
