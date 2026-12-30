module

public import AbcConjecture.Foundations.Places.FiberBounds.SectionHeight.Graph
public import AbcConjecture.Foundations.Places.FiberBounds.SectionHeight.Jets

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace SectionHeight
open Arith HarderNarasimhan PP.Sub

theorem margin_le {e R H m : ℕ} (he : e ≤ 3 * m) (hR : R ≤ m) (hm : 1 ≤ m) (hH : 1 ≤ H) :
    margin e (2 * R) ((2 * H) ^ (e - 1)) ≤ 90 * m ^ 2 * Real.log (2 * H * m) := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hH' : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have big : (2 * m : ℝ) ≤ 2 * H * m := by nlinarith
  have log₀ : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have log₁ : Real.log (2 * H) ≤ Real.log (2 * H * m) := Real.log_le_log (by positivity) (by nlinarith)
  have log₂ : Real.log (2 * (7 * m : ℕ)) ≤ 4 * Real.log (2 * H * m) := by
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) (le_trans ?_ (pow_le_pow_left₀ (by positivity) big 4))
    rw [mul_pow]
    push_cast
    linarith [le_self_pow₀ hm' four_ne_zero]
  have count : ((2 * R : ℕ) * (e - 1 : ℕ) : ℝ) ≤ 6 * m ^ 2 := by
    have : 2 * R * (e - 1) ≤ 2 * m * (3 * m) := Nat.mul_le_mul (by omega) (by omega)
    exact (by exact_mod_cast this : ((2 * R : ℕ) * (e - 1 : ℕ) : ℝ) ≤ 2 * m * (3 * m)).trans_eq (by ring)
  have first := mul_le_mul count log₁ log₀ (by positivity)
  have second : mg (e + 2 * (2 * R)) ≤ 28 * m ^ 2 * Real.log (2 * H * m) := by
    refine (margin_mono₂ (show e + 2 * (2 * R) ≤ 7 * m by omega)).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left log₂ (Nat.cast_nonneg (7 * m))
    have h₂ := mul_le_mul_of_nonneg_right (le_self_pow₀ hm' two_ne_zero) (log₀.trans log₁)
    rw [mg]
    push_cast at h₁ ⊢
    linarith
  rw [margin, Real.log_pow, ← mul_assoc]
  linarith

variable {A : Arith} {k : ℕ} (E : IntegerNodeData A k)

abbrev src (e : ℕ) : A.M.Sub (Fin e ⊕ Rows E.R) := subDirectSum ⊤ (lam E.z E.R)
abbrev gt (e : ℕ) : Matrix (Rows E.R) (Fin e ⊕ Rows E.R) ℤ := gate (co E.gz E.R e)

theorem Gam_eq_comap (e : ℕ) : E.Gam e = (lam E.z E.R).comap (intCastMatrix₂ ℚ (co E.gz E.R e)) :=
  Gam_eq E.toData E.cast E.one e

theorem Gam_red_eq {P : Nat.Primes} {E' : Data (A.res P).M k} (h : E.IsRed P E') (e : ℕ) :
    E'.Gam e = (A.red P (lam E.z E.R)).comap (intCastMatrix₂ _ (co E.gz E.R e)) := by
  rw [Gam_eq E' h.1 E.one, red_lam, h.2.2, funext h.2.1]

theorem red_Gam_le {P : Nat.Primes} {E' : Data (A.res P).M k} (h : E.IsRed P E') (e : ℕ) :
    A.red P (E.Gam e) ≤ E'.Gam e := by
  rw [Gam_eq_comap, Gam_red_eq E h, ← top_inf_eq (comap _ (lam E.z E.R))]
  exact (red_comap_le P _ ⊤ _).trans inf_le_right

variable (d : Degree A)

include d in
theorem length_Gamma_sub_le_tauAt {P : Nat.Primes} {E' : Data (A.res P).M k} (h : E.IsRed P E') (e : ℕ) :
    FiniteLengthSystem.lg (E'.Gam e) - FiniteLengthSystem.lg (E.Gam e) ≤ A.tauAt P (gt E e) (src E e) := by
  rw [Gam_eq_comap, Gam_red_eq E h]
  exact length_comap_reduction_le _ d (word_lam E) P

theorem le_degTw_Gam (ν : Twist A) {e m : ℕ} (hR : 1 ≤ E.RR) (he : e ≤ 3 * m) (hm : E.RR ≤ m)
    (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    ∑ v, -d.Dnu ν (E.z v) - d.degTw ν (img (gt E e) (src E e)) + ∑ ℓ ∈ s, Real.log ℓ * A.tauAt ℓ (gt E e) (src E e) -
      90 * m ^ 2 * Real.log (2 * E.H * m) ≤ d.degTw ν (E.Gam e) := by
  have hH := one_le_H E hR
  have one : (1 : ℝ) ≤ (2 * E.H) ^ (e - 1) := one_le_pow₀ (by linarith [(Nat.one_le_cast (α := ℝ)).2 hH])
  have law := le_degTw_comap (co E.gz E.R e) d ν (word_lam E) one (normLe_co E e) s hs
  rw [degTw_lam, Fintype.card_fin, card_Rows, ← Data.RR, ← Gam_eq_comap] at law
  linarith [margin_le he hm (hR.trans hm) hH]

theorem gam_large (ν : Twist A) {e : ℕ} (he : 2 * E.RR ≤ e) :
    ∑ v, -d.Dnu ν (E.z v) - 90 * e ^ 2 * Real.log (2 * E.H * e) ≤ d.degTw ν (E.Gam e) := by
  rcases Nat.eq_zero_or_pos E.RR with hR | hR
  · have empty : IsEmpty (Rows E.R) := Fintype.card_eq_zero_iff.1 (by rw [card_Rows, ← Data.RR, hR])
    have top : lam E.z E.R = ⊤ := by rw [lam, ← directSumSub_top, Subsingleton.elim (fun _ : Rows E.R => _) _]
    have log : 0 ≤ Real.log (2 * E.H * e) := by exact_mod_cast Real.log_natCast_nonneg (2 * E.H * e)
    rw [← degTw_lam, Gam_eq_comap, top, comap_top, d.degTw_top, d.degTw_top, zero_sub, neg_nonpos]
    positivity
  · have law := le_degTw_Gam E d ν (e := e) (m := e) hR (by omega) (by omega) ∅ (Finset.disjoint_empty_left _)
    rwa [img, castM_gate_eq_gate_castM, map_gate_top_oplus_eq_top _ _ (map_co_top E.toData E.cast E.one he), d.degTw_top, sub_zero,
      Finset.sum_empty, add_zero] at law

theorem gam_small (hR : 1 ≤ E.RR) {e : ℕ} (he : e ≤ 2 * E.RR + 1) (s : Finset Nat.Primes) :
    ∑ v, -d.D (E.z v) + ∑ P ∈ s, A.tauAt P (gt E e) (src E e) * Real.log P -
      90 * E.RR ^ 2 * Real.log (2 * E.H * E.RR) ≤ d.deg (E.Gam e) := by
  have law := le_degTw_Gam E d (Twist.triv A) (e := e) hR (by omega) le_rfl s (Finset.disjoint_empty_right _)
  simp only [d.degTw_triv, d.Dnu_triv, mul_comm (Real.log _) (A.tauAt _ _ _)] at law
  linarith [d.nonpos _ (word_map (intCastMatrix₂ ℚ (gt E e)) (word_osum_of_word word_top (word_lam E)))]

end SectionHeight
end AbcFoundations
