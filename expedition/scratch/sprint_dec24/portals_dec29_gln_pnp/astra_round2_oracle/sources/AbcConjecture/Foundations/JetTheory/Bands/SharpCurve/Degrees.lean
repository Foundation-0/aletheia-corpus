module

public import AbcConjecture.Foundations.JetTheory.Bands.Order
public import AbcConjecture.Foundations.JetTheory.Bands.SharpCurve.ThreeNodes

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Sharp
open HCone Hadamard HarderNarasimhan Member
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M}

theorem card_nodes : Fintype.card (OnePoint (ZMod p)) = p + 1 := by
  have h : Fintype.card (Option (ZMod p)) = p + 1 := by rw [Fintype.card_option, ZMod.card p]
  exact h

theorem two_le_p : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le

theorem exists_third (s t : OnePoint (ZMod p)) : ∃ u, s ≠ u ∧ t ≠ u := by
  classical
  have h : ({s, t} : Finset (OnePoint (ZMod p))).card < (Finset.univ : Finset (OnePoint (ZMod p))).card := by
    have := (Fact.out : p.Prime).two_le
    have := Finset.card_le_two (a := s) (b := t)
    rw [Finset.card_univ, card_nodes]
    omega
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  exact ⟨u, Ne.symm hu.1, Ne.symm hu.2⟩

theorem exists_two (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  obtain ⟨t, ht, -⟩ := exists_third s s
  obtain ⟨u, hu, hu'⟩ := exists_third s t
  exact ⟨t, u, ht, hu, hu'⟩

theorem sum_nodes (x : ℝ) : ∑ _s : OnePoint (ZMod p), x = (p + 1) * x := by
  rw [Finset.sum_const, Finset.card_univ, card_nodes, nsmul_eq_mul]
  push_cast
  rfl

variable {X Y Z L : Member a}

theorem memberInner_symm (X Y : Member a) : ipL X Y = ipL Y X := coneInner_comm _ _

theorem memberInner_smul_smul (s t : ℝ≥0) (X Y : Member a) : ipL (s • X) (t • Y) = s * t * ipL X Y := coneInner_smul_smul _ _ _ _

theorem memberInner_smul_fst (s : ℝ≥0) (X Y : Member a) : ipL (s • X) Y = s * ipL X Y := coneInner_smul_left _ _ _

theorem memberInner_smul_snd (t : ℝ≥0) (X Y : Member a) : ipL X (t • Y) = t * ipL X Y := coneInner_smul_right _ _ _

theorem memberInner_self_eq_norm_sq (X : Member a) : ipL X X = nrm (X.f 0) ^ 2 := coneInner_self _

theorem inner_leg_leg_same (h : Compat X Y) (s) : ip (X.leg s) (Y.leg s) = ipL X Y / 2 := by
  classical
  rw [h.inner_leg_leg_eq_ite, ite_eq_left rfl]

theorem inner_leg_leg_eq_neg_half (h : Compat X Y) {s t} (hst : s ≠ t) : ip (X.leg s) (Y.leg t) = -ipL X Y / 2 := by
  classical
  rw [h.inner_leg_leg_eq_ite, ite_eq_right hst]

theorem nrm_leg_sq (X : Member a) (s) : nrm (X.leg s) ^ 2 = ipL X X / 2 := by
  rw [← coneInner_self, inner_leg_leg_same X.compatible_self]

theorem par_leg (h : Compat X Y) {s t} (hst : s ≠ t) : Par (Y.leg s) (Y.leg t) (X.leg s) :=
  ((Y.leg_opp hst).keeps_iff _).1 (h.keeps_leg hst).1

theorem dist_leg_sq (h : Compat X Y) (s) :
    dist (X.leg s) (Y.leg s) ^ 2 = (ipL X X + ipL Y Y - 2 * ipL X Y) / 2 := by
  rw [dist_sq_eq, nrm_leg_sq, nrm_leg_sq, inner_leg_leg_same h]
  ring

theorem dist_leg (h : Compat X Y) (s t) : dist (X.leg s) (Y.leg s) = dist (X.leg t) (Y.leg t) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_leg_sq h, dist_leg_sq h]

variable [Algebra (ZMod p) K]

def lab (X : Member a) (v : OnePoint K) : M.F := X.leg (Function.invFun (rat p) v)

theorem lab_rat_eq_leg (X : Member a) (s) : lab X (rat p s) = X.leg s := by
  rw [lab, Function.leftInverse_invFun (rat p).injective]

variable [Infinite K] [CharP K p] [PerfectRing K p]

def curve (X : Member a) : StrongCurve₂ p M := hC p (Finset.univ.map (rat p)) (lab X)

def deg (X : Member a) (η : StrongCurve₂ p M) : ℝ := CurveFiltration.Deg (Finset.univ.map (rat p)) (lab X) η

theorem deg_eq (X : Member a) (η : StrongCurve₂ p M) : deg X η = ∑ s, CurveFiltration.con (rat p s) (X.leg s) η - η.dg := by
  simp only [deg, CurveFiltration.Deg, Finset.sum_map, lab_rat_eq_leg]

theorem curve_fib (X : Member a) (t) : (curve X).fib t = X.star 1 t := by
  simp only [curve, hC_fib, Member.star, hAll, _root_.one_smul]
  rfl

theorem nrm_curve (X : Member a) : nrm (curve X) = X.S := by
  rw [S, ← curve_fib, CurveFiltration.nrm_fib]

theorem isHarderNarasimhan_memberCurve (X : Member a) : CurveFiltration.IsHarderNarasimhan₂ (Finset.univ.map (rat p)) (lab X) (curve X) := isHarderNarasimhan_strongCurve p _ _

theorem deg_le (X : Member a) {η : StrongCurve₂ p M} (h : η.HasFiniteCurveDegree) : deg X η ≤ ip η (curve X) := (isHarderNarasimhan_memberCurve X).le η h

theorem deg_curve (X : Member a) : deg X (curve X) = X.S ^ 2 := by
  rw [← nrm_curve]; exact (isHarderNarasimhan_memberCurve X).eq

theorem env {R : Member a} (h : Compat X R) : X.S ^ 2 - R.S ^ 2 - 2 * (deg X (curve R) - deg R (curve R)) ≤
    2 * ((p + 1) * dist (X.leg OnePoint.infty) (R.leg OnePoint.infty)) ^ 2 := by
  have h₁ := ((isHarderNarasimhan_memberCurve R).env (isHarderNarasimhan_memberCurve X)).2
  have h₂ : ∑ v ∈ Finset.univ.map (rat p), dist (lab R v) (lab X v) =
      (p + 1) * dist (X.leg OnePoint.infty) (R.leg OnePoint.infty) := by
    simp only [Finset.sum_map, lab_rat_eq_leg]
    rw [← sum_nodes]
    exact Finset.sum_congr rfl fun s _ => by rw [dist_comm, dist_leg h]
  rwa [h₂, nrm_curve, nrm_curve] at h₁

end AbcFoundations.JetTheory.Sharp
