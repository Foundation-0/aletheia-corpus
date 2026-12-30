module

public import AbcConjecture.Foundations.JetTheory.Bands.Star
import AbcConjecture.Foundations.JetTheory.Bands.MemberOrder.Curve
import AbcConjecture.Foundations.JetTheory.Bands.MemberOrder.Legs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MemberOrder
open HCone Hadamard HarderNarasimhan Member
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {X P L : Member a}

private abbrev nodes (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K] : Finset (OnePoint K) :=
  Finset.univ.map (rat p)
private abbrev lab (X : Member a) (v : OnePoint K) : M.F := X.leg (Function.invFun (rat p) v)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem rat_mem (s : OnePoint (ZMod p)) : rat p s ∈ nodes K p := Finset.mem_map_of_mem _ (Finset.mem_univ s)
omit [Infinite K] [CharP K p] [PerfectRing K p] in
private theorem cast_card : ((nodes K p).card : ℝ) = p + 1 := by rw [card_rat, Nat.cast_succ]
private theorem S_eq_nrm (X : Member a) : X.S = nrm (hC p (nodes K p) (lab X)) := by rw [S_eq, sR_eq_nrm_hC]

private theorem exists_through (h : L.Unstable) :
    ∃ w : StrongCurve₂ p M, Through (nodes K p) (lab L) (nrm (L.leg OnePoint.infty)) w := by
  have star : IsStar (nodes K p) (lab L) (nrm (L.leg OnePoint.infty)) := by
    refine ⟨fun u hu v hv ne => L.leg_opp ?_, fun _ _ => L.nrm_leg _ _⟩
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hu
    obtain ⟨t, -, rfl⟩ := Finset.mem_map.1 hv
    rw [invFun_rat, invFun_rat]
    exact fun e => ne (congrArg _ e)
  refine star.exists_through ?_ ?_
  · have := (Fact.out : p.Prime).two_le
    rw [card_rat]
    omega
  · rw [← S_eq_nrm, (unstable_iff L).1 h, cast_card]
    exact le_of_eq (by ring)

variable [IsAlgClosed K] (hM : M.mass = 1)
include hM
private theorem exists_dir_foot (h : IsUnstablePart X P) : ∃ (d : ℝ) (φ : StrongCurve₂ p M),
    Dir (nodes K p) (fun v => (2 / ((p : ℝ≥0) + 1)) • lab P v) (lab X) d φ := by
  have semi := h.unstable₂.S_foot hM
  rw [S_eq_nrm] at semi
  simp only [← leg_smul]
  refine ⟨_, exists_dir (by simp [card_nodes]) semi (fun _ _ => dist_leg _ _ _ OnePoint.infty) ?_⟩
  have h₂ := HCone.dist_smul ((p : ℝ≥0) + 1) (X.leg OnePoint.infty) ((2 / ((p : ℝ≥0) + 1)) • P.leg OnePoint.infty)
  rw [← mul_smul, mul_div_cancel₀ _ (by positivity), NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] at h₂
  rw [← S_eq_nrm, h.eq, gap, h₂, cast_card, leg_smul, dist_comm]

theorem upper_of_isP (h : IsUnstablePart X P) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -ip (X.leg u) (P.leg s ⊞₂ X.leg t) ≤ (ipL P X - ipL X X) / 2 := by
  obtain ⟨d, φ, hφ⟩ := exists_dir_foot hM h
  obtain ⟨w, hw⟩ := exists_through h.unstable₂
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have key := hφ.upper hw (fun _ _ => P.nrm_leg _ _) (fun _ _ => X.nrm_leg_sq _)
    (fun _ _ => h.compat.symm.inner_leg_leg_eq_half _) (by rw [cast_card]; push_cast; field_simp)
    ((div_lt_one (by positivity)).2 (by rw [← one_add_one_eq_two]; gcongr)) (rat_mem s) (rat_mem t) (rat_mem u)
    ((rat p).injective.ne hst)
  simp only [lab, invFun_rat] at key
  rw [ipL, ipL, coneInner_self]
  linarith

theorem lower_of_isP (h : IsUnstablePart X ((p : ℝ≥0) • L)) (hc : Compat L X) {s t : OnePoint (ZMod p)} (hst : s ≠ t) (u) :
    -ip (L.leg u) (X.leg s ⊞₂ L.leg t) ≤ (ipL X L - ipL L L) / 2 := by
  obtain ⟨d, φ, hφ⟩ := exists_dir_foot hM h
  obtain ⟨w, hw⟩ := exists_through ((unstable_p_smul hM).1 h.unstable₂)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simp only [leg_smul, ← mul_smul] at hφ
  have key := hφ.lower hw (fun _ _ => L.nrm_leg _ _) (fun _ _ => X.nrm_leg_sq _)
    (fun _ _ => hc.inner_leg_leg_eq_half _) (by rw [cast_card]; push_cast; field_simp; ring)
    (by rw [← NNReal.coe_lt_coe]; push_cast; field_simp; linarith) (rat_mem s) (rat_mem t) (rat_mem u)
    ((rat p).injective.ne hst)
  simp only [lab, invFun_rat] at key
  rw [nrm_leg_sq] at key
  rw [ipL, ipL, coneInner_self, coneInner_comm (X.f 0)]
  linarith

end AbcFoundations.JetTheory.MemberOrder
