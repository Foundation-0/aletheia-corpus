/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Tangent
public import OAI.NumberTheory.RankCircuits.XL.Reef.Ledge
import OAI.NumberTheory.RankCircuits.Analytic.HW.Model
import OAI.NumberTheory.Transcendence.Modularity.GalEC.Model

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open WeierstrassCurve
variable {q : Nat.Primes}
variable {E : WeierstrassCurve ℚ} {W : WeierstrassCurve ℤ_[q]}

abbrev shoal (W : WeierstrassCurve ℤ_[q]) := W.map PadicInt.toZMod
abbrev pond (W : WeierstrassCurve ℤ_[q]) := W.map (algebraMap _ ℚ_[q])

/-- A consequence of minimality. -/
def Tight (W : WeierstrassCurve ℤ_[q]) :=
  ∀ c : VariableChange ℚ_[q], (c.u : ℚ_[q]) = q.val →
    ¬ WeierstrassCurve.IsIntegral ℤ_[q] (c • pond W)

def Hosts (E : WeierstrassCurve ℚ) (W : WeierstrassCurve ℤ_[q]) :=
  ∃ c : VariableChange ℚ_[q], c • spread E ℚ_[q] = pond W

lemma Hosts.elliptic [E.IsElliptic] (h : Hosts E W) : (pond W).IsElliptic := by
  obtain ⟨c,e⟩ := h
  rw [← e]; infer_instance

lemma Hosts.act (h : Hosts E W) (c : VariableChange ℤ_[q]) : Hosts E (c • W) := by
  obtain ⟨d,e⟩ := h
  refine ⟨c.map (algebraMap _ _) * d, ?_⟩
  rw [mul_smul,e,pond,map_variableChange]

lemma Tight.act (h : Tight W) (c : VariableChange ℤ_[q]) (hc : c.u = 1) :
    Tight (c • W) := by
  intro d hd
  rw [pond,← map_variableChange,← mul_smul]
  exact h _ (by simp [VariableChange.mul_def,VariableChange.map,hc,hd])

/-- The local shape of a model, and its Euler data. -/
def Shape (W : WeierstrassCurve ℤ_[q]) (g : Prop) (a : ℤ) :=
  ((shoal W).IsElliptic ∧ g ∧ a = echo (shoal W)) ∨
  (Hinge (shoal W) ∧ (shoal W).c₄ ≠ 0 ∧ ¬g ∧ a = pitch (shoal W)) ∨
  (Flat (shoal W) ∧ ¬g ∧ a = 0)

def Pier (E : WeierstrassCurve ℚ) (q : Nat.Primes) (g : Prop) (a : ℤ) :=
  ∃ W : WeierstrassCurve ℤ_[q], Hosts E W ∧ Tight W ∧ Shape W g a

namespace Pier

lemma bad {g a} (h : Pier E q g a) (hg : ¬g) : |a| ≤ 1 := by
  obtain ⟨W,-,-,hs⟩ := h
  rcases hs with ⟨-,e,-⟩ | ⟨-,-,-,rfl⟩ | ⟨-,-,rfl⟩
  · exact (hg e).elim
  · unfold pitch; split <;> decide
  · decide

lemma hasse {g a} (h : Pier E q g a) : a^2 ≤ 4 * (q.val : ℤ) := by
  by_cases hg : g
  · obtain ⟨W,-,-,hs⟩ := h
    rcases hs with ⟨he,-,rfl⟩ | ⟨-,-,hn,-⟩ | ⟨-,hn,-⟩
    · exact echo_hasse _
    · exact (hn hg).elim
    · exact (hn hg).elim
  · have hq : (1:ℤ) < q.val := by exact_mod_cast q.prop.one_lt
    nlinarith [abs_le.mp (bad h hg)]

open OAI.NumberTheory.Transcendence.Modularity.EC
  (localPair localPolynomial_eq redPair redPair_equiv economical_integralModel)

private lemma tight (D : WeierstrassCurve ℚ_[q]) [D.IsElliptic] [D.IsMinimal ℤ_[q]] :
    Tight (D.integralModel ℤ_[q]) := by
  intro c hc hi
  obtain ⟨W,he⟩ := hi.integral
  obtain ⟨a,ha⟩ := economical_integralModel ℤ_[q] D c W he
  have hu : (q.val : ℤ_[q]) * a = 1 := by
    apply IsFractionRing.injective ℤ_[q] ℚ_[q]
    rw [map_mul, map_natCast, map_one, ← hc, ha]
    exact c.u.mul_inv
  have h : IsUnit (q.val : ℤ_[q]) := ⟨⟨_,a,hu,(mul_comm _ _).trans hu⟩,rfl⟩
  apply IsLocalRing.notMem_maximalIdeal.mpr h
  rw [PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.subset_span rfl

private lemma lift (x : ZMod q.val) : ∃ x' : ℤ_[q], PadicInt.toZMod x' = x :=
  ⟨x.val, (map_natCast _ _).trans (ZMod.natCast_zmod_val _)⟩

open scoped Classical in
private lemma bad_shape (hh : Hosts E W) (ht : Tight W) (hd : (shoal W).Δ = 0) :
    Pier E q False
      (if (shoal W).c₄ = 0 then 0 else if (fork (shoal W)).Splits then 1 else -1) := by
  obtain ⟨x,y,h⟩ := Hinge.locate _ hd
  obtain ⟨r,hr⟩ := lift x
  obtain ⟨t,ht'⟩ := lift y
  let W' := move W r t
  have hh' : Hosts E W' := hh.act _
  have hu : Tight W' := ht.act _ rfl
  have e : shoal W' = move (shoal W) x y := by
    rw [shoal,map_move,hr,ht']
  split
  next hc =>
    obtain ⟨a,ha⟩ := h.can_flatten (by rw [move_c₄,hc])
    obtain ⟨s,hs⟩ := lift a
    refine ⟨leanBy W' s,hh'.act _,hu.act _ rfl,.inr (.inr ⟨?_,id,rfl⟩)⟩
    rw [shoal,map_leanBy,hs]
    change Flat (leanBy (shoal W') a)
    rwa [e]
  next hc =>
    refine ⟨W',hh',hu,.inr (.inl ?_)⟩
    rw [e, move_c₄]
    exact ⟨h,hc,id, if_congr (h.fork_splits hc) rfl rfl⟩

open Polynomial
open scoped Classical

private lemma shape_at (E : WeierstrassCurve ℚ) [E.IsElliptic] (q : Nat.Primes) :
    ∃ g a, Pier E q g a ∧
      HW.lp E q = 1 - C a * X + C (if g then (q.val : ℤ) else 0) * X^2 := by
  let D := (E.baseChange ℚ_[q]).minimal ℤ_[q]
  let W := integralModel ℤ_[q] D
  have : D.IsElliptic := by unfold D minimal baseChange; infer_instance
  have ht : Tight W := tight D
  have eh : spread E ℚ_[q] = E.baseChange ℚ_[q] :=
    congrArg E.map (Subsingleton.elim ..)
  have hh : Hosts E W :=
    ⟨(exists_isMinimal ℤ_[q] (E.baseChange ℚ_[q])).choose, by
      rw [eh]
      exact (D.baseChange_integralModel_eq _).symm⟩
  have hpair : localPair ℤ_[q] (E.baseChange ℚ_[q]) = redPair (shoal W) := by
    change redPair (D.reduction ℤ_[q]) = _
    rw [← redPair_equiv _ PadicInt.residueField, reduction, WeierstrassCurve.map_map,
      ← PadicInt.toZMod_eq_residueField_comp_residue]
  rw [HW.lp, localPolynomial_eq, hpair, redPair]
  by_cases hg : (shoal W).Δ ≠ 0
  · have : (shoal W).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hg⟩
    refine ⟨True,echo (shoal W), ⟨W,hh,ht,.inl ⟨this,trivial,rfl⟩⟩,?_⟩
    rw [ite_eq_left hg, Nat.card_zmod, ite_eq_left trivial]
    rfl
  refine ⟨False, _, bad_shape hh ht (not_not.mp hg), ?_⟩
  rw [ite_eq_right hg, ite_eq_right id]
  by_cases hc : (shoal W).c₄ = 0
  · simp [hc]
  rw [ite_eq_left hc, ite_eq_right hc]
  rfl

private lemma coeff_quad (a b : ℤ) :
    (1 - C a * X + C b * X^2).coeff 2 = b := by
  norm_num only [coeff_add,coeff_sub,coeff_C_mul,coeff_one,coeff_X,coeff_X_pow]
  simp

open Filter in
theorem exists_atlas (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ A : Classic.Atlas,
      (∀ q, Pier E q (A.good q) (A.trace q)) ∧
      ∀ q : Nat.Primes, (E.baseChange ℚ_[q]).localPolynomial ℤ_[q] = A.poly q := by
  choose g a h e using shape_at E
  have ho : ∀ᶠ q in cofinite, g q := by
    obtain ⟨W,hw,c,he⟩ := HW.exists_short E
    filter_upwards [HW.eventually_lp hw.2.2.2 c he] with q hq
    have hc := congrArg (fun f : ℤ[X] => f.coeff 2) ((e q).symm.trans hq)
    rw [coeff_quad, coeff_quad] at hc
    by_contra hn
    rw [ite_eq_right hn] at hc
    exact (Nat.cast_ne_zero.mpr q.prop.ne_zero) hc.symm
  exact ⟨⟨g,a,ho,fun q => hasse (h q),fun q => bad (h q)⟩,h,e⟩

end Pier
end OAI.NumberTheory.RankCircuits.XL.Reef
