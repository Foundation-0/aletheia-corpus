/- Reading edition
Shows that quartic products of coordinate generators inside characteristic theta series,
normalized by a base theta value, satisfy a degree 100 bound by inductively multiplying
generators through a closure predicate.
-/

import P.SpecialSubvarieties.T.ThetaParametrizationAndCountingInputs
import P.AdditionalResults.D.DirectionalDerivativeCalculus

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.C.QuarticThetaMomentDegreeBound
open Siegel2 Matrix Complex GrowthBounds GrowthBounds.P
open Siegel2.AnalyticUniformization (Point3 sym heightSubmodule)
variable {g M : ℕ}

def Q (c : LayeredIndex g M) (b : ℕ) (F : Point3 g → sameValueAt g → ℂ) : Prop :=
  (∀ v ∈ LevelFunction g, HasExpGrowthOnReals (F v)) ∧ Place2 (hCoeffZeroNe M) b fun v => InputCodeIndex M c (F v) v / zeroCharTheta M v
def partner (M : ℕ) (v : Point3 g) (i : Option (Fin g)) (u : sameValueAt g) : ℂ := i.elim 1 fun i => hLt2 M v i u
variable {c : LayeredIndex g M} {b b' : ℕ} {F F' : Point3 g → sameValueAt g → ℂ}
theorem Q.mono (h : Q c b F) (hb : b ≤ b' := by norm_num) : Q c b' F := ⟨h.1, h.2.mono hb⟩
theorem Q.congr (h : Q c b F) (e : ∀ v ∈ LevelFunction g, ∀ u, F' v u = F v u) : Q c b F' :=
  ⟨fun v hWitness => by rw [funext (e v hWitness)]; exact h.1 v hWitness, h.2.congr fun v hWitness => by rw [funext (e v hWitness)]⟩
variable (profileMoment : ThetaAnalyticFoundations)
include profileMoment
theorem Q.add (h : Q c b F) (h' : Q c b F') : Q c b fun v u => F v u + F' v u :=
  ⟨fun v hWitness => exp_growth_add profileMoment (h.1 v hWitness) (h'.1 v hWitness), (h.2.add h'.2).congr fun v hWitness => by
    rw [(theta_moment_properties profileMoment M c).add' (mem_analytic_domain_of_mem_level_set profileMoment hWitness) (h.1 v hWitness) (h'.1 v hWitness), add_div]⟩
theorem Q.mul (h : Q c b F) (a : hPos13 g M ⊕ (Fin g × Fin g) ⊕ Fin g × Fin g) : Q c (b + 1) fun v u => hCoeffZeroNe M a v * F v u :=
  ⟨fun v hWitness => exp_growth_mul profileMoment (exp_growth_const profileMoment _) (h.1 v hWitness), (h.2.mul (Place2.coord3 a)).congr fun v hWitness => by
    rw [(theta_moment_properties profileMoment M c).computable_nat_mul]; ring⟩
theorem Q.h (h : Q c b F) (i j : Fin g) : Q c (b + 1) fun v u => logHeight2 M v i j * F v u := h.mul profileMoment (.inr (.inr (i, j)))
theorem rep (auxInput5 : NormalizedThetaEstimates) (hM : BoxInputIndex g M) (h : ∀ a, Q c b fun v u => partner M v a u * F v u) (i : Option (Fin g)) :
    Q c (b + 1) fun v u => optionalCoordinate i u * F v u := by
  rcases i with _ | i
  · exact (h none).mono b.le_succ
  have e : ∀ v ∈ LevelFunction g, (fun u => optionalCoordinate (some i) u * F v u) = fun u => ∑ a, firstMomentMatrix M v a i * (partner M v (some a) u * F v u) :=
    fun v hWitness => funext fun u => by
      have : u ᵥ* (firstMomentMatrix M v)⁻¹ ᵥ* firstMomentMatrix M v = u := by
        rw [vecMul_vecMul, nonsing_inv_mul _ ((auxInput5 g M hM).2.2 v hWitness).2.1.isUnit, vecMul_one]
      simp only [← mul_assoc, ← Finset.sum_mul]
      have k : u i = ∑ a, hLt2 M v a u * firstMomentMatrix M v a i := (congrFun this i).symm
      have k' : u i = ∑ a, firstMomentMatrix M v a i * hLt2 M v a u := k.trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
      exact congrArg (· * F v u) k'
  refine ⟨fun v hWitness => ?_, (Place2.sum2 Finset.univ fun a => (h (some a)).2.mul (Place2.coord3 (.inr (.inl (a, i))))).congr fun v hWitness => ?_⟩
  · beta_reduce
    rw [e v hWitness]
    exact exp_growth_sum profileMoment _ fun a => exp_growth_mul profileMoment (exp_growth_const profileMoment _) ((h _).1 v hWitness)
  · beta_reduce
    rw [e v hWitness, (theta_moment_properties profileMoment M c).sum2 profileMoment (mem_analytic_domain_of_mem_level_set profileMoment hWitness) _ _ fun a => (h (some a)).1 v hWitness, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by simp only [hCoeffZeroNe, Sum.elim_inr, Sum.elim_inl]; ring

theorem quartic_product_expansion (aevalTower_aeval_scaled : GrowthStatement) (hM : BoxInputIndex g M) (i j k l : Option (Fin g)) :
    Q c 91 fun v u => partner M v i u * partner M v j u * partner M v k u * partner M v l u := by
  have r : ∀ {f : Point3 g → ℂ}, Place2 (twistedBlock M) 90 f → Place2 (hCoeffZeroNe M) 90 f := Place2.rename .inl fun _ => rfl
  have q0 : Q c 1 fun _ _ => 1 := ⟨fun _ _ => exp_growth_one profileMoment, Place2.coord3 (φ := hCoeffZeroNe M) (.inl (.inl c))⟩
  have hQPiNorm : ∀ i, Q c 1 fun v u => hLt2 M v i u := fun i =>
    ⟨fun v _ => exp_growth_inverse_column_form profileMoment M v i, Place2.coord3 (φ := hCoeffZeroNe M) (.inl (.inr (.inl (c, i))))⟩
  have p2 : ∀ i j, Q c 90 fun v u => periodVector3 M v i j u := fun i j =>
    ⟨fun v _ => expGrowth_quadratic_hermite profileMoment v i j, r (aevalTower_aeval_scaled g M hM c i j i i).1⟩
  have hQTriple : ∀ i j k, Q c 90 fun v u => correctedCubicProduct M v i j k u := fun i j k =>
    ⟨fun v _ => expGrowth_cubic_hermite profileMoment v i j k, r (aevalTower_aeval_scaled g M hM c i j k i).2.1⟩
  have hQQuadruple : ∀ i j k l, Q c 90 fun v u => hScaleLe4 M v i j k l u := fun i j k l =>
    ⟨fun v _ => expGrowth_quartic_hermite profileMoment v i j k l, r (aevalTower_aeval_scaled g M hM c i j k l).2.2⟩
  have hQPiNormPair : ∀ i j, Q c 90 fun v u => hLt2 M v i u * hLt2 M v j u := fun i j =>
    ((p2 i j).add profileMoment (q0.h profileMoment i j).mono).congr fun v _ u => by simp only [periodVector3]; ring
  have hQPiNormTriple : ∀ i j k, Q c 90 fun v u => hLt2 M v i u * hLt2 M v j u * hLt2 M v k u := fun i j k =>
    ((hQTriple i j k).add profileMoment ((((hQPiNorm k).h profileMoment i j).add profileMoment ((hQPiNorm j).h profileMoment i k)).add profileMoment ((hQPiNorm i).h profileMoment j k)).mono).congr
      fun v _ u => by simp only [correctedCubicProduct]; ring
  have s : ∀ i j k l, Q c 91 fun v u => logHeight2 M v i j * periodVector3 M v k l u + logHeight2 M v k l * periodVector3 M v i j u +
      logHeight2 M v i j * (logHeight2 M v k l * 1) := fun i j k l =>
    (((p2 k l).h profileMoment i j).add profileMoment ((p2 i j).h profileMoment k l)).add profileMoment ((q0.h profileMoment k l).h profileMoment i j).mono
  have hQPiNormQuadruple : ∀ i j k l, Q c 91 fun v u => hLt2 M v i u * hLt2 M v j u * hLt2 M v k u * hLt2 M v l u := fun i j k l =>
    (((((hQQuadruple i j k l).mono (by norm_num)).add profileMoment (s i j k l)).add profileMoment (s i k j l)).add profileMoment (s i l j k)).congr
      fun v _ u => by simp only [hScaleLe4, periodVector3]; ring
  rcases i with _ | i <;> rcases j with _ | j <;> rcases k with _ | k <;> rcases l with _ | l <;>
    simp only [partner, Option.elim, mul_one, one_mul]
  exacts [q0.mono, (hQPiNorm _).mono, (hQPiNorm _).mono, (hQPiNormPair _ _).mono, (hQPiNorm _).mono, (hQPiNormPair _ _).mono, (hQPiNormPair _ _).mono, (hQPiNormTriple _ _ _).mono,
    (hQPiNorm _).mono, (hQPiNormPair _ _).mono, (hQPiNormPair _ _).mono, (hQPiNormTriple _ _ _).mono, (hQPiNormPair _ _).mono, (hQPiNormTriple _ _ _).mono, (hQPiNormTriple _ _ _).mono, hQPiNormQuadruple _ _ _ _]

theorem quartic_theta_moment_degree_bound (auxInput5 : NormalizedThetaEstimates) (aevalTower_aeval_scaled : GrowthStatement) : QuarticThetaMomentDegreeBound := by
  intro g M hM c i j k l
  have a1 : ∀ j k l, Q c 92 fun v u => optionalCoordinate i u * (partner M v j u * partner M v k u * partner M v l u) := fun j k l =>
    rep profileMoment auxInput5 hM (fun a => (quartic_product_expansion profileMoment aevalTower_aeval_scaled hM a j k l).congr fun _ _ _ => by ring) i
  have a2 : ∀ k l, Q c 93 fun v u => optionalCoordinate j u * (optionalCoordinate i u * partner M v k u * partner M v l u) := fun k l =>
    rep profileMoment auxInput5 hM (fun a => (a1 a k l).congr fun _ _ _ => by ring) j
  have a3 : ∀ l, Q c 94 fun v u => optionalCoordinate k u * (optionalCoordinate i u * optionalCoordinate j u * partner M v l u) := fun l =>
    rep profileMoment auxInput5 hM (fun a => (a2 a l).congr fun _ _ _ => by ring) k
  have hQGeneratorMulTriple : Q c 95 fun _ u => optionalCoordinate l u * (optionalCoordinate i u * optionalCoordinate j u * optionalCoordinate k u) :=
    rep profileMoment auxInput5 hM (fun a => (a3 a).congr fun _ _ _ => by ring) l
  have hQGeneratorQuadruple : Q c 95 fun _ u => optionalCoordinate i u * optionalCoordinate j u * optionalCoordinate k u * optionalCoordinate l u := hQGeneratorMulTriple.congr fun _ _ _ => by ring
  exact hQGeneratorQuadruple.2.mono

end ZilberPink3.C.QuarticThetaMomentDegreeBound
