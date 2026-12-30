import AbcConjecture.NumberFields.Effective.Fiber.Statement
import AbcConjecture.Foundations.Heights.ShearDivision.Residues

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Fiber.FiberCurveBound.CurveAtAux1
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.JetTheory AbcFoundations.Heights.FiberClasses AbcFoundations.Heights.ShearDivision AbcNumberFields.E.Rep AbcNumberFields.E.Fiber

theorem unif_shear {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → NameSampleSpace → ZMod (p ^ n)} (hE : Unif fun ω α => E α ω) {α γ : σ} (hne : α ≠ γ) {b : ZMod (p ^ n)}
    (hb : IsUnit b) (c : ZMod (p ^ n)) :
    Unif fun ω δ => Function.update E α (fun ω => b * E α ω + c * E γ ω) δ ω := by
  have := hE.comp (balanced_hom (shearHom α γ b c) (shearHom_surjective hne hb c))
  convert this using 1
  funext ω δ
  by_cases hδ : δ = α
  · subst hδ
    simp [shearHom]
  · simp [shearHom, hδ]

theorem curveAt : CurveAt := by
  intro p _ _ W n ζ κ κ₁ l σ _ _ α γ a k e e₀ b E N s₁ s₂ u x hζ hcb hn hne hk hE hN hs₂ hu hx
  dsimp only
  have hp : ((s₂ : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have isUnit : IsUnit ((s₂ : ℤ) : ZMod (p ^ n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).coprime_iff_not_dvd.2 hs₂).pow_left
  have bound := hcb E (fun v => ((N v : ℤ) : ZMod (p ^ n))) ((s₂ : ℤ) : ZMod (p ^ n)) ((s₁ : ℤ) : ZMod (p ^ n))
    (((s₁ : ℤ) : ZMod p) / ((s₂ : ℤ) : ZMod p)) hE (by simpa only [reduceModPrime_intCast hn] using hN) isUnit
    (by rw [reduceModPrime_intCast hn, reduceModPrime_intCast hn, div_mul_cancel₀ _ hp])
  simp only [reduceModPrime_intCast hn] at bound
  have hinj : Function.Injective fun v => ptK (((N v : ℤ) : ZMod p)) := primeFieldPoint_injective.comp hN
  have hUv : ∀ v, Unif fun ω δ =>
      Function.update E α (fun ω => E α ω + ((N v : ℤ) : ZMod (p ^ n)) * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using unif_shear hE hne isUnit_one ((N v : ℤ) : ZMod (p ^ n))
  have hUs := unif_shear hE hne isUnit ((s₁ : ℤ) : ZMod (p ^ n))
  have hnrmEs := nrm_zeta_eq hζ hUs hE a
  set z : Fin k → W.M.F := fun v =>
    ζ (Function.update E α fun ω => E α ω + ((N v : ℤ) : ZMod (p ^ n)) * E γ ω) a with hz
  set s := ptK (((s₁ : ℤ) : ZMod p) / ((s₂ : ℤ) : ZMod p)) with hs
  set h := hS (K := AlgebraicClosure (ZMod p)) p (fun v => ptK (((N v : ℤ) : ZMod p))) z s with hh
  have lip := hS_lip W.mass p hinj u z s
  have lip0 := hS_lip W.mass p hinj z z s
  have hnh : HCone.nrm h ≤ k * HCone.nrm (ζ E a) := lip0.2.trans_eq (by
    rw [Finset.sum_congr rfl fun v _ => nrm_zeta_eq hζ (hUv v) hE a, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul])
  have hsum : ∑ v, dist (u v) (z v) ≤ k * e₀ := by
    refine (Finset.sum_le_sum fun v _ => hu v).trans_eq ?_
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have near : dist x h ≤ k * e₀ + b := by
    have t := dist_triangle x (hS (K := AlgebraicClosure (ZMod p)) p (fun v => ptK (((N v : ℤ) : ZMod p))) u s) h
    linarith [lip.1]
  have ip : k * HCone.nrm (ζ E a) ^ 2 -
      (mass n κ (fun j => a (α, j)) - mass n κ (fun j => a (γ, j)) + e) ≤
      HCone.ip h (ζ (Function.update E α fun ω => ((s₂ : ℤ) : ZMod (p ^ n)) * E α ω + ((s₁ : ℤ) : ZMod (p ^ n)) * E γ ω) a) := by
    have := bound
    linarith
  have nc := near_curve hk hnh hnrmEs ip near
  refine ⟨nc.1, nc.2, ?_⟩
  have t := dist_triangle x h 0
  change dist x 0 ≤ _
  have e1 : HCone.nrm h = dist h 0 := rfl
  linarith

end AbcNumberFields.E.Fiber.FiberCurveBound.CurveAtAux1
