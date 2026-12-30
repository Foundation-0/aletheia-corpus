module

public import AbcConjecture.Foundations.Heights.Transfer.HarderNarasimhanProperties
public import AbcConjecture.Foundations.Places

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.FiberClasses

theorem near_curve {X : Type*} [MetricSpace X] [HCone X] [Hadamard X] {h u z : X} {k : ℕ} (hk : 0 < k) {r e δ : ℝ}
    (hh : HCone.nrm h ≤ k * r) (hz : HCone.nrm z = r) (ip : k * r ^ 2 - e ≤ HCone.ip h z) (near : dist u h ≤ δ) :
    k * r ^ 2 - e - δ * r ≤ HCone.ip u z ∧ dist ((k : ℝ≥0)⁻¹ • u) z ≤ δ / k + √(2 * e / k) := by
  have pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have hr : 0 ≤ r := hz ▸ HCone.nrm_nonneg z
  constructor
  · have lip := HCone.product_sub_product_le z h u
    rw [HCone.coneInner_comm z h, HCone.coneInner_comm z u, hz, dist_comm] at lip
    linarith [mul_le_mul_of_nonneg_left near hr]
  · refine (dist_triangle _ ((k : ℝ≥0)⁻¹ • h) _).trans (add_le_add ?_ (Real.le_sqrt_of_sq_le ?_))
    · rw [HCone.dist_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right near pos.le
    · have norm : (HCone.nrm h / k) ^ 2 ≤ r ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (HCone.nrm_nonneg h) pos.le) ((div_le_iff₀' pos).2 hh) 2
      have prod : r ^ 2 - e / k ≤ HCone.ip h z / k := by
        rwa [le_div_iff₀ pos, sub_mul, div_mul_cancel₀ _ pos.ne', mul_comm]
      rw [HCone.dist_sq_eq, HCone.nrm_smul, HCone.coneInner_smul_left, hz, NNReal.coe_inv, NNReal.coe_natCast,
        inv_mul_eq_div, inv_mul_eq_div, mul_div_assoc]
      linarith

abbrev node (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -N; 0, 1]

theorem lin_node {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {k : ℕ} (D : HarderNarasimhan.Data M k) {v : Fin k} {N : ℤ}
    (hg : D.g v = intCastMatrix₂ K (node N)) (s₁ s₂ : ℤ) : D.lin v (s₁, s₂) = (s₁ - N * s₂ : ℤ) := by
  simp [HarderNarasimhan.Data.lin, hg, intCastMatrix₂, sub_eq_add_neg]

section Field
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : JetTheory.ResData p} {n k : ℕ}

theorem reduceModPrime_intCast (hn : 0 < n) (x : ℤ) : reduceModPrime (x : ZMod (p ^ n)) = (x : ZMod p) := by
  rw [reduceModPrime, ZMod.natCast_val, ZMod.cast_intCast (dvd_pow_self p hn.ne')]

omit [NeZero p] in
theorem primeFieldPoint_injective : Function.Injective (ptK (p := p)) := fun _ _ h =>
  (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h)

theorem nrm_zeta_eq {ζ : Comb W n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : IsZeta ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E E' : σ → NameSampleSpace → ZMod (p ^ n)} (hE : Unif fun ω α => E α ω) (hE' : Unif fun ω α => E' α ω) (a) :
    HCone.nrm (ζ E a) = HCone.nrm (ζ E' a) := by
  rw [← sq_eq_sq₀ (HCone.nrm_nonneg _) (HCone.nrm_nonneg _), ← HCone.coneInner_self, ← HCone.coneInner_self, h.gram E a a hE,
    h.gram E' a a hE']

omit [NeZero p] in
theorem fib_eq_hS (D : HarderNarasimhan.Data W.M k) {N : Fin k → ℤ} (hg : ∀ v, D.g v = intCastMatrix₂ _ (node (N v)))
    (hN : Function.Injective fun v => (N v : ZMod p)) {s₁ s₂ : ℤ} (h₂ : (s₂ : ZMod p) ≠ 0) (off : D.Off (s₁, s₂)) :
    D.fib (s₁, s₂) = hS p (fun v => ptK (N v : ZMod p)) D.z (ptK ((s₁ : ZMod p) / s₂)) := by
  have h₂' : (s₂ : AlgebraicClosure (ZMod p)) ≠ 0 := by
    rwa [← map_intCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))), map_ne_zero]
  have point : ((s₁, s₂) : AlgebraicClosure (ZMod p) × AlgebraicClosure (ZMod p)) =
      (s₂ : AlgebraicClosure (ZMod p)) • HarderNarasimhan.pt (ptK ((s₁ : ZMod p) / (s₂ : ZMod p))) := by
    simp [HarderNarasimhan.pt, ptK, mul_div_cancel₀ _ h₂']
  have rows : ∀ v, ∃ c : AlgebraicClosure (ZMod p), D.g v 0 = c • HarderNarasimhan.nodeMat (ptK (N v : ZMod p)) 0 := fun v =>
    ⟨1, by ext j; fin_cases j <;> simp [hg, HarderNarasimhan.nodeMat, ptK, intCastMatrix₂]⟩
  have scalar := HarderNarasimhan.hnCurve_fiber_congr D D (.refl _) 0 (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => by simp)
    (fun w hw => absurd ⟨w, rfl⟩ hw) (HarderNarasimhan.pt (ptK ((s₁ : ZMod p) / s₂))) _ h₂'
  rw [hS_eq_hI W.mass p (N := fun v => ptK (N v : ZMod p)) (primeFieldPoint_injective.comp hN) fun v => ⟨_, D.int v⟩,
    hI_eq W.mass D _ rows (by simp [HarderNarasimhan.pt, ptK]), ← D.hnCurve_fiber_of_off off, point, scalar]
  simp
end Field

theorem dist_red_fib {A : Arith} {k : ℕ} (E : Arith.IntegerNodeData A k) {N : Fin k → ℤ} (hg : ∀ v, E.gz v = node (N v))
    (P : Nat.Primes) {s₁ s₂ : ℤ} {b : ℝ}
    (gh : ∀ E', E.IsRed P E' → E'.Off (s₁, s₂) → dist (A.reduceFiltration P (E.fib (qq (s₁, s₂)))) (E'.fib (s₁, s₂)) ^ 2 ≤ b)
    (hN : Function.Injective fun v => (N v : ZMod P)) (h₂ : (s₂ : ZMod P) ≠ 0)
    (h₁ : ∀ v, ((s₁ - N v * s₂ : ℤ) : ZMod P) ≠ 0) :
    dist (A.reduceFiltration P (E.fib (qq (s₁, s₂)))) (hS (K := AlgebraicClosure (ZMod P)) P (fun v => ptK (N v : ZMod P))
      (fun v => A.reduceFiltration P (E.z v)) (ptK ((s₁ : ZMod P) / s₂))) ^ 2 ≤ b := by
  have up : ∀ {x : ℤ}, (x : ZMod P) ≠ 0 → (x : Kbar P) ≠ 0 := fun hx e =>
    hx ((CharP.intCast_eq_zero_iff _ P _).2 ((CharP.intCast_eq_zero_iff (Kbar P) P _).1 e))
  obtain ⟨E', red⟩ := E.exists_isRed P fun v w hvw dvd => hvw (hN (by
    simpa [hg, neg_add_eq_zero, eq_comm] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).2 dvd))
  have rows : ∀ v, E'.g v = intCastMatrix₂ _ (node (N v)) := fun v => hg v ▸ red.1 v
  have off : E'.Off (s₁, s₂) :=
    ⟨fun e => up h₂ (congrArg Prod.snd e), fun v => (lin_node E' (rows v) s₁ s₂).trans_ne (up (h₁ v))⟩
  rw [← funext red.2.1, ← fib_eq_hS (W := A.res P) E' rows hN h₂ off]
  exact gh E' red off

end AbcFoundations.Heights.FiberClasses
