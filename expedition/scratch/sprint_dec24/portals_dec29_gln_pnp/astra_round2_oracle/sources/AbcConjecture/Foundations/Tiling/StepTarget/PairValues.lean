module

public import AbcConjecture.Foundations.Tiling.Cuts

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.StepTarget

variable {A : Type} [Fintype A] (F : Flat)

omit [Fintype A] in
theorem scale_scale (e : End A) (a b : ℝ) : (e.scale a).scale b = e.scale (b * a) := by
  simp only [End.scale, smul_smul, mul_assoc]

omit [Fintype A] in
theorem up_zero (e : End A) : e.up 0 = e := by
  simp only [End.up, add_zero]

omit [Fintype A] in
theorem up_scale (e : End A) (c t : ℝ) : (e.up c).scale t = (e.scale t).up (t * c) := by
  simp only [End.up, End.scale, mul_add]
  rfl

theorem plain_scale_eq (t : ℝ) : (End.plain A).scale t = End.plain A := by
  simp only [End.plain, End.scale, smul_zero, mul_zero]

theorem rad_plain : (End.plain A).rad = 0 := by
  simp [End.plain, End.rad]

theorem pi_up {P : Type} [Fintype P] {B : P → Type} (e : ∀ p, End (B p)) (c : P → ℝ) :
    (End.pi fun p => (e p).up (c p)) = (End.pi e).up (∑ p, c p) := by
  simp only [End.pi, End.up, sum_add_distrib]
  rfl

theorem plain_ne [Nonempty A] : ∃ ω, (End.plain A).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty A›
  refine ⟨ω, fun h => ?_⟩
  have h1 : (End.plain A).T ω (fun _ => ω) = 0 := congrFun h _
  simp [End.plain] at h1

theorem pair_plain_ne (s : ℝ) {u : End A} (hu : ∃ ω, u.T ω ≠ 0) : (pair s (End.plain A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  refine fun h => hx ?_
  have h1 : (pair s (End.plain A) u).T (Sum.rec (fun _ => ω) x) = 0 := congrFun h _
  simp only [pair, link, WeightedPlacedTensor.up, End.plain, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero] at h1
  rw [sum_eq_single ω (fun β _ hβ => by simp [hβ.symm]) (by simp), sum_eq_single ω
    (fun β _ hβ => by simp [hβ.symm]) (by simp)] at h1
  simpa using h1

theorem pair_scale (s t : ℝ) (τ u : End A) : pair (t * s) (τ.scale t) (u.scale t) = (pair s τ u).scale t := by
  simp only [pair, link, WeightedPlacedTensor.up, WeightedPlacedTensor.scale, WeightedPlacedTensor.at_, End.scale]
  congr 1
  · funext v
    cases v with
    | inl l => ext i; fin_cases i <;> simp
    | inr l => rfl
  · funext v
    cases v <;> rfl
  · ring

theorem value_pair_scale (hF : F.Homog) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (τ u : End A) :
    (pair (t * s) (τ.scale t) (u.scale t)).rv F = t * (pair s τ u).rv F := by
  rw [pair_scale, WeightedPlacedTensor.value_scale_eq_mul F hF _ ht]

theorem value_pair_up (s c : ℝ) (τ u : End A) : (pair s (τ.up c) u).rv F = (pair s τ u).rv F + c := by
  rw [← WeightedPlacedTensor.value_up_eq_add]
  congr 1
  simp only [pair, link, WeightedPlacedTensor.up, End.up]
  congr 1
  ring

theorem gain_scale (hF : F.Homog) {t : ℝ} (ht : 0 ≤ t) (τ : End A) : (τ.scale t).gain F = t * τ.gain F := by
  have h := value_pair_scale F hF 0 ht τ (End.plain A)
  rwa [mul_zero, plain_scale_eq] at h

theorem gain_up (c : ℝ) (τ : End A) : (τ.up c).gain F = τ.gain F + c := value_pair_up F 0 c τ _

theorem ex_eq {a : WeightedPlacedTensor} (h : a.T ≠ 0) (G : ℝ) : a.ex F G = Real.exp (a.rv F / G) := by simp [WeightedPlacedTensor.ex, h]

theorem value_pair_plain_plain [Nonempty A] {s : ℝ} (hs : 0 ≤ s) : (pair s (End.plain A) (End.plain A)).rv F = 0 := by
  have h := ex_pair_plain (A := A) F hs 1
  rwa [ex_eq F (pair_plain_ne s plain_ne), div_one, Real.exp_eq_one_iff] at h

theorem value_pair_le_plain_add_gain (s : ℝ) {τ u : End A} (h : (pair s τ u).T ≠ 0) (hu : ∃ ω, u.T ω ≠ 0)
    (hτ : (pair 0 τ (End.plain A)).T ≠ 0) :
    (pair s τ u).rv F ≤ (pair s (End.plain A) u).rv F + τ.gain F := by
  have cut := WeightedPlacedTensor.Img.rv_le_of_img F (pair_cut s τ u) h
  rwa [WeightedPlacedTensor.weightedValue_mul F (pair_plain_ne s hu) (by exact hτ), WeightedPlacedTensor.value_shift_eq F _ hτ] at cut

theorem rv_convex_places_weights (a : WeightedPlacedTensor) (h : a.T ≠ 0) (y y' : a.V → E2) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (a.at_ ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).rv F ≤
      (1 - θ) * (a.at_ y w c).rv F + θ * (a.at_ y' w' c').rv F := by
  have key := WeightedPlacedTensor.ex_convex F a y y' w w' c c' hθ one_pos
  rw [ex_eq F (by exact h), ex_eq F (by exact h), ex_eq F (by exact h), ← Real.exp_mul, ← Real.exp_mul,
    ← Real.exp_add, Real.exp_le_exp] at key
  simpa only [div_one, mul_comm] using key

theorem value_pair_jointly_convex {τ u : End A} (h : (pair 0 τ u).T ≠ 0) (s s' a a' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (pair ((1 - θ) * s + θ * s') τ (u.scale ((1 - θ) * a + θ * a'))).rv F ≤
      (1 - θ) * (pair s τ (u.scale a)).rv F + θ * (pair s' τ (u.scale a')).rv F := by
  refine le_of_eq_of_le ?_ (rv_convex_places_weights F (pair 0 τ u) h (pair s τ (u.scale a)).y (pair s' τ (u.scale a')).y
    (pair s τ (u.scale a)).wt (pair s' τ (u.scale a')).wt (pair s τ (u.scale a)).w0 (pair s' τ (u.scale a')).w0 hθ)
  congr 1
  simp only [pair, link, WeightedPlacedTensor.up, WeightedPlacedTensor.at_, End.scale]
  congr 1
  · funext v
    cases v with
    | inl l =>
      change _ = (1 - θ) • (τ.d l + !₂[0, s]) + θ • (τ.d l + !₂[0, s'])
      ext i
      fin_cases i <;> simp <;> ring
    | inr l =>
      change _ = (1 - θ) • a • u.d l + θ • a' • u.d l
      simp [add_smul, smul_smul]
  · funext v x
    cases v with
    | inl l =>
      change τ.wt l x = (1 - θ) * τ.wt l x + θ * τ.wt l x
      ring
    | inr l =>
      change _ * u.wt l x = (1 - θ) * (a * u.wt l x) + θ * (a' * u.wt l x)
      ring
  · ring

end AbcFoundations.Tiling.StepTarget
