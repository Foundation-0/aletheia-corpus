import PCurvature.Monodromy.Periods.CousinProblem
import PCurvature.Monodromy.Periods.Forms
import PCurvature.Germs.Liouville
import PCurvature.Germs.CauchyDerivatives
import PCurvature.TameSystems.Main

noncomputable section
namespace PCurvatureTheory.Monodromy.Periods
open Matrix Polynomial Metric Topology Filter
open scoped Matrix.Norms.Operator
variable {r : Type} [Fintype r] {P : Finset ℂ} {f : ℂ → ℂ} {s t : Set ℂ} {i : Chart P} {F G : ℂ → Matrix r r ℂ}

def core (i : Chart P) : Set ℂ := {z | z ∉ P ∧ .at P z = i}

theorem core_subset : core i ⊆ i.set := fun _ h => h.2 ▸ Chart.mem_at h.1

theorem moderate_deriv (hd : DifferentiableOn ℂ f i.set) (hf : f ∈ moderate P i.set) : deriv f ∈ moderate P (core i) := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨l, hl⟩ := exists_le_pole P (3 * (2 ^ (P.card + 1)) ^ k)
  refine ⟨l + (k + 1), ?_⟩
  rintro z ⟨hz, rfl⟩
  have p := pole_pos P z
  have p' := inv_pos.2 p
  have sub : closedBall z ((pole P z)⁻¹ / 3) ⊆ (Chart.at P z).set := fun w hw => Chart.mem_at_of_lt fun s hs => by
    have := inv_le_of_inv_le₀ (norm_sub_pos_iff.2 fun e : z = s => hz (e ▸ hs)) (Periods.inv_le_pole hs z)
    linarith [mem_closedBall_iff_norm.1 hw]
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := (2 ^ (P.card + 1) * pole P z) ^ k) (by positivity)
    (hd.diffContOnCl_ball sub) fun w hw => (hk w (sub (sphere_subset_closedBall hw))).trans <| pow_le_pow_left₀ (pole_pos P w).le
      (Germ.pole_le_of_near hz (by linarith [mem_sphere_iff_norm.1 hw])) k).trans ?_
  grw [pow_add _ l, ← hl z, mul_pow]
  exact le_of_eq (by field_simp; ring)

theorem exists_rational (hd : ∀ z ∉ P, DifferentiableAt ℂ f z) (hf : f ∈ moderate P (↑P)ᶜ) {q : ℂ[X]} (hq : ∀ z ∈ P, q.eval z = 0) :
    ∀ᶠ m : ℕ in atTop, ∃ p : ℂ[X], ∀ z ∉ P, p.eval z = q.eval z ^ (m + 1) * f z := by
  obtain ⟨k, n, le⟩ := exists_le_far hf
  obtain ⟨p, -, -, hp⟩ := Germ.liouville (P := P) (c := 1) (k := n) (fun z hz => ((punctures P).differentiableAt.fun_pow k).fun_mul (hd z hz))
    (by simpa using le)
  obtain ⟨c, hc⟩ : punctures P ∣ q := Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C Function.injective_id).set_pairwise _)
    fun z hz => dvd_iff_isRoot.2 (hq z hz)
  filter_upwards [eventually_ge_atTop k] with m hm
  obtain ⟨d, rfl⟩ := exists_add_of_le hm
  exact ⟨q ^ (d + 1) * c ^ k * p, fun z hz => by simp [← hp z hz, hc]; ring⟩

def Moderate (P : Finset ℂ) (s : Set ℂ) (F : ℂ → Matrix r r ℂ) : Prop := ∀ a b, (F · a b) ∈ moderate P s

omit [Fintype r] in
theorem Moderate.mono (h : Moderate P t F) (sub : s ⊆ t) : Moderate P s F := fun a b => moderate_mono (h a b) sub

theorem Moderate.mul (h : Moderate P s F) (g : Moderate P s G) : Moderate P s fun z => F z * G z :=
  fun a b => moderate_sum (g := fun c z => F z a c * G z c b) fun c => mul_mem (h a c) (g c b)

theorem Moderate.deriv (h : Moderate P i.set F) (d : ∀ z ∈ i.set, HasDerivAt F (G z) z) : Moderate P (core i) G := fun a b =>
  moderate_of_le (moderate_deriv (fun z hz => (hasDerivAt_iff.1 (d z hz) a b).differentiableAt.differentiableWithinAt) (h a b)) le_rfl 1
    fun z hz => by simp [(hasDerivAt_iff.1 (d z (core_subset hz)) a b).deriv]

variable [DecidableEq r] {S : Sys ℂ r} {M v : Cochain P (Matrix r r ℂ)} {Y : Chart P → ℂ → Matrix r r ℂ}

theorem exists_deformedStability (h : S.Frames M Y) (m₁ : ∀ i : Chart P, Moderate P i.set (Y i)) (m₂ : ∀ i : Chart P, Moderate P i.set fun z => (Y i z)⁻¹)
    (hv : IsTangent M v) : ∃ Z : Chart P → ℂ → Matrix r r ℂ, (∀ i : Chart P, DifferentiableOn ℂ (Z i) i.set) ∧
      (∀ i : Chart P, Moderate P i.set (Z i)) ∧ ∀ ⦃i j : Chart P⦄ ⦃z⦄, z ∈ i.set → z ∈ j.set → Z i z = Z j z * (M i j)ᵀ + Y j z * (v i j)ᵀ := by
  let W i j z := Y j z * (v i j)ᵀ * (Y i z)⁻¹
  have e {i : Chart P} {z} (hi : z ∈ i.set) (j) : W i j z * Y i z = Y j z * (v i j)ᵀ := nonsing_inv_mul_cancel_right _ _ (isUnit_det h hi)
  have c ⦃i j k : Chart P⦄ ⦃z⦄ (hi : z ∈ i.set) (hj : z ∈ j.set) (hk : z ∈ k.set) : W i k z = W j k z + W i j z := by
    refine (h.unit i z hi).mul_right_cancel ?_
    rw [add_mul, e hi, e hi, frame_eq h hi hj, ← mul_assoc, e hj, frame_eq h hj hk, ← hv hi hj hk]
    simp only [transpose_add, transpose_mul]; noncomm_ring
  choose G dG mG gG using fun a b => cousin (W := fun i j z => W i j z a b)
    (fun i j z hz => (hasDerivAt_iff.1 (((hasDerivAt_frame h hz.2).mul_const (v i j)ᵀ).mul (hasDerivAt_inv h hz.1)) a b).differentiableAt.differentiableWithinAt)
    (fun i j => (((m₁ j).mono Set.inter_subset_right).mul (G := fun _ => (v i j)ᵀ) fun a b => (moderate P _).algebraMap_mem (v i j b a)).mul
      ((m₂ i).mono Set.inter_subset_left) a b) fun i j k z hi hj hk => congrFun₂ (c hi hj hk) a b
  let H i z : Matrix r r ℂ := .of fun a b => G a b i z
  refine ⟨fun i z => H i z * Y i z, fun i z hz => ?_, fun i => .mul (fun a b => mG a b i) (m₁ i), fun i j z hi hj => ?_⟩
  · have : HasDerivAt (H i) (.of fun a b => deriv (G a b i) z) z := hasDerivAt_iff.2 fun a b => (dG a b i z hz).hasDerivAt
    exact (this.mul (hasDerivAt_frame h hz)).differentiableAt.differentiableWithinAt
  · have : H i z = H j z + W i j z := Matrix.ext fun a b => gG a b hi hj
    dsimp only
    rw [this, add_mul, e hi, frame_eq h hi hj, mul_assoc]

theorem exists_form (h : S.Frames M Y) (tame : S.Tame) (hP : ∀ z ∈ P, S.q.eval z = 0) (hv : IsTangent M v) :
    ∃ m B, (form (S.q ^ (m + 1)) B, v) ∈ periods S M Y := by
  obtain ⟨k, hk⟩ := h.moderate tame
  have m₁ (i : Chart P) : Moderate P i.set (Y i) := fun a b => ⟨k, (hk a b).1 i⟩
  have m₂ (i : Chart P) : Moderate P i.set fun z => (Y i z)⁻¹ := fun a b => ⟨k, (hk a b).2 i⟩
  obtain ⟨Z, dZ, mZ, gZ⟩ := exists_deformedStability h m₁ m₂ hv
  have (i : Chart P) : ∃ D D' : ℂ → Matrix r r ℂ, ∀ z ∈ i.set, HasDerivAt (Z i) (D z) z ∧ HasDerivAt D (D' z) z :=
    ⟨_, _, fun z hz => ⟨(dZ i).hasDerivAt (Chart.mem_nhds hz), ((dZ i).deriv i.isOpen).hasDerivAt (Chart.mem_nhds hz)⟩⟩
  choose D D' hD hD' using this
  let w i z := (D i z - form S.q S.A z * Z i z) * (Y i z)⁻¹
  have e {i : Chart P} {z} (hi : z ∈ i.set) : w i z * Y i z = D i z - form S.q S.A z * Z i z := nonsing_inv_mul_cancel_right _ _ (isUnit_det h hi)
  have glue {i j : Chart P} {z} (hi : z ∈ i.set) (hj : z ∈ j.set) : w i z = w j z := by
    have : D i z = D j z * (M i j)ᵀ + form S.q S.A z * Y j z * (v i j)ᵀ :=
      (hD i z hi).unique ((((hD j z hj).mul_const (M i j)ᵀ).add ((hasDerivAt_frame h hj).mul_const (v i j)ᵀ)).congr_of_eventuallyEq
        (mem_of_superset (inter_mem (Chart.mem_nhds hi) (Chart.mem_nhds hj)) fun _ m => gZ m.1 m.2))
    refine (h.unit i z hi).mul_right_cancel ?_
    rw [e hi, frame_eq h hi hj, ← mul_assoc, e hj, this, gZ hi hj]; noncomm_ring
  have mw (i : Chart P) : Moderate P (core i) (w i) := by
    have ma : Moderate P (core i) (form S.q S.A) := fun a b =>
      moderate_of_le (((m₁ i).deriv fun z => hasDerivAt_frame h).mul ((m₂ i).mono core_subset) a b) le_rfl 1 fun z hz => by
        simp [mul_nonsing_inv_cancel_right _ _ (isUnit_det h (core_subset hz))]
    exact .mul (fun a b => sub_mem ((mZ i).deriv (hD i) a b) (ma.mul ((mZ i).mono core_subset) a b)) ((m₂ i).mono core_subset)
  have dw {i : Chart P} {z} (hz : z ∈ i.set) (a b) : DifferentiableAt ℂ (w i · a b) z :=
    (hasDerivAt_iff.1 (((hD' i z hz).sub ((((S.q.hasDerivAt z).inv (eval_ne_zero h hz)).smul (hasDerivAt_eval S.A z)).mul (hD i z hz))).mul
      (hasDerivAt_inv h hz)) a b).differentiableAt
  obtain ⟨m, hm⟩ := (eventually_all.2 fun a => eventually_all.2 fun b => exists_rational (f := fun z => w (.at P z) z a b)
    (fun z hz => (dw (Chart.mem_at hz) a b).congr_of_eventuallyEq <| mem_of_superset (Chart.mem_nhds (Chart.mem_at hz)) fun x hx =>
      congrFun₂ (glue (Chart.mem_at (Chart.notMem hx)) hx) a b)
    (moderate_of_cover (fun i => mw i a b) fun z hz => ⟨_, ⟨hz, rfl⟩, rfl⟩) hP).exists
  choose B hB using hm
  refine ⟨m, .of B, Z, fun i z hz => (hD i z hz).congr_deriv ?_, gZ⟩
  have : form (S.q ^ (m + 1)) (.of B) z = w i z := by
    ext a b
    simp [form_apply, hB a b z (Chart.notMem hz), eval_ne_zero h hz, glue (Chart.mem_at (Chart.notMem hz)) hz]
  dsimp only
  rw [this, e hz]; abel

end PCurvatureTheory.Monodromy.Periods
