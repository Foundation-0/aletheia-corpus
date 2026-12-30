import PCurvature.RiemannHilbert.FuchsCriterion
import PCurvature.Germs.Main

namespace PCurvatureTheory.Riemann
open Matrix Polynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q : Finset ℂ} {S : Sys ℂ ι} {M : Cochain P (Matrix ι ι ℂ)}
  {Y : Chart P → ℂ → Matrix ι ι ℂ} {f g : Chart P → ℂ → ι → ℂ} {e k l : ℕ}

def forget (sub : P ⊆ Q) (i : Chart Q) : Chart P := fun s => i ⟨s, sub s.2⟩

theorem mem_forget (sub : P ⊆ Q) {i : Chart Q} {z} (h : z ∈ i.set) : z ∈ (forget sub i).set := fun s => h ⟨s, sub s.2⟩

theorem cocycle_forget (h : IsCocycle M) (sub : P ⊆ Q) : IsCocycle fun i j => M (forget sub i) (forget sub j) :=
  ⟨fun _ => h.refl _, fun a b c => h.trans (mem_forget sub a) (mem_forget sub b) (mem_forget sub c)⟩

theorem frames_forget (h : S.Frames M Y) (sub : P ⊆ Q) : S.Frames (fun i j => M (forget sub i) (forget sub j)) fun i => Y (forget sub i) :=
  ⟨cocycle_forget h.1 sub, fun z hz => h.regular z (hz <| sub ·), fun _ z hz => h.unit _ z (mem_forget sub hz),
    fun _ z hz => h.deriv _ z (mem_forget sub hz), fun a _ _ _ hi hj => h.glued a (mem_forget sub hi) (mem_forget sub hj)⟩

theorem exists_rows (h₀ : 0 ∉ P) (hM : IsRep e M) (he : 0 < e) : ∃ (k : ℕ) (Y : Chart P → ℂ → Matrix ι ι ℂ), Y (.at P 0) 0 = 1 ∧
    ∀ a, IsSection M (fun i z => (Y i z a : ι → ℂ)) ∧ AtMost (fun i z => (Y i z a : ι → ℂ)) (far · ^ k) := by
  obtain ⟨C, h⟩ := Germ.exists_frame h₀ he ι
  obtain ⟨n, pos, size⟩ := exists_size M
  obtain ⟨G, -, -, one, h, -⟩ := h M n hM size pos
  choose f sec le eq using h
  exact ⟨C * n, fun i z => of (f · i z), transpose_eq_one.1 (one ▸ Matrix.ext fun a b => by simp [eq]), fun a => ⟨sec a, le a⟩⟩

theorem exists_pairing (hf : IsSection M f ∧ AtMost f (far · ^ k)) (hg : IsSection (fun i j => (M j i)ᵀ) g ∧ AtMost g (far · ^ l)) (n : ℕ) :
    ∃ p : ℂ[X], ∀ i : Chart P, ∀ z ∈ i.set,
      (punctures P).eval z ^ (k + n + l) * (fun a => (n.factorial : ℂ)⁻¹ * iteratedDeriv n (f i · a) z) ⬝ᵥ g i z = p.eval z := by
  obtain ⟨C, hC⟩ := exists_punctures_mul_pole_le P
  have sec : IsSection M fun i z a => (n.factorial : ℂ)⁻¹ * iteratedDeriv n (f i · a) z :=
    (Germ.isSection_iteratedDeriv hf.1 n).smul fun _ _ => differentiableAt_const _
  have le (z) (hz : z ∉ P) (a) := Germ.cauchy_pole (k := k) hz (differentiableOn_pi.1 (hf.1.holo _) a) zero_le_one
    (fun w m => ((norm_le_pi_norm _ a).trans (hf.2 _ w m)).trans (by simpa using pow_le_pow_left₀ (far_pos w).le (far_le_pole P w) k)) n
  let F (i z) := (punctures P).eval z ^ (k + n + l) * (fun a => (n.factorial : ℂ)⁻¹ * iteratedDeriv n (f i · a) z) ⬝ᵥ g i z
  have same (i : Chart P) (z) (m : z ∈ i.set) : F (.at P z) z = F i z := by
    have m' := Chart.mem_at (Chart.notMem m)
    refine congrArg (_ * ·) ?_
    rw [hg.1.glued m' m, smul_eq_mulVec, dotProduct_mulVec, vecMul_transpose]
    exact congrArg (· ⬝ᵥ _) (sec.glued m m').symm
  refine (Germ.liouville (P := P) (f := fun z => F (.at P z) z) (c := Fintype.card ι * (2 ^ (P.card + 1)) ^ (k + n)) (k := C * (k + n + l))
    (fun z hz => ?_) fun z hz => ?_).imp fun p h i z m => (same i z m).symm.trans (h.2.2 z (Chart.notMem m))
  · have m := Chart.mem_at hz
    exact .congr_of_eventuallyEq (((punctures P).differentiableAt.pow _).mul (.fun_sum fun a _ =>
      ((Germ.analyticAt_apply sec m a).mul (Germ.analyticAt_apply hg.1 m a)).differentiableAt)) (Filter.eventually_of_mem (Chart.mem_nhds m) (same _))
  · have := pole_pos P z
    refine (norm_mul_le_of_le le_rfl (norm_sum_le_of_le _ fun a _ => norm_mul_le_of_le (le z hz a)
      (((norm_le_pi_norm _ a).trans (hg.2 _ z (Chart.mem_at hz))).trans (pow_le_pow_left₀ (far_pos z).le (far_le_pole P z) l)))).trans ?_
    grw [pow_mul, ← hC z hz]
    exact le_of_eq (by simp; ring)

theorem exists_system (h₀ : 0 ∉ P) (hM : IsRep e M) (he : 0 < e) : ∃ (S : Sys ℂ ι) (Q : Finset ℂ) (sub : P ⊆ Q) (Y : _) (k : ℕ), 0 ∉ Q ∧
    S.Frames (fun i j => M (forget sub i) (forget sub j)) Y ∧ ∀ a, AtMost (fun i z => (Y i z a : ι → ℂ)) (pole Q · ^ k) := by
  obtain ⟨k, Y, Y₀, hY⟩ := exists_rows h₀ hM he
  obtain ⟨l, Z, Z₀, hZ⟩ := exists_rows h₀ hM.dual he
  let W (i z) := (punctures P).eval z ^ (k + l) • (Z i z)ᵀ
  let D (i z) : Matrix ι ι ℂ := of fun a b => deriv (Y i · a b) z
  obtain ⟨B, N, h⟩ : ∃ B N : Matrix ι ι ℂ[X], ∀ i : Chart P, ∀ z ∈ i.set,
      (evalRingHom z).mapMatrix B = Y i z * W i z ∧ (evalRingHom z).mapMatrix N = (punctures P).eval z • D i z * W i z := by
    choose p h using fun n a b => exists_pairing (hY a) (hZ b) n
    refine ⟨of (p 0), of (p 1), fun i z m => ⟨?_, ?_⟩⟩ <;> ext a b <;>
      simp [← h _ a b i z m, W, D, mul_apply, dotProduct, Finset.mul_sum] <;> exact Finset.sum_congr rfl fun _ _ => by ring
  have det (i : Chart P) (z) (m : z ∈ i.set) : B.det.eval z = (Y i z).det * (W i z).det := by rw [← det_mul, ← (h i z m).1, ← RingHom.map_det]; rfl
  have q₀ : (punctures P * B.det).eval 0 ≠ 0 := by simp [det _ 0 (Chart.mem_at h₀), W, Y₀, Z₀, eval_punctures_eq_zero, h₀]
  obtain ⟨Q, hQ⟩ := (finite_setOfPred_isRoot (p := punctures P * B.det) fun z => q₀ (by rw [z, eval_zero])).exists_finset
  have sub : P ⊆ Q := fun z m => (hQ z).2 (by simp [eval_punctures_eq_zero, m])
  have ne {z} (m : z ∉ Q) : (punctures P * B.det).eval z ≠ 0 := (hQ z).not.1 m
  refine ⟨⟨punctures P * B.det, N * B.adjugate, coeff_zero_eq_eval_zero (R := ℂ) _ ▸ q₀.isUnit⟩, Q, sub, fun i => Y (forget sub i), k, (hQ 0).not.2 q₀,
    ⟨cocycle_forget hM.1 sub, fun z m => (ne m).isUnit, fun i z m => ?_, fun i z m a b => ?_,
      fun a _ _ _ hi hj => (hY a).1.glued (mem_forget sub hi) (mem_forget sub hj)⟩,
    fun a i z m => ((hY a).2 _ z (mem_forget sub m)).trans (pow_le_pow_left₀ (far_pos z).le (far_le_pole Q z) k)⟩
  · exact (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun zero => ne (Chart.notMem m) (by simp [det _ z (mem_forget sub m), zero]))
  · have q := ne (Chart.notMem m)
    replace m := mem_forget sub m
    generalize forget sub i = i at m
    have : (N * B.adjugate).map (eval z) * Y i z = (punctures P * B.det).eval z • D i z := by
      change (evalRingHom z).mapMatrix _ * _ = _
      rw [map_mul, RingHom.map_adjugate, (h i z m).1, (h i z m).2, adjugate_mul_distrib, eval_mul, det i z m]
      simp only [Matrix.mul_assoc, adjugate_mul]
      simp [← Matrix.mul_assoc (W i z), mul_adjugate, smul_smul, mul_comm, mul_left_comm]
    refine (Germ.analyticAt_apply (hY a).1 m b).differentiableAt.hasDerivAt.congr_deriv ?_
    simp only [Algebra.algebraMap_self_apply, this, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ q]
    rfl

end PCurvatureTheory.Riemann
