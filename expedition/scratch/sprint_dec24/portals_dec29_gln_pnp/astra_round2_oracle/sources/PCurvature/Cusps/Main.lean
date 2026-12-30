import PCurvature.Cusps.LogarithmicCover
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
namespace PCurvatureTheory.Cusp
open Complex Filter Topology Finset
open scoped Real
variable {P : Finset ℂ} {e : ℕ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

structure Trivial (M : Cochain P 𝔸) (U : Set ℂ) (E F : Chart P → ℂ → 𝔸) : Prop where
  left {i : Chart P} {z} : z ∈ U → z ∈ i.set → DifferentiableAt ℂ (E i) z
  right {i : Chart P} {z} : z ∈ U → z ∈ i.set → DifferentiableAt ℂ (F i) z
  mul_inv {i : Chart P} {z} : z ∈ U → z ∈ i.set → E i z * F i z = 1
  inv_mul {i : Chart P} {z} : z ∈ U → z ∈ i.set → F i z * E i z = 1
  glued {i j : Chart P} {z} : z ∈ U → z ∈ i.set → z ∈ j.set → E i z = M i j * E j z

theorem Trivial.glued_inv {M : Cochain P 𝔸} {U E F} (h : Trivial M U E F) {i j : Chart P} {z} (hz : z ∈ U) (hi : z ∈ i.set) (hj : z ∈ j.set) :
    F i z * M i j = F j z :=
  left_inv_eq_right_inv (by rw [mul_assoc, ← h.glued hz hi hj, h.inv_mul hz hi]) (h.mul_inv hz hj)

theorem mean_pow (he : 0 < e) {x : ℂ} (h : x ^ e = 1) : (e : ℂ)⁻¹ * ∑ b ∈ range e, x ^ b = if x = 1 then 1 else 0 := by
  split_ifs with o
  exacts [by simp [o, he.ne'], by simp [geom_sum_eq o, h]]

def root (e : ℕ) : ℂ := exp (2 * π * I / e)

theorem primitive (he : 0 < e) : IsPrimitiveRoot (root e) e := isPrimitiveRoot_exp e he.ne'
theorem root_pow (he : 0 < e) (a : ℕ) : (root e ^ a) ^ e = 1 := by rw [pow_right_comm, (primitive he).1, one_pow]

def proj (e : ℕ) (g : 𝔸) (a : ℕ) : 𝔸 := (e : ℂ)⁻¹ • ∑ b ∈ range e, (root e ^ a • g) ^ b

def twist (e : ℕ) (g : 𝔸) (u : ℂ) : 𝔸 := ∑ a ∈ range e, exp (u / e) ^ a • proj e g a

@[fun_prop] theorem differentiable_twist (e : ℕ) (g : 𝔸) : Differentiable ℂ (twist e g) := by unfold twist; fun_prop

section
variable (he : 0 < e) {g : 𝔸} (hg : g ^ e = 1)
include he

theorem sum_proj (g : 𝔸) : ∑ a ∈ range e, proj e g a = 1 := calc
  _ = ∑ b ∈ range e, ((e : ℂ)⁻¹ * ∑ a ∈ range e, (root e ^ b) ^ a) • g ^ b := by
    simp only [proj, mul_smul, sum_smul, smul_sum, _root_.smul_pow]
    exact sum_comm.trans (sum_congr rfl fun b _ => sum_congr rfl fun a _ => by rw [pow_right_comm])
  _ = 1 := by
    rw [sum_eq_single_of_mem 0 (mem_range.2 he) fun b m n => by simp [mean_pow he (root_pow he b), (primitive he).pow_ne_one_of_pos_of_lt n (mem_range.1 m)]]
    simp [he.ne']

theorem norm_twist_le {B x : ℝ} {u : ℂ} (h : ∀ b < e, ‖g ^ b‖ ≤ B) (one : 1 ≤ x) (l : ‖exp u‖ ≤ x) : ‖twist e g u‖ ≤ e * (x * B) := by
  refine (norm_sum_le_of_le _ (n := fun _ => x * B) fun a m => ?_).trans (by simp)
  rw [norm_smul]
  gcongr
  · rw [norm_pow]
    obtain s | s := le_total ‖exp (u / e)‖ 1
    · exact (pow_le_one₀ (norm_nonneg _) s).trans one
    · exact (pow_le_pow_right₀ s (mem_range.1 m).le).trans (by rwa [← norm_pow, ← exp_nat_mul, mul_div_cancel₀ _ (mod_cast he.ne')])
  · rw [proj, norm_smul, norm_inv, norm_natCast, inv_mul_le_iff₀ (mod_cast he)]
    refine (norm_sum_le_of_le _ (n := fun _ => B) fun b m => ?_).trans (by simp)
    simpa [_root_.smul_pow, norm_smul, (primitive he).norm'_eq_one he.ne'] using h b (mem_range.1 m)

include hg

theorem mul_proj (a : ℕ) : (root e ^ a • g) * proj e g a = proj e g a := by
  rw [← sub_eq_zero, ← sub_one_mul, proj, mul_smul_comm, mul_geom_sum, _root_.smul_pow, hg, root_pow he]
  simp

theorem proj_mul_proj {a b : ℕ} (ha : a < e) (hb : b < e) : proj e g a * proj e g b = if a = b then proj e g b else 0 := by
  have ne : root e ^ b ≠ 0 := pow_ne_zero _ (exp_ne_zero _)
  have (k : ℕ) : (root e ^ a • g) ^ k * proj e g b = (root e ^ a / root e ^ b) ^ k • proj e g b := by
    conv_lhs => rw [← div_mul_cancel₀ (root e ^ a) ne, mul_smul, _root_.smul_pow, smul_mul_assoc]
    congr 1
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, mul_proj he hg, ih]
  rw [proj, smul_mul_assoc, sum_mul]
  simp only [this]
  rw [← sum_smul, ← mul_smul, mean_pow he (by simp [div_pow, root_pow he])]
  simp [div_eq_one_iff_eq ne, show root e ^ a = root e ^ b ↔ a = b from ⟨(primitive he).pow_inj ha hb, congrArg _⟩]

theorem twist_mul_neg (u) : twist e g u * twist e g (-u) = 1 := by
  rw [twist, twist, sum_mul_sum, ← sum_proj he g]
  refine sum_congr rfl fun a m => ?_
  rw [sum_congr rfl fun b n => by rw [smul_mul_smul_comm, proj_mul_proj he hg (mem_range.1 m) (mem_range.1 n)]]
  simp [mem_range.1 m, neg_div, exp_neg]

theorem mul_twist (u) : g * twist e g (u + 2 * π * I) = twist e g u := by
  rw [twist, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [add_div, exp_add, mul_pow, mul_smul_comm, mul_smul, ← smul_mul_assoc _ g, ← root, mul_proj he hg]

end

def deligne (e : ℕ) (M : Cochain P 𝔸) (c : Option P) (i : Chart P) (z : ℂ) : 𝔸 := frame M c i (log (coord c z)) * twist e (mono M c) (log (coord c z))

def codeligne (e : ℕ) (M : Cochain P 𝔸) (c : Option P) (i : Chart P) (z : ℂ) : 𝔸 := twist e (mono M c) (-log (coord c z)) * coframe M c i (log (coord c z))

theorem trivial_deligne (he : 0 < e) {M : Cochain P 𝔸} (hM : IsRep e M) (c : Option P) : Trivial M (disc c (radius P)) (deligne e M c) (codeligne e M c) := by
  have h := hM.toIsCocycle
  have t := twist_mul_neg he (mono_pow hM c)
  have mem {i : Chart P} {z} (hz : z ∈ disc c (radius P)) (hi : z ∈ i.set) : cover c (log (coord c z)) ∈ i.set := by rwa [cover_log hz.1]
  have right {i : Chart P} {z} (hz : z ∈ disc c (radius P)) (hi : z ∈ i.set) : deligne e M c i z * codeligne e M c i z = 1 := by
    rw [deligne, codeligne, mul_assoc, ← mul_assoc (twist ..), t, one_mul, frame_mul_coframe h (log_mem_half hz) (mem hz hi)]
  have left {i : Chart P} {z} (hz : z ∈ disc c (radius P)) (hi : z ∈ i.set) (u) :
      twist e (mono M c) (-u) * coframe M c i (log (coord c z)) * (frame M c i (log (coord c z)) * twist e (mono M c) u) = 1 := by
    rw [mul_assoc, ← mul_assoc (coframe ..), coframe_mul_frame h (log_mem_half hz) (mem hz hi)]
    simpa using t (-u)
  have holo {i : Chart P} {z} (hz : z ∈ disc c (radius P)) (hi : z ∈ i.set) :
      DifferentiableAt ℂ (deligne e M c i) z ∧ DifferentiableAt ℂ (codeligne e M c i) z := by
    obtain ⟨l, d, lim, eq⟩ := exists_log hz.1
    have : deligne e M c i =ᶠ[𝓝 z] fun w => frame M c i (log (coord c z)) * twist e (mono M c) (l w) := by
      filter_upwards [eq, lim.eventually (eventually_frame h (log_mem_half hz) (mem hz hi))] with w a b
      rw [← b, deligne, a]
      exact apply_log_exp (f := fun u => frame M c i u * twist e (mono M c) u) (fun u => by simp only [frame_add h, mul_assoc (frame ..), mul_twist he (mono_pow hM c)]) _
    refine ⟨.congr_of_eventuallyEq (by fun_prop) this,
      .congr_of_eventuallyEq (f := fun w => twist e (mono M c) (-l w) * coframe M c i (log (coord c z))) (by fun_prop) ?_⟩
    filter_upwards [this, (isOpen_disc c _).mem_nhds hz, Chart.mem_nhds hi] with w a b m
    exact (left_inv_eq_right_inv (left hz hi _) (a ▸ right b m)).symm
  refine ⟨fun hz hi => (holo hz hi).1, fun hz hi => (holo hz hi).2, right, fun hz hi => left hz hi _, fun hz hi hj => ?_⟩
  rw [deligne, frame_glued h (log_mem_half hz) (mem hz hi) (mem hz hj), mul_assoc, deligne]

theorem length_word_log {c : Option P} {i x} : (word c i (log x)).length ≤ 5 := length_word (n := 4) ((abs_arg_le_pi x).trans Real.pi_le_four |>.trans_eq' (by rw [log_im]))

theorem exists_trivial (P : Finset ℂ) (he : 0 < e) : ∃ C : ℕ, ∀ (𝔸 : Type) [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] (M : Cochain P 𝔸) (n : ℕ),
    IsRep e M → (∀ i j, ‖M i j‖ ≤ 2 ^ n) → 0 < n → ∀ c : Option P, ∃ E F, Trivial M (disc c (radius P)) E F ∧
      ∀ i, ∀ z ∈ disc c (radius P), ‖E i z‖ ≤ 2 ^ (C * n) ∧ ‖F i z‖ ≤ 2 ^ (C * n) * pole P z := by
  refine ⟨6 + 6 * e, fun 𝔸 _ _ M n hM le hn c => ⟨_, _, trivial_deligne he hM c, fun i z hz => ?_⟩⟩
  rw [pow_mul']
  have two : (2 : ℝ) ≤ 2 ^ n := le_self_pow₀ one_le_two hn.ne'
  generalize (2 : ℝ) ^ n = Λ at *
  have one := one_le_two.trans two
  have h₁ : ‖(1 : 𝔸)‖ ≤ Λ := hM.refl i ▸ le i i
  have hol {γ k} := norm_holonomy_le (γ := γ) (n := k) le h₁ one
  have pow (b : ℕ) : ‖mono M c ^ b‖ ≤ Λ ^ (1 + 5 * b) := by
    induction b with
    | zero => simpa
    | succ b ih => rw [pow_succ]; exact (norm_mul_le_of_le ih (hol (k := 5) (by simp))).trans_eq (by ring)
  have tw {x u} (a : 1 ≤ x) (b : ‖exp u‖ ≤ x) : ‖twist e (mono M c) u‖ ≤ Λ ^ e * (x * Λ ^ (5 * e)) := by
    refine (norm_twist_le he (B := Λ ^ (5 * e)) (fun b l => (pow b).trans (pow_le_pow_right₀ one (by omega))) a b).trans ?_
    gcongr
    exact le_trans (mod_cast e.lt_two_pow_self.le) (pow_le_pow_left₀ two_pos.le two e)
  constructor
  · exact (norm_mul_le_of_le (hol (k := 6) (Nat.lt_succ_of_le length_word_log))
      (tw le_rfl (by rw [exp_log hz.1]; exact (hz.2.trans (radius_lt_one P)).le))).trans_eq (by ring)
  · exact (norm_mul_le_of_le (tw (one_le_pole P z) (by rw [exp_neg, exp_log hz.1, norm_inv]; exact inv_coord_le_pole c z))
      (hol (k := 6) (Nat.lt_succ_of_le (length_back.trans_le length_word_log)))).trans_eq (by ring)

end PCurvatureTheory.Cusp
