import DiscreteHodgeExpanders.Dimension

/-!
# Hodge-Helmholtz decomposition for a two-step rational complex

`D0 : C⁰ → C¹` and `D1 : C¹ → C²` are arbitrary rational matrices with
`D1 D0 = 0`. Every statement here holds in that generality; the simplicial case
is an instance.
-/

namespace DiscreteHodgeExpanders

/-- Composable coboundary matrices with vanishing composite. -/
structure Cochain (n m p : Nat) where
  D0 : Mat m n
  D1 : Mat p m
  exact0 : ∀ f : Vec n, mv D1 (mv D0 f) = 0

namespace Cochain

variable {n m p : Nat} (K : Cochain n m p)

/-- Gradient. -/
def grad (f : Vec n) : Vec m := mv K.D0 f
/-- Curl. -/
def curl (w : Vec m) : Vec p := mv K.D1 w
/-- Adjoint of the gradient (the negative divergence). -/
def gradT (w : Vec m) : Vec n := mv (tr K.D0) w
/-- Adjoint of the curl. -/
def curlT (g : Vec p) : Vec m := mv (tr K.D1) g

/-- Hodge Laplacian on 0-cochains, as a matrix. -/
def L0 : Mat n n := mm (tr K.D0) K.D0
/-- Hodge Laplacian on 1-cochains, as a matrix. -/
def L1 : Mat m m := madd (mm K.D0 (tr K.D0)) (mm (tr K.D1) K.D1)
/-- Hodge Laplacian on 2-cochains (top degree), as a matrix. -/
def L2 : Mat p p := mm K.D1 (tr K.D1)

theorem L0_apply (f : Vec n) : mv K.L0 f = K.gradT (K.grad f) := mv_mm _ _ _

theorem L1_apply (w : Vec m) : mv K.L1 w = K.grad (K.gradT w) + K.curlT (K.curl w) := by
  unfold L1; rw [mv_madd, mv_mm, mv_mm]; rfl

theorem L2_apply (g : Vec p) : mv K.L2 g = K.curl (K.curlT g) := mv_mm _ _ _

theorem grad_adjoint (f : Vec n) (w : Vec m) : ip (K.grad f) w = ip f (K.gradT w) := ip_mv _ _ _

theorem curl_adjoint (w : Vec m) (g : Vec p) : ip (K.curl w) g = ip w (K.curlT g) := ip_mv _ _ _

/-- The curl of a gradient vanishes. -/
theorem curl_grad (f : Vec n) : K.curl (K.grad f) = 0 := K.exact0 f

/-- The divergence of a co-curl vanishes. -/
theorem gradT_curlT (g : Vec p) : K.gradT (K.curlT g) = 0 := by
  apply eq_zero_of_ip_self
  rw [← grad_adjoint, ← curl_adjoint, curl_grad, ip_zero_left]

theorem symm_L0 : Symm K.L0 := fun i j => fsum_congr (fun k => by simp only [tr]; grind)

theorem symm_L1 : Symm K.L1 := fun i j => by
  simp only [L1, madd, mm, tr]
  rw [fsum_congr (g := fun k => K.D0 j k * K.D0 i k) (fun k => by grind),
    fsum_congr (g := fun k => K.D1 k j * K.D1 k i) (fun k => by grind)]

theorem symm_L2 : Symm K.L2 := fun i j => fsum_congr (fun k => by simp only [tr]; grind)

/-- Energy identity in degree 0. -/
theorem L0_energy (f : Vec n) : ip f (mv K.L0 f) = ip (K.grad f) (K.grad f) := by
  rw [L0_apply, ← grad_adjoint]

/-- Energy identity in degree 1. -/
theorem L1_energy (w : Vec m) :
    ip w (mv K.L1 w) = ip (K.gradT w) (K.gradT w) + ip (K.curl w) (K.curl w) := by
  rw [L1_apply, ip_add_right, ← curl_adjoint, ip_comm w, grad_adjoint]

/-- Energy identity in degree 2. -/
theorem L2_energy (g : Vec p) : ip g (mv K.L2 g) = ip (K.curlT g) (K.curlT g) := by
  rw [L2_apply, ip_comm, curl_adjoint]

theorem psd_L0 : PSD K.L0 := fun f => by rw [L0_energy]; exact ip_self_nonneg _

theorem psd_L1 : PSD K.L1 := fun w => by
  rw [L1_energy]
  have h1 := ip_self_nonneg (K.gradT w)
  have h2 := ip_self_nonneg (K.curl w)
  grind

theorem psd_L2 : PSD K.L2 := fun g => by rw [L2_energy]; exact ip_self_nonneg _

/-- Harmonic 1-cochains are exactly the divergence-free and curl-free ones. -/
theorem harmonic_iff (w : Vec m) : mv K.L1 w = 0 ↔ K.gradT w = 0 ∧ K.curl w = 0 := by
  constructor
  · intro h
    have e := K.L1_energy w
    rw [h, ip_zero_right] at e
    have h1 := ip_self_nonneg (K.gradT w)
    have h2 := ip_self_nonneg (K.curl w)
    exact ⟨eq_zero_of_ip_self (by grind), eq_zero_of_ip_self (by grind)⟩
  · rintro ⟨h1, h2⟩
    rw [L1_apply, h1, h2]
    unfold grad curlT
    rw [mv_zero, mv_zero]; funext i; simp only [vadd_apply, vzero_apply]; grind

/-- Harmonic 0-cochains are exactly those with zero gradient. -/
theorem harmonic0_iff (f : Vec n) : mv K.L0 f = 0 ↔ K.grad f = 0 := by
  constructor
  · intro h
    have e := K.L0_energy f
    rw [h, ip_zero_right] at e
    exact eq_zero_of_ip_self e.symm
  · intro h; rw [L0_apply, h]; exact mv_zero _

/-- Gradients are orthogonal to co-curls. -/
theorem grad_perp_curlT (f : Vec n) (g : Vec p) : ip (K.grad f) (K.curlT g) = 0 := by
  rw [grad_adjoint, gradT_curlT, ip_zero_right]

/-- Gradients are orthogonal to harmonic cochains. -/
theorem grad_perp_harmonic (f : Vec n) {h : Vec m} (hh : mv K.L1 h = 0) :
    ip (K.grad f) h = 0 := by
  rw [grad_adjoint, ((K.harmonic_iff h).mp hh).1, ip_zero_right]

/-- Co-curls are orthogonal to harmonic cochains. -/
theorem curlT_perp_harmonic (g : Vec p) {h : Vec m} (hh : mv K.L1 h = 0) :
    ip (K.curlT g) h = 0 := by
  rw [ip_comm, ← curl_adjoint, ((K.harmonic_iff h).mp hh).2, ip_zero_left]

/-- Existence of the Hodge-Helmholtz decomposition for every 1-cochain. -/
theorem hodge_exists (w : Vec m) :
    ∃ (f : Vec n) (g : Vec p) (h : Vec m),
      mv K.L1 h = 0 ∧ w = K.grad f + K.curlT g + h := by
  obtain ⟨f, hf⟩ := least_squares K.D0 w
  obtain ⟨g, hg⟩ := least_squares (tr K.D1) w
  refine ⟨f, g, w - K.grad f - K.curlT g, (K.harmonic_iff _).mpr ⟨?_, ?_⟩, ?_⟩
  · have h1 : K.gradT (w - K.grad f) = 0 := hf
    have h2 := K.gradT_curlT g
    unfold gradT at *
    rw [mv_sub, h1, h2]; funext i; simp only [vsub_apply, vzero_apply]; grind
  · have h1 : K.curl (w - K.curlT g) = 0 := hg
    have h2 := K.curl_grad f
    unfold curl at *
    rw [mv_sub] at h1
    rw [mv_sub, mv_sub, h2]
    funext i
    have := congrFun h1 i
    simp only [vsub_apply, vzero_apply] at this ⊢; grind
  · funext i; simp only [vadd_apply, vsub_apply]; grind

/-- Pythagorean energy identity for a Hodge-Helmholtz decomposition. -/
theorem hodge_pythagoras (f : Vec n) (g : Vec p) {h : Vec m} (hh : mv K.L1 h = 0) :
    ip (K.grad f + K.curlT g + h) (K.grad f + K.curlT g + h)
      = ip (K.grad f) (K.grad f) + ip (K.curlT g) (K.curlT g) + ip h h := by
  have h1 := K.grad_perp_curlT f g
  have h2 := K.grad_perp_harmonic f hh
  have h3 := K.curlT_perp_harmonic g hh
  simp only [ip_add_left, ip_add_right, ip_comm (K.curlT g) (K.grad f), ip_comm h, h1, h2, h3]
  grind

/-- The three components are uniquely determined by the cochain. -/
theorem hodge_unique {f f' : Vec n} {g g' : Vec p} {h h' : Vec m}
    (hh : mv K.L1 h = 0) (hh' : mv K.L1 h' = 0)
    (e : K.grad f + K.curlT g + h = K.grad f' + K.curlT g' + h') :
    K.grad f = K.grad f' ∧ K.curlT g = K.curlT g' ∧ h = h' := by
  have hd : mv K.L1 (h - h') = 0 := by
    rw [mv_sub, hh, hh']; funext i; simp only [vsub_apply, vzero_apply]; grind
  have hp := K.hodge_pythagoras (f - f') (g - g') hd
  have g1 : K.grad (f - f') = K.grad f - K.grad f' := mv_sub _ _ _
  have g2 : K.curlT (g - g') = K.curlT g - K.curlT g' := mv_sub _ _ _
  have hz : K.grad (f - f') + K.curlT (g - g') + (h - h') = 0 := by
    rw [g1, g2]; funext i
    have := congrFun e i
    simp only [vadd_apply, vsub_apply, vzero_apply] at this ⊢; grind
  rw [hz, ip_zero_left] at hp
  have a1 := ip_self_nonneg (K.grad (f - f'))
  have a2 := ip_self_nonneg (K.curlT (g - g'))
  have a3 := ip_self_nonneg (h - h')
  exact ⟨vec_eq_of_sub (g1 ▸ eq_zero_of_ip_self (by grind)),
    vec_eq_of_sub (g2 ▸ eq_zero_of_ip_self (by grind)),
    vec_eq_of_sub (eq_zero_of_ip_self (by grind))⟩

/-- Every closed 1-cochain differs from exactly one harmonic cochain by a gradient. -/
theorem harmonic_representative (w : Vec m) (hw : K.curl w = 0) :
    ∃ h : Vec m, (mv K.L1 h = 0 ∧ ∃ f, w = K.grad f + h) ∧
      ∀ h', mv K.L1 h' = 0 → (∃ f, w = K.grad f + h') → h' = h := by
  obtain ⟨f, g, h, hh, e⟩ := K.hodge_exists w
  have hc : K.curlT g = 0 := by
    have h1 : K.curl (K.curlT g) = 0 := by
      have h2 := K.curl_grad f
      have h3 := ((K.harmonic_iff h).mp hh).2
      rw [e] at hw
      unfold curl at *
      rw [mv_add, mv_add, h2, h3] at hw
      funext i
      have := congrFun hw i
      simp only [vadd_apply, vzero_apply] at this ⊢; grind
    apply eq_zero_of_ip_self
    rw [← curl_adjoint, h1, ip_zero_left]
  have drop : ∀ a b : Vec m, a + K.curlT (0 : Vec p) + b = a + b := by
    intro a b
    have : K.curlT (0 : Vec p) = 0 := mv_zero _
    rw [this]; funext i; simp only [vadd_apply, vzero_apply]; grind
  have e0 : w = K.grad f + h := by
    rw [e, hc]; funext i; simp only [vadd_apply, vzero_apply]; grind
  refine ⟨h, ⟨hh, f, e0⟩, ?_⟩
  rintro h' hh' ⟨f', e'⟩
  refine (K.hodge_unique (g := 0) (g' := 0) (f := f') (f' := f) hh' hh ?_).2.2
  rw [drop, drop, ← e', ← e0]

/-- The gradient component is the closest gradient. -/
theorem grad_closest (f f' : Vec n) (g : Vec p) {h : Vec m} (hh : mv K.L1 h = 0) :
    ip (K.curlT g + h) (K.curlT g + h)
      ≤ ip (K.grad f + K.curlT g + h - K.grad f') (K.grad f + K.curlT g + h - K.grad f') := by
  have g1 : K.grad (f - f') = K.grad f - K.grad f' := mv_sub _ _ _
  have e : K.grad f + K.curlT g + h - K.grad f' = K.grad (f - f') + K.curlT g + h := by
    rw [g1]; funext i; simp only [vadd_apply, vsub_apply]; grind
  rw [e, hodge_pythagoras K _ _ hh]
  have h1 := K.curlT_perp_harmonic g hh
  have h2 := ip_self_nonneg (K.grad (f - f'))
  simp only [ip_add_left, ip_add_right, ip_comm h, h1]
  grind

end Cochain
end DiscreteHodgeExpanders
