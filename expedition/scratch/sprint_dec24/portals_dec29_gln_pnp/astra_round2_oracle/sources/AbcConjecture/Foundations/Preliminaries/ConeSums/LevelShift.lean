module

public import AbcConjecture.Foundations.Preliminaries.ConeSums.FourPointSums
public import AbcConjecture.Foundations.Preliminaries.ConeSums.FiniteSums

@[expose] public section

open scoped NNReal
noncomputable section
namespace AbcFoundations.HCone
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X] {n n' x y z : X} {𝒦 : Set X}

theorem Par.shift_box (h : n ⊞₂ n' = 0) (hx : Par n n' x) (hy : Par n n' y) (a b : ℝ≥0) :
    (x ⊞₂ a • n) ⊞₂ (y ⊞₂ b • n) = (x ⊞₂ y) ⊞₂ (a + b) • n := by
  rw [Par.box_box_comm (opp_smul h a) (opp_smul h b) (hx.smul_left a) (hy.smul_left a) (hx.smul_left b)
    (hy.smul_left b) (((par_self h).smul a).smul_left b), smul_box_smul]

theorem Par.inner_box_smul_of_par (h : n ⊞₂ n' = 0) (hx : Par n n' x) (hz : Par n n' z) (a : ℝ≥0) :
    ip z (x ⊞₂ a • n) = ip z x + a * ip z n := by
  rw [Par.inner_box_of_parallel (opp_smul h a) (hx.smul_left a) (hz.smul_left a), coneInner_smul_right]

theorem FlatCone.shift (flat : FlatCone 𝒦) (h : n ⊞₂ n' = 0) (kept : ∀ x ∈ 𝒦, Par n n' x) :
    FlatCone {y | ∃ x ∈ 𝒦, ∃ a : ℝ≥0, y = x ⊞₂ a • n} where
  zero := ⟨0, flat.zero, 0, by simp⟩
  smul c := by
    rintro _ ⟨x, hx, a, rfl⟩
    exact ⟨c • x, flat.smul c x hx, c * a, by rw [smul_box, smul_smul]⟩
  box := by
    rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩
    exact ⟨x ⊞₂ y, flat.box x hx y hy, a + b, Par.shift_box h (kept x hx) (kept y hy) a b⟩
  add := by
    rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩ _ ⟨z, hz, c, rfl⟩
    have hxy := flat.box x hx y hy
    have kz : Par n n' (z ⊞₂ c • n) := Par.box h (kept z hz) ((par_self h).smul c)
    have inner : ∀ u ∈ 𝒦, ip (z ⊞₂ c • n) u = ip z u + c * ip n u := fun u hu => by
      rw [coneInner_comm, Par.inner_box_smul_of_par h (kept z hz) (kept u hu), coneInner_comm u, coneInner_comm u]
    rw [Par.shift_box h (kept x hx) (kept y hy), Par.inner_box_smul_of_par h (kept _ hxy) kz, Par.inner_box_smul_of_par h (kept x hx) kz,
      Par.inner_box_smul_of_par h (kept y hy) kz, inner _ hxy, inner x hx, inner y hy, flat.add x hx y hy z hz,
      Par.inner_box_left_of_parallel h (kept x hx) (kept y hy), NNReal.coe_add]
    ring

end AbcFoundations.HCone
