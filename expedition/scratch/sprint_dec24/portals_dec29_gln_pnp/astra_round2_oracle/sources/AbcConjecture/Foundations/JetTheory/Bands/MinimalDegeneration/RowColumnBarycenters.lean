module

public import AbcConjecture.Foundations.JetTheory.Bands.GradedFiberProperties

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

section Central
variable {K : Type} [Field K] {G : Type} [Group G] {M : FiniteLengthSystem.{0} K} {a : Act G M}

theorem Act.inner_fil_act_invariant (a : Act G M) (g : G) (x y : M.F) : ip (a.fil g x) (a.fil g y) = ip x y := inner_mapFiltration₂ _ _ x y

theorem Act.inner_fil_eq_of_fixed {u : M.F} (hu : ∀ g, a.fil g u = u) (g : G) (x : M.F) : ip (a.fil g x) u = ip x u := by
  rw [← a.inner_fil_act_invariant g x u, hu]

theorem Central.exists_opp (hc : Central a) {u : M.F} (hu : ∀ g, a.fil g u = u) :
    ∃ (N : FiniteLengthSystem.{0} K) (φ : M.toPP.Hom N.toPP)
      (h : ∀ ι [Fintype ι] (A : M.Sub ι), FiniteLengthSystem.lg (M := N) (φ.app ι A) = FiniteLengthSystem.lg A) (n n' : N.F),
      Fil.Opp n n' ∧ nrm n = nrm u ∧ (∀ x, Fil.Keeps n n' (FiniteLengthSystem.mapFiltration₂ φ (h Unit) x)) ∧
        ∀ x, ip (FiniteLengthSystem.mapFiltration₂ φ (h Unit) x) n = -ip x u := by
  obtain ⟨N, φ, h, u', opp, keeps⟩ := hc u hu
  refine ⟨N, φ, h, u', _, (box_comm _ _).trans opp, ?_, fun x t => (add_comm _ _).trans (keeps x t), fun x => ?_⟩
  · rw [(opp_nrm opp).1, norm_mapFiltration₂]
  · have := (opp.keeps_iff _).1 (keeps x)
    rw [inner_mapFiltration₂] at this
    linarith

theorem Central.inner_box_le_add_of_fixed (hc : Central a) {u : M.F} (hu : ∀ g, a.fil g u = u) (x y : M.F) :
    ip (x ⊞₂ y) u ≤ ip x u + ip y u := by
  obtain ⟨N, φ, h, n, n', -, -, -, e⟩ := hc.exists_opp hu
  have := coneInner_box_superadditive n (FiniteLengthSystem.mapFiltration₂ φ (h Unit) x) (FiniteLengthSystem.mapFiltration₂ φ (h Unit) y)
  simp only [← mapFiltration_box₂, coneInner_comm n, e] at this
  linarith

theorem Central.cconv_setOf_inner_le (hc : Central a) {u : M.F} (hu : ∀ g, a.fil g u = u) {t : ℝ} (ht : 0 ≤ t) :
    IsClosedConvexNonempty {x | ip x u ≤ t} := by
  refine ⟨isClosed_le (continuous_coneInner.comp (continuous_id.prodMk continuous_const)) continuous_const,
    fun x hx y hy s hs => ?_, 0, by simpa using ht⟩
  have := hc.inner_box_le_add_of_fixed hu ((1 - s).toNNReal • x) (s.toNNReal • y)
  rw [← geo_eq_box x y hs, coneInner_smul_left, coneInner_smul_left, Real.coe_toNNReal _ hs.1,
    Real.coe_toNNReal _ (sub_nonneg.2 hs.2)] at this
  have h₁ := mul_le_mul_of_nonneg_left (show ip x u ≤ t from hx) (sub_nonneg.2 hs.2)
  have h₂ := mul_le_mul_of_nonneg_left (show ip y u ≤ t from hy) hs.1
  change ip (geo x y s) u ≤ t
  linarith
end Central

section Members
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M}

theorem finitarySwap_basis_left (i j : ℕ) : (finitarySwap p i j).1 (e p i) = e p j := by
  rw [finitarySwap, finitaryPerm_basis, Equiv.swap_apply_left]

theorem coact_finitarySwap_dualBasis_left (i j : ℕ) : coact (finitarySwap p i j) (eStar p i) = eStar p j := by
  rw [finitarySwap, coact_finitaryPerm_dualBasis, Equiv.swap_apply_left]

theorem Member.swap_f (X : Member a) (n : ℕ) : a.fil (finitarySwap p 0 n) (X.f 0) = X.f n := by
  rw [X.F_g _ _ (e_ne_zero 0), finitarySwap_basis_left]

theorem Member.swap_h (X : Member a) (n : ℕ) : a.fil (finitarySwap p 0 n) (X.h 0) = X.h n := by
  rw [X.H_g _ _ (finForm_eStar 0)]
  exact congrArg X.H (coact_finitarySwap_dualBasis_left 0 n)

theorem FinitaryGL.exists_e_zero {v : Vec p} (hv : v ≠ 0) : ∃ g : FinitaryGL p, g.1 (e p 0) = v := by
  obtain ⟨φ, hφ, h⟩ := exists_dual_forms (fun _ : Fin 1 => v) (linearIndependent_unique_iff.2 hv)
  obtain ⟨g, hg⟩ := FinitaryGL.exists_frame _ φ hφ h
  exact ⟨g, (hg 0).1⟩

theorem Member.inner_member_nonpos_of_fixed (X : Member a) {u : M.F} (hu : ∀ g, a.fil g u = u) :
    (∀ v ≠ 0, ip (X.F v) u ≤ 0) ∧ ip (X.h 0) u ≤ 0 := by
  have norm := fun n => X.norm_iteratedBox_f_h_sq (Function.Embedding.refl ℕ) n
  refine ⟨fun v hv => ?_, nonpos_of_norm_partialSum_sq_le (x := X.h) (ξ := u) (fun n => (norm n).2.le) fun n => ?_⟩
  · obtain ⟨g, rfl⟩ := FinitaryGL.exists_e_zero hv
    rw [← X.F_g g _ (e_ne_zero 0), Act.inner_fil_eq_of_fixed hu]
    refine nonpos_of_norm_partialSum_sq_le (x := X.f) (ξ := u) (fun n => (norm n).1.le) fun n => ?_
    rw [← X.swap_f n, Act.inner_fil_eq_of_fixed hu]
  · rw [← X.swap_h n, Act.inner_fil_eq_of_fixed hu]

variable {w : M.F} (hw : ∀ g, a.fil (reidx p shE g) w = w)
include hw

theorem fil_eq_swap {g : FinitaryGL p} {n : ℕ} (h : g.1 (e p 0) = e p n) (h' : coact g (eStar p 0) = eStar p n) :
    a.fil g w = a.fil (finitarySwap p 0 n) w := by
  obtain ⟨g', e⟩ := mem_range_reidx_shadowBounds ((finitarySwap p 0 n)⁻¹ * g)
    ((finitarySwap p 0 n).1.symm_apply_eq.2 (h.trans (finitarySwap_basis_left 0 n).symm)) (LinearMap.ext fun v => by
      have h₁ := LinearMap.congr_fun h' ((finitarySwap p 0 n).1 v)
      have h₂ := LinearMap.congr_fun (coact_finitarySwap_dualBasis_left 0 n) ((finitarySwap p 0 n).1 v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h₁ h₂
      exact h₁.trans h₂.symm)
  rw [← mul_inv_cancel_left (finitarySwap p 0 n) g, Act.fil_mul, ← e, hw]

theorem fil_swap {g : FinitaryGL p} {m n : ℕ} (h : g.1 (e p m) = e p n) (h' : coact g (eStar p m) = eStar p n) :
    a.fil g (a.fil (finitarySwap p 0 m) w) = a.fil (finitarySwap p 0 n) w := by
  rw [← Act.fil_mul]
  exact fil_eq_swap hw ((congrArg g.1 (finitarySwap_basis_left 0 m)).trans h)
    ((congrArg (coact g) (coact_finitarySwap_dualBasis_left 0 m)).trans h')

theorem isExchangeableSeq_swap : IsExchangeableSeq fun n => a.fil (finitarySwap p 0 n) w := fun i j =>
  ⟨a.fil (finitarySwap p i j), isometry_mapFiltration₃ _ _, mapFiltration_smul₃ _ _, fun n =>
    fil_swap hw (finitaryPerm_basis _ _ n) (coact_finitaryPerm_dualBasis _ _ n)⟩

theorem tailBarycenter_swap_fixed (g : FinitaryGL p) :
    a.fil g (tb fun n => a.fil (finitarySwap p 0 n) w) = tb fun n => a.fil (finitarySwap p 0 n) w := by
  refine (isExchangeableSeq_swap hw).isometry_fixes_tailBarycenter (isometry_mapFiltration₃ _ _) ?_
  filter_upwards [g.2, FinitaryGL.coact_eStar g] with n h h' using fil_swap hw h h'

theorem inner_swap_le_inner_tailBarycenter {z : M.F} (hz : ∀ g, a.fil (reidx p shE g) z = z) :
    ip z (a.fil (finitarySwap p 0 1) w) ≤ ip z (tb fun n => a.fil (finitarySwap p 0 n) w) := by
  rw [coneInner_comm z (tb _)]
  refine (isExchangeableSeq_swap hw).le_inner_tailBarycenter ((eventually_ge_atTop 1).mono fun n hn => le_of_eq ?_)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e : reidx p shE (finitarySwap p 0 n) = finitarySwap p 1 (n + 1) := reindex_finitarySwap shE 0 n
  rw [← a.inner_fil_act_invariant (finitarySwap p 1 (n + 1)), fil_swap hw (finitarySwap_basis_left 1 _) (coact_finitarySwap_dualBasis_left 1 _), ← e, hz, coneInner_comm]
end Members

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {X : Member a} {ε : ℝ} (Φ : Fib X ε)

theorem Fib.inner_bl_le_of_fixed (hc : Central a) (hΦ : Φ.Stable ε) {u : M.F} (hu : ∀ g, a.fil g u = u) :
    ip Φ.bl u ≤ ε * nrm u := by
  obtain ⟨hF, hH⟩ := X.inner_member_nonpos_of_fixed hu
  have h₀ : ip Φ.H₀ u ≤ ε * nrm u := by
    obtain ⟨N, φ, h, n, n', opp, norm, keeps, e⟩ := hc.exists_opp hu
    have pos := hΦ N φ h n n' opp keeps
    simp only [e, norm] at pos
    have : 0 ≤ ∑ s, -ip (X.F (vecAt s)) u := Finset.sum_nonneg fun s _ => neg_nonneg.2 (hF _ (vecAt_ne_zero s))
    linarith
  have hb : ip Φ.b u ≤ ε * nrm u := by
    refine Φ.exch.tailBarycenter_mem (hc.cconv_setOf_inner_le hu (mul_nonneg ((abs_nonneg _).trans Φ.norm) (nrm_nonneg u)))
      (.of_forall fun n => ?_)
    have e : a.fil (reidx p shE (finitarySwap p 0 n)) Φ.H₀ = Φ.H (e p n) := by
      rw [Φ.H_g _ _ (e_ne_zero 0), finitarySwap_basis_left]
    rwa [Set.mem_ofPred_eq, ← e, Act.inner_fil_eq_of_fixed hu]
  have := hc.inner_box_le_add_of_fixed hu Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  rw [coneInner_smul_left] at this
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg (((p : ℝ≥0) + 1) / 2)) hH
  exact this.trans (by linarith)

theorem Fib.dual_planeBarycenter_fixed {ε' : ℝ} (Ψ : Fib X.dual ε') (g : FinitaryGL p) : a.fil (reidx p shE g) Ψ.bl = Ψ.bl := by
  have := Ψ.fil_reindex_bl_eq (tau p g)
  rwa [Act.comp_fil, tau_reidx, tau_tau] at this

end AbcFoundations.JetTheory
