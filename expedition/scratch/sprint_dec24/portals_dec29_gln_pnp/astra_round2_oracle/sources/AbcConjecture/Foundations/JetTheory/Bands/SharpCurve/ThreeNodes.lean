module

public import AbcConjecture.Foundations.HarderNarasimhan.StrongCurve

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Sharp
open HCone Hadamard HarderNarasimhan
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
variable {M : FiniteLengthSystem.{0} K}

theorem eq_of_norm_sq_add_le_two_inner {X : Type*} [MetricSpace X] [HCone X] {x y : X} (h : nrm x ^ 2 + nrm y ^ 2 ≤ 2 * ip x y) :
    x = y := by
  have h₁ := dist_sq_eq x y
  have h₂ : dist x y ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h₂)

theorem two_inner_le_norm_sq_add {X : Type*} [MetricSpace X] [HCone X] (x y : X) : 2 * ip x y ≤ nrm x ^ 2 + nrm y ^ 2 := by
  have h₁ := dist_sq_eq x y
  nlinarith [sq_nonneg (dist x y)]

theorem hInf_three [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {y : OnePoint K → FiberFiltration M} (hn : Fil.Opp (y a) (y b)) (hz : Fil.Keeps (y a) (y b) (y c)) (s : OnePoint K) :
    hInf p {a, b, c} y s = y c := by
  have hpar : Par (y a) (y b) (y c) := (hn.keeps_iff _).1 hz
  have hn' : y b ⊞₂ y a = 0 := by rw [box_comm]; exact hn
  let y₀ : OnePoint K → FiberFiltration M := fun v => if v = a then 0 else y v
  let α : OnePoint K → ℝ≥0 := fun v => if v = a then 1 else 0
  have hy : ∀ v, y v = y₀ v ⊞₂ α v • y a := fun v => by
    by_cases hv : v = a <;> simp [y₀, α, hv]
  have hk : ∀ v ∈ ({a, b, c} : Finset (OnePoint K)), Fil.Keeps (y a) (y b) (y₀ v) := fun v hv => by
    rw [hn.keeps_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · simp [y₀]
    · simpa [y₀, hab.symm, Par] using (par_self hn').symm
    · simpa [y₀, hac.symm, Par] using hpar
  have hsum : ∑ v ∈ ({a, b, c} : Finset (OnePoint K)), α v = 1 := by simp [α]
  have hsub : hInf p {a, b, c} y₀ s = hInf p {b, c} y₀ s :=
    hInf_subset p y₀ s (Finset.subset_insert _ _) fun v hv hv' => by
      rcases Finset.mem_insert.1 hv with rfl | hv
      · simp [y₀]
      · exact absurd hv hv'
  rw [hInf_congr p _ y _ s fun v _ => hy v, hInf_keep p _ y₀ s hn hk α, hsum, one_smul, hsub,
    hInf_pair p y₀ s hbc]
  simp only [y₀, hab.symm, hac.symm, ite_false]
  rw [box_comm (y b)]
  exact Par.cancel hn' hpar.symm

theorem exists_labels [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x y z : FiberFiltration M) : ∃ l : OnePoint K → FiberFiltration M, l a = x ∧ l b = y ∧ l c = z ∧ ∀ ξ : StrongCurve₂ p M,
      CurveFiltration.Deg {a, b, c} l ξ = CurveFiltration.con a x ξ + CurveFiltration.con b y ξ + CurveFiltration.con c z ξ - ξ.dg := by
  let l : OnePoint K → FiberFiltration M := fun v => if v = a then x else if v = b then y else z
  have la : l a = x := by simp [l]
  have lb : l b = y := by simp [l, hab.symm]
  have lc : l c = z := by simp [l, hac.symm, hbc.symm]
  refine ⟨l, la, lb, lc, fun ξ => ?_⟩
  rw [CurveFiltration.Deg, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, la, lb, lc, add_assoc]

theorem three_nodes {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) {n n' z : FiberFiltration M}
    (hn : Fil.Opp n n') (hz : Par n n' z) {ξ : StrongCurve₂ p M} (hξ : ξ.HasFiniteCurveDegree) :
    CurveFiltration.con a n ξ + CurveFiltration.con b n' ξ + CurveFiltration.con c z ξ - ξ.dg ≤ ip ξ (CurveFiltration.cst _ z) := by
  classical
  obtain ⟨l, la, lb, lc, hl⟩ := exists_labels (p := p) hab hac hbc n n' z
  have hh : hC p {a, b, c} l = CurveFiltration.cst _ z := CurveFiltration.ext_fib _ _ fun s => by
    rw [hC_fib, CurveFiltration.cst_fib, hInf_three hab hac hbc (by rwa [la, lb]) (by rwa [la, lb, lc, hn.keeps_iff]), lc]
  have h := (isHarderNarasimhan_strongCurve p {a, b, c} l).le ξ hξ
  rwa [hh, hl] at h

theorem finDg_cst (u : FiberFiltration M) : (CurveFiltration.cst (Lev.frob K p) u).HasFiniteCurveDegree := by simp [CurveFiltration.HasFiniteCurveDegree, CurveFiltration.curveDegree_const]

theorem three_box {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x y z u : FiberFiltration M) {ξ : StrongCurve₂ p M}
    (hξ : ξ.HasFiniteCurveDegree) : CurveFiltration.con a x ξ + CurveFiltration.con b y ξ + CurveFiltration.con c z ξ - ξ.dg + (ip x u + ip y u + ip z u) ≤
      CurveFiltration.con a x (ξ ⊞₂ CurveFiltration.cst _ u) + CurveFiltration.con b y (ξ ⊞₂ CurveFiltration.cst _ u) + CurveFiltration.con c z (ξ ⊞₂ CurveFiltration.cst _ u) -
        CurveFiltration.dg (ξ ⊞₂ CurveFiltration.cst _ u) := by
  classical
  obtain ⟨l, -, -, -, hl⟩ := exists_labels (p := p) hab hac hbc x y z
  have h := CurveFiltration.Deg_box {a, b, c} l hξ (finDg_cst u)
  simpa only [hl, CurveFiltration.con_cst, CurveFiltration.dg, CurveFiltration.curveDegree_const, ENNReal.toReal_zero, sub_zero] using h

theorem con_add_con_le {a b : OnePoint K} (hab : a ≠ b) {n n' : FiberFiltration M} (hn : Fil.Opp n n') {ξ : StrongCurve₂ p M}
    (hξ : ξ.HasFiniteCurveDegree) : CurveFiltration.con a n ξ + CurveFiltration.con b n' ξ ≤ ξ.dg := by
  have h := two_nodes p hab n n' hξ
  rw [show n ⊞₂ n' = 0 from hn, ← HCone.zero_smul (0 : FiberFiltration M), CurveFiltration.cst_smul, HCone.zero_smul, coneInner_zero_right] at h
  linarith

theorem two_con_le (s : OnePoint K) (z : FiberFiltration M) (ξ : StrongCurve₂ p M) : 2 * CurveFiltration.con s z ξ ≤ nrm z ^ 2 + nrm ξ ^ 2 := by
  have h₁ := CurveFiltration.con_le_fib ξ s z
  have h₂ := two_inner_le_norm_sq_add z (ξ.fib s)
  rw [CurveFiltration.nrm_fib] at h₂
  linarith

theorem fib_eq_of_con {s : OnePoint K} {z : FiberFiltration M} {ξ : StrongCurve₂ p M} (h : nrm z ^ 2 + nrm ξ ^ 2 ≤ 2 * CurveFiltration.con s z ξ) :
    ξ.fib s = z := by
  have h₁ := CurveFiltration.con_le_fib ξ s z
  exact (eq_of_norm_sq_add_le_two_inner (by rw [CurveFiltration.nrm_fib]; linarith)).symm

structure Frame (η : StrongCurve₂ p M) (a b c : OnePoint K) (n n' y : FiberFiltration M) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  opp : Fil.Opp n n'
  fin : η.HasFiniteCurveDegree
  dg : η.dg ≤ CurveFiltration.con a n η + CurveFiltration.con b n' η
  full : nrm y ^ 2 + nrm η ^ 2 ≤ 2 * CurveFiltration.con c y η

namespace Frame
variable {η : StrongCurve₂ p M} {a b c : OnePoint K} {n n' y z : FiberFiltration M}

theorem inner_le_inner_const_add_eps (h : Frame η a b c n n' y) (hz : Par n n' z) {ε : ℝ≥0} (hε : 0 < ε) :
    ip y z ≤ ip η (CurveFiltration.cst _ z) + ε * nrm z ^ 2 / 2 := by
  have h₁ := three_nodes h.ab h.ac h.bc h.opp (hz.smul ε) h.fin
  rw [CurveFiltration.cst_smul, coneInner_smul_right] at h₁
  have h₂ := CurveFiltration.con_lip η c y (ε • z)
  have h₃ := dist_sq_eq y (ε • z)
  rw [coneInner_smul_right, nrm_smul] at h₃
  have h₄ : nrm y = nrm η := by rw [← fib_eq_of_con h.full, CurveFiltration.nrm_fib]
  have h₅ := sq_nonneg (dist y (ε • z) - nrm η)
  have hε' : (0 : ℝ) < ε := hε
  have h₆ : ε * ip y z ≤ ε * (ip η (CurveFiltration.cst _ z) + ε * nrm z ^ 2 / 2) := by
    have h₇ := h.full
    rw [h₄] at h₃ h₇
    nlinarith [h.dg]
  exact le_of_mul_le_mul_left h₆ hε'

theorem inner_const_of_frame (h : Frame η a b c n n' y) (hz : Par n n' z) : ip η (CurveFiltration.cst _ z) = ip y z := by
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun δ hδ => ?_)
  · simpa only [CurveFiltration.cst_fib, fib_eq_of_con h.full] using CurveFiltration.inner_le_inner_fiber η (CurveFiltration.cst _ z) c
  · have hpos : 0 < δ / (nrm z ^ 2 + 1) := by positivity
    have h₁ : ip y z ≤ ip η (CurveFiltration.cst _ z) + δ / (nrm z ^ 2 + 1) * nrm z ^ 2 / 2 :=
      h.inner_le_inner_const_add_eps hz (ε := ⟨_, hpos.le⟩) hpos
    have h₂ : δ / (nrm z ^ 2 + 1) * nrm z ^ 2 ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith

theorem con_eq (h : Frame η a b c n n' y) (hz : Par n n' z) :
    CurveFiltration.con a z η = CurveFiltration.con a n η + ip y (z ⊞₂ n') := by
  have hn' : n' ⊞₂ n = 0 := by rw [box_comm]; exact h.opp
  have hk : Par n n' (z ⊞₂ n') := hz.box h.opp (par_self hn').symm
  have h₁ := CurveFiltration.con_box η a n (z ⊞₂ n')
  rw [box_comm n, Par.cancel hn' hz.symm, coneInner_comm, h.inner_const_of_frame hk] at h₁
  have h₂ := two_nodes p h.ab z n' h.fin
  rw [h.inner_const_of_frame hk] at h₂
  linarith [h.dg]
end Frame

end AbcFoundations.JetTheory.Sharp
