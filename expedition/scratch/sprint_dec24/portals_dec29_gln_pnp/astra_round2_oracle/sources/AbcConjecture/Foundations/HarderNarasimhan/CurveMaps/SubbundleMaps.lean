module

public import AbcConjecture.Foundations.HarderNarasimhan.LatticeDegree

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
namespace CurveMaps
open ValLat
variable {K : Type} [Field K] {Λ : Lev K} {M N : FiniteLengthSystem.{0} K}

section Hom
variable (φ : M.toPP.Hom N.toPP) (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A)
include hφ

theorem at_hom (𝔟 : Subbundle₂ M) (f : ℕ) (s : OnePoint K) : (𝔟.hom φ).at Λ f s = φ.app Unit (𝔟.at Λ f s) :=
  𝔟.hom_fib φ hφ _

theorem near_hom {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : Subbundle₂ M} {ε : ℝ} (h : Near Λ x f 𝔟 ε) :
    Near Λ (M := N) (fun s => φ.app Unit (x s)) f (𝔟.hom φ) ε :=
  ⟨(𝔟.hom_rank_degree φ hφ).2.1.2 h.1, fun s => by
    rw [at_hom φ hφ]
    exact (d1_map_le (L' := N.Sub Unit) (OrderHomClass.mono (φ.app Unit)) hφ _ _).trans (h.2 s)⟩

theorem conAt_hom (𝔟 : Subbundle₂ M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.hom φ).conAt Λ f s (FiniteLengthSystem.mapFiltration₂ φ hφ z) = 𝔟.conAt Λ f s z := by
  rw [Subbundle₂.conAt, ← FiniteLengthSystem.mapFiltration_smul₂, Subbundle₂.con_hom (by simp [det_nodeMat]), Subbundle₂.conAt]
end Hom

section Mob
variable [DecidableEq K]

theorem map_smul_point (ψ : K →+* K) (γ : GL (Fin 2) K) (s : OnePoint K) :
    OnePoint.map ψ (γ • s) = Matrix.GeneralLinearGroup.map ψ γ • OnePoint.map ψ s := by
  cases s with
  | infty =>
    rw [OnePoint.map_infty, OnePoint.smul_infty_eq_ite, OnePoint.smul_infty_eq_ite]
    by_cases h : γ 1 0 = 0 <;> simp [h]
  | coe a =>
    have e : ∀ i, Matrix.GeneralLinearGroup.map ψ γ i 0 * ψ a + Matrix.GeneralLinearGroup.map ψ γ i 1 =
        ψ (γ i 0 * a + γ i 1) := fun i => by simp
    rw [OnePoint.map_some, OnePoint.smul_some_eq_ite, OnePoint.smul_some_eq_ite, e, e, ← map_div₀]
    by_cases h : γ 1 0 * a + γ 1 1 = 0 <;> simp only [h, map_eq_zero, ite_true, ite_false] <;> rfl

def twist (Λ : Lev K) (f : ℕ) (γ : GL (Fin 2) K) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ

theorem root_smul (f : ℕ) (γ : GL (Fin 2) K) (s : OnePoint K) :
    Λ.root f (γ • s) = twist Λ f γ • Λ.root f s := by
  simpa only [Lev.root, twist, RingHom.coe_pow, RingHom.coe_coe] using map_smul_point ((Λ.φ.symm : K →+* K) ^ f) γ s

theorem at_mobius_twist (γ : GL (Fin 2) K) (𝔟 : Subbundle₂ M) (f : ℕ) (s : OnePoint K) :
    (𝔟.subbundleMobius (twist Λ f γ)).at Λ f s = 𝔟.at Λ f (γ • s) := by
  obtain ⟨c, hc, e⟩ := pt_smul (twist Λ f γ) (Λ.root f s)
  rw [Subbundle₂.at, Subbundle₂.at, Subbundle₂.mobius_fib, e, Subbundle₂.fib_smul _ _ hc, root_smul]

theorem near_mobius_twist (γ : GL (Fin 2) K) {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : Subbundle₂ M} {ε : ℝ}
    (h : Near Λ x f 𝔟 ε) : Near Λ (fun s => x (γ • s)) f (𝔟.subbundleMobius (twist Λ f γ)) ε :=
  ⟨(𝔟.mobius_rank_finDeg_degree _).2.1.2 h.1, fun s => (at_mobius_twist γ 𝔟 f s).symm ▸ h.2 (γ • s)⟩

omit [DecidableEq K] in
theorem exists_eq_smul_nodeMat {r : Fin 2 → K} {s : OnePoint K} (h : r 0 * (pt s).1 + r 1 * (pt s).2 = 0) :
    ∃ a : K, r = a • nodeMat s 0 := by
  cases s with
  | infty => exact ⟨r 1, funext (Fin.forall_fin_two.2 ⟨by simpa [pt, nodeMat] using h, by simp [nodeMat]⟩)⟩
  | coe a =>
    refine ⟨r 0, funext (Fin.forall_fin_two.2 ⟨by simp [nodeMat], ?_⟩)⟩
    simpa [pt, nodeMat] using eq_neg_of_add_eq_zero_right h

theorem contact_mobius_nodeMat (γ : GL (Fin 2) K) (𝔟 : Subbundle₂ M) (s : OnePoint K) (z : M.F) :
    (𝔟.subbundleMobius γ).con (nodeMat s) z = 𝔟.con (nodeMat (γ • s)) z := by
  have det : ∀ v : OnePoint K, (nodeMat v).det ≠ 0 := fun v => by simp [det_nodeMat]
  obtain ⟨c, -, e⟩ := pt_smul γ s
  obtain ⟨a, ha⟩ := exists_eq_smul_nodeMat (r := (nodeMat (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0) (s := s) <| by
    have h₀ := congrArg Prod.fst e
    have h₁ := congrArg Prod.snd e
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₀ h₁
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination nodeMat (γ • s) 0 0 * h₀ + nodeMat (γ • s) 0 1 * h₁ +
      c * (lin_nodeMat_eq_zero (γ • s) (γ • s)).2 rfl
  rw [← Subbundle₂.con_mobius (det (γ • s)) 𝔟 γ,
    Subbundle₂.con_congr (det s) _ (by rw [Matrix.det_mul]; exact mul_ne_zero (det _) γ.det_ne_zero) ha]

theorem contactAt_mobius_twist (γ : GL (Fin 2) K) (𝔟 : Subbundle₂ M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.subbundleMobius (twist Λ f γ)).conAt Λ f s z = 𝔟.conAt Λ f (γ • s) z := by
  rw [Subbundle₂.conAt, Subbundle₂.conAt, contact_mobius_nodeMat, root_smul]
end Mob

theorem at_pull_up (𝔟 : Subbundle₂ M) (f : ℕ) (s : OnePoint K) : (𝔟.pull Λ).at Λ f s = 𝔟.at Λ f (Λ.up 1 s) := by
  rw [Subbundle₂.at, Subbundle₂.at, Subbundle₂.pull_fib _ _ _ (pt_ne_zero _), ← Lev.pt_up, Lev.root_up_comm]

theorem at_succ (𝔟 : Subbundle₂ M) (f : ℕ) (s : OnePoint K) : 𝔟.at Λ (f + 1) s = 𝔟.at Λ f (Λ.root 1 s) := by
  cases s <;> rfl

theorem near_up {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : Subbundle₂ M} {ε : ℝ} (h : Near Λ x f 𝔟 ε) :
    Near Λ (fun s => x (Λ.up 1 s)) f (𝔟.pull Λ) ε :=
  ⟨(𝔟.pull_rank_degree Λ).2.1.2 h.1, fun s => (at_pull_up 𝔟 f s).symm ▸ h.2 (Λ.up 1 s)⟩

theorem near_root {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : Subbundle₂ M} {ε : ℝ} (h : Near Λ x f 𝔟 ε) :
    Near Λ (fun s => x (Λ.root 1 s)) (f + 1) 𝔟 ε :=
  ⟨h.1, fun s => (at_succ 𝔟 f s).symm ▸ h.2 (Λ.root 1 s)⟩

theorem conAt_pull (𝔟 : Subbundle₂ M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).conAt Λ f s ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.conAt Λ f (Λ.up 1 s) z := by
  rw [Subbundle₂.conAt, Subbundle₂.conAt, ← mul_smul, mul_comm (Λ.Q f), mul_smul, Subbundle₂.con_pull, Lev.root_up_comm, mul_div_assoc]

theorem mul_div_Q_succ (D : ℝ) (f : ℕ) : Λ.q * (D / Λ.Q (f + 1)) = D / Λ.Q f := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  simp only [Lev.Q, pow_succ]
  push_cast
  field_simp

theorem mul_degree_le_of_near {x : Cv Λ M} {y : Cv Λ N} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ ε f 𝔟, Near Λ x.1 f 𝔟 ε → ∃ g 𝔠, Near Λ y.1 g 𝔠 ε ∧ a * (𝔠.dg / Λ.Q g) ≤ b * (𝔟.dg / Λ.Q f)) :
    a * y.dg ≤ b * x.dg := by
  simp only [Cv.dg, ENNReal.mul_iSup, ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.2 ha) (ENNReal.natCast_ne_top a),
    ENNReal.mul_iInf_of_ne (Nat.cast_ne_zero.2 hb) (ENNReal.natCast_ne_top b)]
  refine iSup₂_mono fun ε _ => le_iInf₂ fun f 𝔟 => le_iInf fun near => ?_
  obtain ⟨g, 𝔠, near', le⟩ := h ε f 𝔟 near
  refine iInf₂_le_of_le g 𝔠 (iInf_le_of_le near' ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul a.cast_nonneg,
    ← ENNReal.ofReal_mul b.cast_nonneg]
  exact ENNReal.ofReal_le_ofReal le

theorem degree_le_of_near {x : Cv Λ M} {y : Cv Λ N}
    (h : ∀ ε f 𝔟, Near Λ x.1 f 𝔟 ε → ∃ 𝔠, Near Λ y.1 f 𝔠 ε ∧ 𝔠.dg ≤ 𝔟.dg) : y.dg ≤ x.dg := by
  simpa using mul_degree_le_of_near one_ne_zero one_ne_zero fun ε f 𝔟 hb => (h ε f 𝔟 hb).elim fun 𝔠 hc =>
    ⟨f, 𝔠, hc.1, by simpa using div_le_div_of_nonneg_right hc.2 (Λ.Q f).coe_nonneg⟩

variable [Infinite K]

theorem le_of_gen {c c' : Cv Λ M → ℝ} {A A' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hc : ∀ x y, c x - c y ≤ A * √(d1 x y)) (hc' : ∀ x y, c' x - c' y ≤ A' * √(d1 x y))
    (h : ∀ f 𝔟 h, c (Cv.gen Λ f 𝔟 h) ≤ c' (Cv.gen Λ f 𝔟 h)) (x : Cv Λ M) : c x ≤ c' x := by
  have lim : Tendsto (fun ε : ℝ => c' x + (A + A') * √ε) (𝓝[>] 0) (𝓝 (c' x)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε hε => ?_)
  obtain ⟨f, 𝔟, hb⟩ := x.2 ε hε
  have near : √(d1 x (Cv.gen Λ f 𝔟 hb.1)) ≤ √ε := Real.sqrt_le_sqrt ((Cv.d1_le_iff ..).2 hb.2)
  have h₁ := (hc x _).trans (mul_le_mul_of_nonneg_left near hA)
  have h₂ := (hc' _ x).trans (mul_le_mul_of_nonneg_left (d1_comm x _ ▸ near) hA')
  linarith [h f 𝔟 hb.1]

theorem con_map_eq {F : Cv Λ M → Cv Λ N} (hF : Monotone F) (hv : ∀ x, val (F x) = val x) {k : ℝ} (hk : 0 ≤ k)
    {s s' : OnePoint K} {z : M.F} {z' : N.F}
    (h : ∀ f 𝔟 h, Cv.con s' z' (F (Cv.gen Λ f 𝔟 h)) = k * 𝔟.conAt Λ f s z) (x : Cv Λ M) :
    Cv.con s' z' (F x) = k * Cv.con s z x := by
  have left : ∀ x y, Cv.con s' z' (F x) - Cv.con s' z' (F y) ≤ nrm z' * √(d1 x y) := fun x y =>
    (Cv.con_sub_le ..).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (d1_map_le hF hv x y)) (nrm_nonneg _))
  have right : ∀ x y : Cv Λ M, k * Cv.con s z x - k * Cv.con s z y ≤ k * nrm z * √(d1 x y) := fun x y => by
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Cv.con_sub_le ..) hk
  have hz := mul_nonneg hk (nrm_nonneg z)
  exact le_antisymm (le_of_gen (nrm_nonneg _) hz left right (fun f 𝔟 hb => by rw [h, Cv.con_gen]) x)
    (le_of_gen hz (nrm_nonneg _) right left (fun f 𝔟 hb => by rw [h, Cv.con_gen]) x)

section Degen
variable (d : FiniteLengthSystem.Degen M N)

omit [Infinite K] in
theorem d1_gr_le (A B : M.Sub Unit) : d1 (d.gr Unit A) (d.gr Unit B) ≤ d1 A B :=
  d1_map_le (L' := N.Sub Unit) (d.gr Unit).monotone (d.lengthGr Unit) A B

theorem tendsto_at_degen {𝔟 : Subbundle₂ M} (h : 𝔟.FinDeg) (f : ℕ) :
    Tendsto (fun s => d1 ((𝔟.degen d).at Λ f s) (d.gr Unit (𝔟.at Λ f s))) cofinite (𝓝 0) :=
  (𝔟.degen_spec d h).2.2.2.comp (Function.LeftInverse.injective (Λ.up_root f)).tendsto_cofinite

theorem exists_degen_generic (x : Cv Λ M) :
    ∃ c : Cv Λ N, Tendsto (fun s => d1 (c.1 s) (d.gr Unit (x.1 s))) cofinite (𝓝 0) :=
  Cv.exists_generic fun ε hε => by
    obtain ⟨f, 𝔟, hb⟩ := x.2 _ (half_pos hε)
    refine ⟨Cv.gen Λ f _ (𝔟.degen_spec d hb.1).1, ?_⟩
    filter_upwards [(tendsto_at_degen (Λ := Λ) d hb.1 f).eventually_lt_const (half_pos hε)] with s hs
    have h₁ := d1_triangle ((𝔟.degen d).at Λ f s) (d.gr Unit (𝔟.at Λ f s)) (d.gr Unit (x.1 s))
    have h₂ := d1_gr_le d (𝔟.at Λ f s) (x.1 s)
    exact h₁.trans (by linarith [hb.2 s, d1_comm (x.1 s) (𝔟.at Λ f s)])
end Degen

section Generic
variable {x y : Cv Λ M} {g g' : OnePoint K → M.Sub Unit}

theorem le_of_generic (hx : Tendsto (fun s => d1 (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => d1 (y.1 s) (g' s)) cofinite (𝓝 0)) (h : ∀ s, g s ≤ g' s) : x ≤ y := by
  refine Cv.le_of_tendsto_rel (squeeze_zero (fun _ => rel_nonneg _ _) (fun s => ?_) (by simpa using hx.add hy))
  linarith [rel_triangle (x.1 s) (g s) (y.1 s), rel_mono_left (h s) (y.1 s), d1_eq (x.1 s) (g s),
    d1_eq (y.1 s) (g' s), rel_nonneg (g s) (x.1 s), rel_nonneg (y.1 s) (g' s)]

theorem eq_of_generic (hx : Tendsto (fun s => d1 (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => d1 (y.1 s) (g s)) cofinite (𝓝 0)) : x = y :=
  (le_of_generic hx hy fun _ => le_rfl).antisymm (le_of_generic hy hx fun _ => le_rfl)

theorem val_of_generic (hx : Tendsto (fun s => d1 (x.1 s) (g s)) cofinite (𝓝 0)) {r : ℝ} (h : ∀ s, val (g s) = r) :
    val x = r :=
  sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' hx fun s => by
    rw [← Cv.val_ev s x, ← h s]
    exact abs_val_sub_le _ _))
end Generic

end CurveMaps
end HarderNarasimhan
end AbcFoundations
