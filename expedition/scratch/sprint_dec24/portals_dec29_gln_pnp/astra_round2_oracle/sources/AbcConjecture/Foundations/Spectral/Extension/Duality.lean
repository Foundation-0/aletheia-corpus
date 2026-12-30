module

public import AbcConjecture.Foundations.Spectral.PlacedFunctional
import AbcConjecture.Preliminaries.Tensor.SpectralPoints.Identities

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations.Extend

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

def Cov (J : ℕ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  Res S (kr (unitOn (A := Fin J) univ) T)

omit [∀ v, Fintype (X v)] in
theorem unitOn_res_fin {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (h : Fintype.card A = J) :
    Res (unitOn (A := A) (univ : Finset V)) (unitOn (A := Fin J) univ) :=
  Res.sub' (fun _ => Fintype.equivFinOfCardEq h) fun x => by simp [unitOn]

theorem Cov.of_unit {A : Type} [Fintype A] [DecidableEq A] {J : ℕ} (hA : Fintype.card A = J)
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : Res S (kr (unitOn (A := A) univ) T)) : Cov J S T :=
  h.trans ((unitOn_res_fin hA).kr (Res.refl T))

theorem Cov.left {J : ℕ} {S' : (∀ v, X' v) → ℚ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h' : Res S' S)
    (h : Cov J S T) : Cov J S' T := h'.trans h

theorem Cov.right {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : Cov J S T)
    (h' : Res T T') : Cov J S T' := h.trans ((Res.refl _).kr h')

protected theorem Cov.kr {J J' : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : Cov J S T) (h' : Cov J' S' T') : Cov (J * J') (kr S S') (kr T T') := by
  refine Cov.of_unit (A := Fin J × Fin J') (by simp) ((Res.kr h h').trans ?_)
  refine Res.trans (T := kr (kr (unitOn (A := Fin J) univ) (unitOn (A := Fin J') univ)) (kr T T')) ?_
    ((kronecker_unitOn_zEquiv univ).1.res.kr (Res.refl _))
  exact Res.sub' (fun _ z => ((z.1.1, z.2.1), z.1.2, z.2.2)) fun x => by simp only [kr]; ring

protected theorem Cov.pw {J : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : Cov J S T) (n : ℕ) :
    Cov (J ^ n) (pw n S) (pw n T) :=
  Cov.of_unit (A := Fin n → Fin J) (by simp) <| (Res.pw h n).trans <| (tensorPow_kronecker _ _ n).1.res.trans <|
    (tensorPow_unitOn_intEquiv univ n).1.res.kr (Res.refl _)

theorem Cov.card [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : T ≠ 0) :
    Cov (Fintype.card (∀ v, X v)) S T := by
  classical
  refine Cov.of_unit (A := ∀ v, X v) rfl ((Res.unit S id fun x _ => ⟨x, rfl⟩).trans ?_)
  have one : Res (fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) T := Res.rankOne (fun _ _ => 1) hT
  refine Res.trans (T := kr (unitOn (A := ∀ v, X v) univ) fun _ : V → Unit => ∏ _v : V, (1 : ℚ)) ?_
    ((Res.refl _).kr one)
  exact Res.sub' (fun _ a => (a, ())) fun x => by simp [kr]

theorem res_push_id (S : (∀ v, X v) → ℚ) : Res S (push id S) := by
  rcases isEmpty_or_nonempty (∀ v, X v) with hX | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ _ _ => 0, fun x => isEmptyElim x⟩
  · exact Res.sub' (fun v a => Function.update x₀ v a) fun x => by simp [push]

theorem push_id_res (S : (∀ v, X v) → ℚ) : Res (push id S) S := Res.sub' (fun v z => z v) fun _ => rfl

theorem spectralPoint_le_of_points [Inhabited V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : PFun V, F.val (at' S id) ≤ F.val (at' T id)) {φ : SpectralPoints.BundledTensor ℚ V → ℝ} (hφ : SpectralPoints.Sp φ) :
    φ (SpectralPoints.tn (push id S)) ≤ φ (SpectralPoints.tn (push id T)) := by
  obtain ⟨F, hF⟩ := PFun.exists_of_spectralPoint hφ
  have hlog := h F
  rw [hF, hF] at hlog
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero h0 (id : V → V))
  have hT := hφ.one_le _ t ht
  rcases (hφ.nonneg (SpectralPoints.tn (push id S))).eq_or_lt with hS | hS
  · linarith
  · exact (Real.log_le_log_iff hS (by linarith)).1 hlog

theorem exists_block [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : PFun V, F.val (at' S id) ≤ F.val (at' T id)) (k : ℕ) :
    ∃ m J : ℕ, 0 < m ∧ J ≤ 2 ^ m ∧ Cov J (pw (m * k) S) (pw (m * k) T) := by
  inhabit V
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (tensorPow_ne_zero (push_ne_zero h0 (id : V → V)) k)
  obtain ⟨m, J, hm, hJ, R, hR, hsum⟩ := SpectralPoints.dual (SpectralPoints.pw k (push id S)) (SpectralPoints.pw k (push id T)) ht
    fun φ hφ => by
      rw [hφ.pow, hφ.pow]
      exact pow_le_pow_left₀ (hφ.nonneg _) (spectralPoint_le_of_points h0 h hφ) k
  refine ⟨m, J, hm, hJ, ?_⟩
  have cov : Cov J (pw m (pw k (push id S))) (pw m (pw k (push id T))) := by
    have := Res.sum (S := R) (T := pw m (pw k (push id T))) hR
    rw [← hsum] at this
    exact this
  exact (cov.left ((tensorPow_mul S m k).1.res.trans (((res_push_id S).pw k).pw m))).right
    ((((push_id_res T).pw k).pw m).trans (tensorPow_mul T m k).2.res)

theorem Cov.blocks [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0) {N J : ℕ}
    (h : Cov J (pw N S) (pw N T)) (l r : ℕ) :
    Cov (J ^ l * Fintype.card (∀ v, X v) ^ r) (pw (l * N + r) S) (pw (l * N + r) T) :=
  ((((h.pw l).left (tensorPow_mul S l N).1.res).right (tensorPow_mul T l N).2.res).kr ((Cov.card S h0).pw r)).left
    (tensorPow_add₂ S _ r).1.res |>.right (tensorPow_add₂ T _ r).2.res

theorem pow_le_exp {η : ℝ} {k m J l n : ℕ} (hk : 1 ≤ η * k) (hJ : J ≤ 2 ^ m) (hn : l * (m * k) ≤ n) :
    ((J ^ l : ℕ) : ℝ) ≤ Real.exp (η * n) := by
  have hη : 0 ≤ η := by
    by_contra hη
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hn' : (l : ℝ) * (m * k) ≤ n := by exact_mod_cast hn
  calc ((J ^ l : ℕ) : ℝ) ≤ ((2 : ℝ) ^ m) ^ l := by exact_mod_cast Nat.pow_le_pow_left hJ l
    _ ≤ (Real.exp 1 ^ m) ^ l := by gcongr
    _ = Real.exp (l * m) := by rw [← pow_mul, ← Real.exp_nat_mul, mul_one, Nat.cast_mul, mul_comm]
    _ ≤ Real.exp (η * n) := by
      refine Real.exp_le_exp.2 (le_trans ?_ (mul_le_mul_of_nonneg_left hn' hη))
      nlinarith [mul_le_mul_of_nonneg_left hk (mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (Nat.cast_nonneg m))]

theorem cov_of_points [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : PFun V, F.val (at' S id) ≤ F.val (at' T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧ Cov J (pw n S) (pw n T) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / (η / 2))
  rw [div_le_iff₀' (by positivity)] at hk
  have k0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hk)
  obtain ⟨m, J, m0, hJ, hcov⟩ := exists_block h0 h k
  set c := Fintype.card (∀ v, X v)
  have hrest : ∀ᶠ n : ℕ in atTop, ((c + 1 : ℝ) ^ (m * k)) ≤ Real.exp (η / 2 * n) :=
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hη))).eventually_ge_atTop _
  filter_upwards [hrest] with n hn
  have hdiv : n / (m * k) * (m * k) + n % (m * k) = n := Nat.div_add_mod' n (m * k)
  refine ⟨_, ?_, hdiv ▸ hcov.blocks h0 (n / (m * k)) (n % (m * k))⟩
  have h1 := pow_le_exp (l := n / (m * k)) hk hJ (Nat.div_mul_le_self n (m * k))
  have h2 : ((c ^ (n % (m * k)) : ℕ) : ℝ) ≤ (c + 1 : ℝ) ^ (m * k) := by
    have := (Nat.pow_le_pow_left (Nat.le_succ c) (n % (m * k))).trans
      (Nat.pow_le_pow_right c.succ_pos (Nat.mod_lt n (Nat.mul_pos m0 k0)).le)
    exact_mod_cast this
  rw [Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
  exact mul_le_mul h1 (h2.trans hn) (by positivity) (by positivity)

end AbcFoundations.Extend
