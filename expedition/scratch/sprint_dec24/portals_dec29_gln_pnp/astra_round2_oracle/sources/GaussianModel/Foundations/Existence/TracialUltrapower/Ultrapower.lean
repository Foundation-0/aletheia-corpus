import GaussianModel.Foundations.Existence.TracialUltrapower.Lift
import GaussianModel.Foundations.Existence.TracialUltrapower.TraceAlgebra

noncomputable section
namespace GaussianFoundations.Existence
open Filter Topology BoundedContinuousFunction Equiv Model
open scoped CStarAlgebra

namespace Model
variable {N M : Type} [TracialVonNeumannAlgebra N] [TracialVonNeumannAlgebra M]

theorem nrm_cfc_le {y z : N} {g : ℝ → ℝ} (k : Continuous g) (l : cfc g y ≤ z) : ‖cfc (fun t => max (g t) 0) y‖₂ ≤ ‖z‖₂ := by
  have p : 0 ≤ cfc (fun t => max (g t) 0) y := cfc_nonneg (by simp)
  have e : ‖cfc (fun t => max (g t) 0) y‖₂ ^ 2 = tr (cfc (fun t => max (g t) 0) y * cfc g y) := by
    rw [nrm_sq, p.star_eq, ← cfc_mul .., ← cfc_mul ..]; exact congrArg tr (cfc_congr fun _ _ => by grind)
  have := (tr_mul_mono p l).trans ((le_abs_self _).trans (abs_tr_mul_le ..))
  nlinarith [nrm_nonneg z]

theorem exists_bounded_near {A : Type} [CStarAlgebra A] (π : A →⋆ₐ[ℂ] N) {x : N} (s : IsSelfAdjoint x) (a : A) :
    ∃ b, ‖b‖ ≤ ‖x‖ ∧ ‖x - π b‖₂ ≤ 3 * ‖x - π a‖₂ := by
  obtain ⟨b, r, l⟩ : ∃ b, IsSelfAdjoint b ∧ ‖x - π b‖₂ ≤ ‖x - π a‖₂ := by
    refine ⟨(2⁻¹ : ℂ) • (a + star a), by simp [IsSelfAdjoint, add_comm], ?_⟩
    have : x - π ((2⁻¹ : ℂ) • (a + star a)) = (2⁻¹ : ℂ) • (x - π a + star (x - π a)) := by simp [map_star, s.star_eq]; module
    grw [this, nrm_smul, nrm_add_le, nrm_star]; norm_num; linarith
  have r' := r.map π
  refine ⟨cfc (fun t => t - max (t - ‖x‖) 0 + max (-‖x‖ - t) 0) b, norm_cfc_le (by simp) fun t _ => ?_, ?_⟩
  · have := norm_nonneg x
    rw [Real.norm_eq_abs]; grind
  have h := nrm_cfc_le (y := π b) (z := π b - x) (g := (· - ‖x‖)) (by fun_prop)
    (by rw [cfc_sub .., cfc_id' ℝ (π b), cfc_const ..]; gcongr; exact s.le_algebraMap_norm_self)
  have k := nrm_cfc_le (y := π b) (z := x - π b) (g := (-‖x‖ - ·)) (by fun_prop)
    (by rw [cfc_sub .., cfc_id' ℝ (π b), cfc_const .., map_neg]; gcongr; exact s.neg_algebraMap_norm_le_self)
  rw [π.map_cfc _ b (hφ := map_continuous π), cfc_add .., cfc_sub .., cfc_id' ℝ (π b), ← sub_sub, ← sub_add]
  grw [nrm_sub_le, nrm_add_le, h, k, nrm_sub_rev (π b), l]; linarith

theorem exists_diagonal {U : Filter ℕ} [U.NeBot] (l : U ≤ atTop) (π : (ℕ →ᵇ N) →⋆ₐ[ℂ] M) (t : ∀ a : ℕ →ᵇ N, Tendsto (fun n => ‖a n‖₂) U (𝓝 ‖π a‖₂))
    {x : M} {c : ℝ} (h : ∀ ε > 0, ∃ a, ‖a‖ ≤ c ∧ ‖x - π a‖₂ < ε) : ∃ a, π a = x := by
  classical
  choose a B e using fun i : ℕ => h (1 / (i + 1)) (by positivity)
  let P n i := ∀ j ≤ i, ‖a j n - a i n‖₂ < 2 * (1 / (j + 1))
  have ev i : ∀ᶠ n in U, P n i := (Set.finite_Iic i).eventually_all.2 fun j (m : j ≤ i) => (t (a j - a i)).eventually_lt_const <| by
    grw [map_sub, nrm_triangle _ x, nrm_sub_rev]; linarith [e i, e j, Nat.one_div_le_one_div (α := ℝ) m]
  let b := ofNormedAddCommGroupDiscrete (fun n => a (n.findGreatest (P n)) n) c fun n => (norm_coe_le_norm ..).trans (B _)
  have k j : ‖π (a j - b)‖₂ ≤ 2 * (1 / (j + 1)) := le_of_tendsto (t _) <| by
    filter_upwards [ev j, l (eventually_ge_atTop j)] with n p m using (Nat.findGreatest_spec m p j (Nat.le_findGreatest m p)).le
  have : ‖x - π b‖₂ ≤ 3 * 0 := ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 3) fun j => by
    grw [nrm_triangle _ (π (a j)), ← map_sub, k]; linarith [e j]
  exact ⟨b, (sub_eq_zero.1 (nrm_eq_zero.1 (le_antisymm (by simpa) (by simp)))).symm⟩

theorem exists_limit (N : Type) [TracialVonNeumannAlgebra N] {U : Ultrafilter ℕ} (l : (U : Filter ℕ) ≤ atTop) :
    ∃ (M : Type) (_ : TracialVonNeumannAlgebra M) (π : (ℕ →ᵇ N) →⋆ₐ[ℂ] M), Function.Surjective π ∧ ∀ a : ℕ →ᵇ N, Tendsto (fun n => τ (a n)) U (𝓝 (τ (π a))) := by
  have (a : ℕ →ᵇ N) : ∃ z, Tendsto (fun n => τ (a n)) U (𝓝 z) :=
    let T : N →L[ℂ] ℂ := ⟨τ, continuous_τ⟩
    ((isCompact_closedBall (0 : ℂ) (‖T‖ * ‖a‖)).ultrafilter_le_nhds' (U.map fun n => τ (a n))
      (Ultrafilter.mem_map.2 (univ_mem' fun n => (mem_closedBall_zero_iff (E := ℂ)).2 (T.le_opNorm_of_le (a.norm_coe_le_norm n))))).imp fun _ => And.right
  choose φ t using this
  have u {a z} (h) : φ a = z := tendsto_nhds_unique (t a) h
  obtain ⟨M, T, π, e, d⟩ := exists_hull_of_cstar ⟨⟨φ, fun a b => u (by simpa using (t a).add (t b))⟩, fun c a => u (by simpa using (t a).const_mul c)⟩
    (fun a b => u ((t (b * a)).congr fun _ => τ_comm _ _)) fun a => open ComplexOrder in ge_of_tendsto' (t _) fun n => τ_nonneg (star_mul_self_nonneg (a n))
  replace t (a : ℕ →ᵇ N) : Tendsto (fun n => τ (a n)) U (𝓝 (τ (π a))) := e a ▸ t a
  have k (x : M) (s : IsSelfAdjoint x) : ∃ a, π a = x := by
    refine exists_diagonal l π (fun a => ?_) (c := ‖x‖) fun ε p => ?_
    · simpa [tracialL2Norm, tr_def, map_star] using ((Complex.continuous_re.tendsto _).comp (t (star a * a))).sqrt
    · obtain ⟨a, h⟩ := d x (ε / 3) (by positivity)
      exact (exists_bounded_near π s a).imp fun b k => ⟨k.1, by linarith⟩
  refine ⟨M, T, π, fun x => ?_, t⟩
  obtain ⟨a, ha⟩ := k _ (realPart x).2
  obtain ⟨b, hb⟩ := k _ (imaginaryPart x).2
  exact ⟨a + Complex.I • b, by rw [map_add, map_smul, ha, hb, realPart_add_I_smul_imaginaryPart]⟩

end Model

theorem exists_ultrapower (N : Type) [Hermitian N] {U : Ultrafilter ℕ} (l : (U : Filter ℕ) ≤ atTop) :
    ∃ (N' : Type) (_ : Hermitian N'), Nonempty (Ultrapower N N' U) := by
  obtain ⟨M, _, π, s, t⟩ := exists_limit N l
  have u {a z} (h) : τ (π a) = z := tendsto_nhds_unique (t a) h
  obtain ⟨j, hj⟩ : ∃ j : N →⋆ₐ[ℂ] ℕ →ᵇ N, ∀ x n, j x n = x :=
    ⟨⟨⟨⟨⟨⟨const ℕ, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩, fun _ => rfl⟩, fun _ _ => rfl⟩
  have tj x : τ (π.comp j x) = τ x := u (by simp [hj])
  have (g : Perm Site) : ∃ f : (ℕ →ᵇ N) →⋆ₐ[ℂ] ℕ →ᵇ N, ∀ a n, f a n = move g (a n) := by
    refine ⟨⟨⟨⟨⟨⟨fun a => ofNormedAddCommGroupDiscrete (fun n => move g (a n)) ‖a‖ fun n => (StarAlgEquiv.norm_map _ _).trans_le (a.norm_coe_le_norm n),
      ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩, fun _ _ => rfl⟩ <;> intros <;> ext <;> simp [map_star]
  choose f hf using this
  have tf g a : τ (π (f g a)) = τ (π a) := u (by simpa [hf] using t a)
  choose F hF using fun g => exists_factor π s (π.comp (f g)) (tf g)
  obtain ⟨m, hm⟩ := exists_action F (s.forall.2 fun a => (hF ..).trans (congrArg π (by ext; simp [hf])))
    fun g h => s.forall.2 fun a => by simp only [hF, StarAlgHom.comp_apply]; congr 1; ext; simp only [hf, move_move]
  let _ : Moves M := { move := m }
  have mv g a : move g (π a) = π (f g a) := (hm ..).trans (hF ..)
  have mem {a : ℕ →ᵇ N} {S} (c : S.Countable) (h : ∀ n, a n ∈ alg S) : π a ∈ alg S :=
    ⟨S, le_rfl, c, fun g k => by rw [mv]; congr 1; ext n; rw [hf, move_fixed (h n) k]⟩
  have off {x : M} {S R} (h : x ∈ alg S) (c : R.Countable) (d : Disjoint S R) : ∃ a : ℕ →ᵇ N, π a = x ∧ ∀ n, a n ∈ alg Rᶜ := by
    obtain ⟨T, l, k, e⟩ := h
    obtain ⟨a, rfl⟩ := s x
    obtain ⟨g, k, o⟩ := exists_move_off_seq a k c (d.mono_left l)
    exact ⟨f g a, by rw [← mv, e g k], by simpa only [hf]⟩
  have two {S} {x y : M} (h : x ∈ alg S) (k : y ∈ alg Sᶜ) : ∃ (a b : ℕ →ᵇ N) (R : Set Site), π a = x ∧ π b = y ∧ ∀ n, a n ∈ alg R ∧ b n ∈ alg Rᶜ := by
    obtain ⟨T, l, c, e⟩ := k
    obtain ⟨a, ha, o⟩ := off h c (disjoint_compl_right.mono_right l)
    choose R l k o using fun n => exists_countable_alg (o n)
    obtain ⟨b, hb, p⟩ := off ⟨T, le_rfl, c, e⟩ (Set.countable_iUnion k) (disjoint_compl_right.mono_right (Set.iUnion_subset l))
    exact ⟨a, b, _, ha, hb, fun n => ⟨alg_mono (Set.subset_iUnion R n) (o n), p n⟩⟩
  let H : Hermitian M :=
    { τ_one := by simpa using tj 1
      τ_move g := s.forall.2 fun a => by rw [mv, tf]
      mem_univ := s.forall.2 fun a => by
        obtain ⟨S, c, h⟩ := exists_alg_family a
        exact (mem c h).imp fun T h => ⟨Set.subset_univ T, h.2⟩
      commute h k := by
        obtain ⟨a, b, R, rfl, rfl, o⟩ := two h k
        exact Commute.map (BoundedContinuousFunction.ext fun n => Hermitian.commute (o n).1 (o n).2) π
      τ_mul h k := by
        obtain ⟨a, b, R, rfl, rfl, o⟩ := two h k
        exact map_mul π a b ▸ u (((t a).mul (t b)).congr fun n => (Hermitian.τ_mul (o n).1 (o n).2).symm)
      symmetric g c k := by
        obtain ⟨w, p, o, e⟩ := Hermitian.symmetric (N := N) g c k
        refine ⟨π (j w), Unitary.map_mem (π.comp j) p, mem c (by simpa [hj]), s.forall.2 fun a => ?_⟩
        rw [mv, ← map_star π, ← map_mul, ← map_mul]; congr 1; ext; simp [hf, hj, e]
      not_scalar := (Hermitian.not_scalar (N := N)).elim fun x h => ⟨π.comp j x, fun e => h (injective_of_τ tj (by rwa [map_smul, map_one, ← tj]))⟩ }
  exact ⟨M, H, ⟨l, ⟨π.comp j, tj, fun g x => ((mv g (j x)).trans (congrArg π (by ext; simp [hf, hj]))).symm⟩, π, s,
    fun x => congrArg π (by ext; simp [hj]), t, fun g a b e => by rw [mv]; congr 1; ext; rw [e, hf]⟩⟩

end GaussianFoundations.Existence
