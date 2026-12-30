import PCurvature.ConjugateConnections.GeometricSpaces.JetsOfRows
import PCurvature.ConjugateConnections.Basic
import PCurvature.Hull.Use.Combo

noncomputable section
namespace PCurvatureTheory.Conjugate.Geometric
open Polynomial Matrix Filter Real Hull Module
open scoped PowerSeries
open Fintype (card)

variable {F μ m κ : Type} [Field F] [NumberField F] [Fintype μ] [DecidableEq μ] [Fintype m] [Fintype κ] [DecidableEq κ]

def space (α : F) (E : Matrix μ m F⟦X⟧) (J : Matrix μ κ F⟦X⟧) (N W : ℕ) : Submodule F (m × Fin W → F) :=
  .span F {v | ∃ h : μ → F[X], (∀ i, (h i).degree < N) ∧ cut N (rowAt α J h) = 0 ∧ v = cut W (rowAt 0 E h)}

def Good (E : Matrix μ m F⟦X⟧) (J : Matrix μ κ F⟦X⟧) : Prop :=
  (∀ i j, E i j ∈ gSeries F) ∧ (∀ i j, J i j ∈ gSeries F) ∧ ∃ J' : Matrix κ μ F⟦X⟧, (∀ i j, J' i j ∈ gSeries F) ∧ J' * J = 1

def Inside (α : ℂ) (E : Matrix μ m ℂ⟦X⟧) (J : Matrix μ κ ℂ⟦X⟧) (N W : ℕ) (r : ℝ) (S : Set (m × Fin W → ℂ)) : Prop :=
  ∀ h : μ → ℂ[X], (∀ i, Size N (exp (-N)) (h i)) → cut N (rowAt α J h) = 0 → ∃ x ∈ S, ‖x - cut W (rowAt 0 E h)‖ ≤ r

def Outside (q : ℂ[X]) (α : ℂ) (E : Matrix μ m ℂ⟦X⟧) (J : Matrix μ κ ℂ⟦X⟧) (N d W : ℕ) (r : ℝ) (S : Set (m × Fin W → ℂ)) : Prop :=
  ∃ n ≤ d, ∀ x ∈ S, ∃ h : μ → ℂ[X], (∀ i, (h i).natDegree ≤ N + d) ∧
    ‖x - cut W (((q : ℂ⟦X⟧) ^ n)⁻¹ • rowAt 0 E h)‖ ≤ r ∧ ‖cut (N - d) (rowAt α J h)‖ ≤ r

variable {E : Matrix μ m F⟦X⟧} {J : Matrix μ κ F⟦X⟧} {K : Matrix μ μ F⟦X⟧}

theorem map_output (e : F →+* ℂ) (α : F) {N W : ℕ} (x) : e ∘ cut W (rowAt 0 E (gen α K N x)) =
    cut W (rowAt 0 (E.map (PowerSeries.map e)) (gen (e α) (K.map (PowerSeries.map e)) N x)) := by
  rw [← cut_rowAt_map, gen_map, map_zero]

theorem exists_low (hE : ∀ i j, E i j ∈ gSeries F) (hK : ∀ i j, K i j ∈ gSeries F) (α : F) (w : ℕ) : ∃ D : ℕ → ℕ, (∀ N, 0 < D N) ∧ HasExponentialGrowth (D ·) ∧
    ∀ᶠ a : ℝ in atTop, ∀ᶠ N : ℕ in atTop, ∀ x, Low (exp (a * N)) ((D N : F) • cut (w * N) (rowAt 0 E (gen α K N x))) := by
  choose C₁ D₁ p₁ le₁ h₁ using SmallDenominators.exists_common fun i : μ × m => (hE i.1 i.2).1
  choose C₂ D₂ p₂ le₂ h₂ using SmallDenominators.exists_common fun i : μ × μ => (hK i.1 i.2).1
  obtain ⟨d, hd, hα⟩ := Fund.exists_denominator {α} fun z _ => (IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 (.of_finite ℚ z)
  have hD : HasExponentialGrowth fun N => (D₁ (w * N) * (D₂ N * d ^ N) : ℕ) := (((HasExponentialGrowth.pow C₁).comp w).mul ((HasExponentialGrowth.pow C₂).mul (.pow d))).mono fun N => by
    norm_cast; grw [le₁, le₂]
  refine ⟨_, fun N => by simp [p₁, p₂, hd], hD, ?_⟩
  have int (N x i l) : IsIntegral ℤ ((D₂ N * d ^ N : F) * (gen α K N x i).coeff l) := by
    rw [gen, coeff_back, Finset.mul_sum]
    refine .sum _ fun k _ => ?_
    simp only [cut_apply, Pi.smul_apply, smul_eq_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs
    swap; · simp [isIntegral_zero]
    rw [← pow_sub_mul_pow (d : F) (show k - l ≤ N by omega)]
    convert ((h₂ N (x.1, i) (k - x.2) (by omega)).mul ((hα α (by simp)).neg.pow (k - l))).mul
      (isIntegral_natCast (d ^ (N - (k - l)) * (k : ℕ).choose l)) using 1
    push_cast; ring
  filter_upwards [eventually_all.2 fun φ : F →+* ℂ => (hD.mul (((exponential_total_of_converges (A := K.map (PowerSeries.map φ)) fun i j => (hK i j).2 φ).mul
    (exponential_spread (φ α))).mul ((exponential_total_of_converges (A := E.map (PowerSeries.map φ)) fun i j => (hE i j).2 φ).comp w))).le] with a ha
  filter_upwards [eventually_all.2 ha] with N le x k
  constructor
  · simp only [Pi.smul_apply, smul_eq_mul, cut_apply, rowAt_apply, map_sum, PowerSeries.coeff_mul, Finset.mul_sum]
    refine .sum _ fun i _ => .sum _ fun l hl => ?_
    convert (int N x i l.1).mul (h₁ _ (i, k.1) l.2 ((Finset.HasAntidiagonal.antidiagonal.snd_le hl).trans_lt k.2.2)) using 1
    simp; ring
  refine (NumberField.canonicalEmbedding.norm_le_iff ..).2 fun φ => le_trans ?_ (le φ)
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_natCast]
  refine norm_mul_le_of_le (Complex.norm_natCast _).le ((norm_le_pi_norm (φ ∘ _) k).trans ?_)
  rw [map_output]
  exact norm_cut_rowAt (mul_nonneg (total_nonneg ..) (spread_nonneg ..)) (norm_coeff_gen _ x)

theorem Good.le_hull (h : Good E J) (e : F →+* ℂ) (α : F) (w : ℕ) : ∀ᶠ a : ℝ in atTop, ∀ᶠ N : ℕ in atTop, ∀ (L : ℝ) S,
    Inside (e α) (E.map (PowerSeries.map e)) (J.map (PowerSeries.map e)) N (w * N) (exp (-L * N)) S →
      space α E J N (w * N) ≤ hull e (conv S) L a N := by
  obtain ⟨hE, hJ, J', hJ', inv⟩ := h
  obtain ⟨K, eq⟩ : ∃ K, K = 1 - J * J' := ⟨_, rfl⟩
  have hK (i j) : K i j ∈ gSeries F :=
    eq ▸ sub_mem (ite_mem.2 ⟨fun _ => one_mem _, fun _ => zero_mem _⟩) (sum_mem fun _ _ => mul_mem (hJ ..) (hJ' ..))
  have ker : K * J = 0 := by simp [eq, Matrix.sub_mul, Matrix.mul_assoc, inv]
  obtain ⟨D, pos, hD, low⟩ := exists_low hE hK α w
  filter_upwards [low, ((hD.mul ((exponential_total_of_converges (A := K.map (PowerSeries.map e)) fun i j => (hK i j).2 e).mul (exponential_spread (e α)))).mul
    (.pow (exp 1))).le] with a low le
  filter_upwards [low, le] with N low le L S hS
  refine Submodule.span_le.2 ?_
  rintro _ ⟨h, deg, h0, rfl⟩
  refine (Submodule.span_le (p := (hull e (conv S) L a N).comap (cut (w * N) ∘ₗ rowAt 0 E))).2 ?_ (mem_span_gen eq deg h0)
  rintro _ ⟨x, rfl⟩
  obtain ⟨b, mem, near⟩ := hS (((D N / exp (a * N) : ℝ) : ℂ) • gen (e α) (K.map (PowerSeries.map e)) N x)
    (fun i => ⟨(natDegree_smul_le ..).trans (natDegree_le_of_degree_le (degree_back ..).le), fun l => by
      rw [Pi.smul_apply, coeff_smul, norm_smul, Complex.norm_of_nonneg (by positivity), exp_neg]
      grw [norm_coeff_gen]
      rw [exp_one_pow] at le
      rw [div_mul_eq_mul_div, div_le_iff₀ (exp_pos _), le_inv_mul_iff₀' (exp_pos _)]
      linarith⟩)
    (by rw [map_smul, map_smul, gen_map, cut_rowAt_map, cut_rowAt_gen ker]; simp)
  refine (Submodule.smul_mem_iff (hull e (conv S) L a N) (Nat.cast_ne_zero (R := F).2 (pos N).ne')).1 (Submodule.subset_span ⟨low x, b, .mem mem, ?_⟩)
  rw [sub_eq_add_neg a, add_mul, exp_add]
  grw [← near, ← norm_smul_of_nonneg (exp_nonneg _), norm_sub_rev, map_smul, map_smul, ← map_output]
  refine (congrArg _ (_root_.funext fun k => ?_)).le
  simp [-cut_apply]
  field_simp

theorem exists_extra {V X I : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X] [Fintype I] (Φ : V →ₗ[ℂ] X) (ψ : I → V →ₗ[ℂ] ℂ)
    (U : Submodule ℂ V) (Z : Submodule ℂ X) (h : ∀ v ∈ U, (∀ i, ψ i v = 0) → Φ v ∈ Z) :
    ∃ E : Submodule ℂ X, finrank ℂ E ≤ card I ∧ ∀ v ∈ U, Φ v ∈ Z ⊔ E := by
  let f := LinearMap.pi ψ ∘ₗ U.subtype
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  refine ⟨(Φ ∘ₗ U.subtype ∘ₗ s).range, (LinearMap.finrank_range_le _).trans ((Submodule.finrank_le _).trans (by simp)), fun v hv => ?_⟩
  let y := f.rangeRestrict ⟨v, hv⟩
  refine Submodule.mem_sup.2 ⟨_, h (v - s y) (sub_mem hv (s y).2) fun i => ?_, _, ⟨y, rfl⟩, by simp⟩
  rw [map_sub, sub_eq_zero]
  exact congr(($hs y).1 i).symm

theorem Good.near (h : Good E J) (e : F →+* ℂ) {q : ℂ[X]} {α : F} (h0 : q.eval 0 ≠ 0) (hα : q.eval (e α) ≠ 0) (w : ℕ) : ∃ B, HasExponentialGrowth B ∧
    ∀ N, ∀ d ≤ N, ∀ r S, Outside q (e α) (E.map (PowerSeries.map e)) (J.map (PowerSeries.map e)) N d (w * N) r S →
      Near e S (space α E J N (w * N)) (r * B N) ((card μ * q.natDegree + card μ + card κ) * (d + 1) : ℕ) := by
  obtain ⟨hE, -, J', hJ', inv⟩ := h
  obtain ⟨B, hB, le⟩ := exists_mass_inv h0 w
  let A := E.map (PowerSeries.map e)
  let P := J.map (PowerSeries.map e)
  let P' := J'.map (PowerSeries.map e)
  refine ⟨_, (HasExponentialGrowth.const 1).add ((((exponential_total_of_converges (A := P') fun i j => (hJ' i j).2 e).mul (exponential_spread (e α))).mul
    ((exponential_total_of_converges (A := A) fun i j => (hE i j).2 e).comp w)).mul hB), fun N d hd r S ⟨n, hn, hS⟩ => ?_⟩
  let pb := AdjoinRoot.powerBasis (pow_ne_zero n (show q ≠ 0 by rintro rfl; simp at h0))
  let Φ := cut (w * N) ∘ₗ (((q : ℂ⟦X⟧) ^ n)⁻¹ • rowAt 0 A)
  refine (exists_extra Φ (I := μ × Fin pb.dim ⊕ μ × Fin (d + 1) ⊕ κ × Fin d)
    (Sum.elim (fun i => pb.basis.coord i.2 ∘ₗ (AdjoinRoot.mkₐ _).toLinearMap ∘ₗ .proj i.1)
      (Sum.elim (fun i => lcoeff ℂ (N + i.2) ∘ₗ .proj i.1) fun i => PowerSeries.coeff (N - d + i.2) ∘ₗ .proj i.1 ∘ₗ rowAt (e α) P))
    (.pi .univ (fun _ => degreeLE ℂ (N + d : ℕ)) ⊓ (cut (N - d) ∘ₗ rowAt (e α) P).ker)
    (.span ℂ ((e ∘ ·) '' (space α E J N (w * N) : Set (m × Fin (w * N) → F)))) fun h ⟨deg, ker⟩ hψ => ?_).imp fun X ⟨dim, hX⟩ => ⟨?_, fun x hx => ?_⟩
  ·
    choose g hg using fun i => AdjoinRoot.mk_eq_zero (g := h i).1 (pb.basis.forall_coord_eq_zero_iff.1 fun k => hψ (.inl (i, k)))
    have low (i) : (h i).degree < N := (degree_lt_iff_coeff_zero ..).2 fun l hl => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
      by_cases hk : k < d + 1
      exacts [hψ (.inr (.inl (i, ⟨k, hk⟩))), coeff_eq_zero_of_degree_lt ((mem_degreeLE.1 (deg i trivial)).trans_lt (by norm_cast; omega))]
    have van (j) : PowerSeries.X ^ N ∣ rowAt (e α) P h j := PowerSeries.X_pow_dvd_iff.2 fun l hl => by
      obtain lt | le := lt_or_ge l (N - d)
      · exact congr_fun ker (j, ⟨l, lt⟩)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
      exact hψ (.inr (.inr (j, ⟨k, by omega⟩)))
    obtain rfl : h = q ^ n • g := funext hg
    have : Φ (q ^ n • g) = (cut (w * N) ∘ₗ rowAt 0 A) g := by
      simp [Φ, rowAt_smul, smul_smul, PowerSeries.inv_mul_cancel ((q : ℂ⟦X⟧) ^ n) (by simp [coeff_zero_eq_eval_zero, h0])]
    rw [this, ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ (mem_span_gen (α := e α) (N := N) (K := (1 - J * J').map (PowerSeries.map e)) (J := P) (J' := P')
      (by simp [P, P', Matrix.map_sub]) (fun i => lt_of_le_of_lt ?_ (low i)) (cut_eq_zero.2 fun j => ?_))
    · rintro _ ⟨x, rfl⟩
      exact Submodule.subset_span ⟨_, Submodule.subset_span
        ⟨gen α (1 - J * J') N x, degree_back _, cut_rowAt_gen (by simp [Matrix.sub_mul, Matrix.mul_assoc, inv]) x, rfl⟩, map_output e α x⟩
    · exact (degree_le_mul_left _ (pow_ne_zero n (show q ≠ 0 by rintro rfl; simp at h0))).trans (by rw [mul_comm]; rfl)
    · rw [rowAt_smul] at van
      exact (IsUnit.dvd_mul_left (by simp [PowerSeries.isUnit_iff_constantCoeff, hα])).1 (van j)
  · refine Nat.cast_le.2 (dim.trans ?_)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    grw [show pb.dim = n * q.natDegree from natDegree_pow .., hn]
    nlinarith [(card μ * q.natDegree).zero_le]
  obtain ⟨h, deg, near, tiny⟩ := hS x hx
  have hr := (norm_nonneg _).trans tiny
  let δ := back (e α) (N - d) (cut (N - d) (rowAt (e α) P h ᵥ* P'))
  refine ⟨_, hX (h - δ) ⟨sub_mem (fun i _ => mem_degreeLE.2 (degree_le_of_natDegree_le (deg i))) fun i _ => mem_degreeLE.2
    ((degree_back ..).le.trans (by norm_cast; omega)), by simp [δ, cut_rowAt_back, P, P', ← Matrix.map_mul, inv]⟩, ?_⟩
  have := total_nonneg N P'
  have := total_nonneg (w * N) A
  have := spread_nonneg (e α) N
  have small (i l) : ‖(δ i).coeff l‖ ≤ r * total N P' * spread (e α) N := by
    refine (norm_coeff_back ..).trans (mul_le_mul ((norm_cut_vecMul _).trans (mul_le_mul tiny ?_ (total_nonneg ..) hr)) ?_ (spread_nonneg ..) (by positivity))
    · unfold total mass; gcongr; omega
    · unfold spread; gcongr <;> simp
  have : ‖Φ δ‖ ≤ r * total N P' * spread (e α) N * total (w * N) A * B N :=
    (norm_cut_smul ..).trans (mul_le_mul (norm_cut_rowAt (by positivity) small) (le N n (hn.trans hd)) (mass_nonneg ..) (by positivity))
  rw [map_sub, ← sub_add]
  exact (norm_add_le_of_le near this).trans_eq (by ring)

end PCurvatureTheory.Conjugate.Geometric
