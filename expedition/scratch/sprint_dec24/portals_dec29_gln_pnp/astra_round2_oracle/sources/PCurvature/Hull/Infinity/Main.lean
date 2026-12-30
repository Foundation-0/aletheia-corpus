import PCurvature.Hull.Infinity.Transport
import PCurvature.Hull.Infinity.Numbers
import PCurvature.Hull.Infinity.Near
import PCurvature.Hull.Infinity.Compare.Main
import PCurvature.Hull.Steps.Main
import PCurvature.Hull.Unit.Main

noncomputable section
namespace PCurvatureTheory.Hull
open GaussianFoundations Filter Topology GaussianVarieties Setting Ground NumberField RankTwoForms.Planes Real
open Fintype (card)
variable {F Λ m σ γ α : Type} [Field F] [NumberField F] [IsGalois ℚ F] [Fintype Λ] [Fintype m] [Fintype σ] [DecidableEq σ] {φ : F →+* ℂ}

namespace Infinity

omit [IsGalois ℚ F] [Fintype m] in
theorem hull_mono (R : Recipe F m σ γ α) (e M) {a a' : ℝ} (l : a ≤ a') : R.hull e M a ≤ R.hull e M a' :=
  Submodule.map_mono <| Submodule.span_mono fun _ => And.imp (Steps.low_mono · (by gcongr)) (Steps.low_mono · (by gcongr))

variable [Ground] [Algebra F Qbar] (complex : ¬ComplexEmbedding.IsReal φ) (P : Params F γ α) (B : Board σ) {cut : τ → γ → ℕ}
  (r : ∀ c, B.M.Ratio (cut · c) (P.share c)) (R : Recipe F m σ γ α) (R' : Recipe F (Λ × m) σ γ α) {a a' s t θ : ℝ}

local notation "env" i:max => Env.mk 1 (cut i) (Params.const P i)

include r

theorem exists_spans (l : a < a') :
    ∃ b ∈ Set.Ioo a a', Steps.Spans B.frame (algebraMap F Qbar) (B.space m) (fun i => R.hull (env i) (B.M i) b) (P.hull R b B 1) := by
  obtain ⟨b, mem, h⟩ := Steps.exists_not_jumps (fun _ : Unit => (P.op R.test B 1).graph) (fun _ => B.pos.ne') l
  refine ⟨b, mem, ?_⟩
  have := B.linear
  simp only [Params.hull, ← P.op_mat B (φ := 1) (g := 1) (fun _ => rfl) r] at h ⊢
  exact Steps.spans_step _ _ _ _ (P.adm_mat B 1 r _) (P.adm_mat B 1 r _) ((B.M.ratio_scale.mul_const b).congr fun i => by simp; ring) (h ())

include complex in
theorem Graded.near {x : Λ → τ → F} {e} (h : Graded (.mk φ) x e) (l : a < a') (pos : 0 < θ) (lt : t < s)
    (sum : ∀ᶠ i in τ.𝒰, Near φ {∑ l, φ (x l i) • fun k => b ((l, k.1), k.2) | b ∈ R'.body φ (env i) (B.M i)}
      (R.hull (env i) (B.M i) a) (exp (-s * τ.N i)) (θ * B.width i)) (j) :
    ∀ᶠ i in τ.𝒰, Near φ {φ (x j i) • fun k => b ((j, k.1), k.2) | b ∈ R'.body φ (env i) (B.M i)}
      (R.hull (env i) (B.M i) a') (exp (-t * τ.N i)) (9 * (4 * loss Λ (card Λ) + 1) * θ * B.width i) := by
  obtain ⟨b, ⟨ab, ba⟩, spans⟩ := exists_spans P B r R l
  obtain ⟨u, tu, us⟩ := exists_between lt
  obtain ⟨u', tu, uu⟩ := exists_between tu
  let O (l : Λ) := R'.out.submatrix (l, ·) id
  let A l i := x l i • (env i).mat (B.M i) (O l)
  have eq {K : Type} [Field K] (f : F →+* K) (l i) : (A l i).map f = f (x l i) • ((env i).mat (B.M i) (O l)).map f := Matrix.ext fun _ _ => map_mul f _ _
  have adm (l) : Entries Adm fun i => (A l i).map (algebraMap F Qbar) := by simpa only [eq] using (P.adm_mat B 1 r _).smul (h.adm l)
  have op (l) : B.op (A l) = coeff (x l) • P.op (O l) B 1 := by
    simp only [Board.op, eq, op_scal _ _ _ (h.adm l) (P.adm_mat B 1 r _), ← P.op_mat B (φ := 1) (g := 1) (fun _ => rfl) r]
  have value (l i y) : ((A l i).map φ).mulVec y = φ (x l i) • fun k => (((env i).mat (B.M i) R'.out).map φ).mulVec y ((l, k.1), k.2) := by
    rw [eq, Matrix.smul_mulVec]; rfl
  have total {K : Type} [Field K] (f : F →+* K) (i) : (∑ l, A l i).map f = ∑ l, (A l i).map f := map_sum f.toAddMonoidHom.mapMatrix ..
  have deep := deep_of_near (A := (∑ l, A l ·)) (θ' := 2 * θ) (B.space _) (B.space _) complex (by simpa only [total] using Entries.sum fun l _ => adm l)
    (P.adm_mat B 1 r R'.test) spans (sum.mono fun i h => near_mono (s := 0) h (by
      rintro _ ⟨y, m, rfl⟩
      exact ⟨_, ⟨_, ⟨y, m, rfl⟩, rfl⟩, by simp [total, Matrix.sum_mulVec, value]⟩) (hull_mono R _ _ ab.le) (zero_add _).le le_rfl) us (by linarith)
  simp only [total, B.frame.op_sum _ _ fun l _ => adm l, op, P.op_mat B (φ := 1) (g := 1) (fun _ => rfl) r] at deep
  have term := h.of_descends (fun l => .op P (O l)) (.op P R'.test) (.hull P R b) (by linarith) uu deep j
  rw [← op, ← P.op_mat B (φ := 1) (g := 1) (fun _ => rfl) r] at term
  refine (near_of_deep _ _ complex (adm j) (P.adm_mat B 1 r _) spans term tu (by nlinarith [loss_pos Λ (card Λ)])).mono fun i h =>
    near_mono (s := 0) h ?_ (hull_mono R _ _ ba.le) (zero_add _).le le_rfl
  rintro _ ⟨_, ⟨y, m, rfl⟩, rfl⟩
  exact ⟨_, ⟨y, m, rfl⟩, by simp [value]⟩

end Infinity

open Infinity in
variable (F m σ) in
theorem wordsOne [Nonempty σ] (𝒰 : Ultrafilter ℕ) (top : (𝒰 : Filter ℕ) ≤ atTop) (complex : ¬ComplexEmbedding.IsReal φ) : WordsOne F m σ 𝒰 φ := by
  intro Λ _ c orth ε pos
  obtain ⟨δ, δ0, small⟩ := (((continuous_const_mul (card Λ * (18 * (4 * loss Λ (card Λ) + 1)))).tendsto' 0 0 (by simp)).eventually_lt_const pos).exists_gt
  refine ⟨δ, δ0, fun γ α share k slight M cut fits R R' a a' s t l lt => ?_⟩
  dsimp only
  intro sum
  obtain ⟨_, n, lim, ratio⟩ := exists_ground 𝒰 top
  let _ : Algebra F Qbar := (IsAlgClosed.lift (R := ℚ) (S := F) (M := Qbar)).toAlgebra
  obtain ⟨B, eq, r⟩ := fits.exists_board σ lim ratio
  let P : Params F γ α := ⟨share, (k <| n ·), slight.size lim ratio⟩
  obtain ⟨q, q0, dim⟩ : ∃ q > 0, B.width.Ratio (n · ^ card σ) q := by
    have := B.linear
    refine ⟨_, pow_pos (one_div_pos.2 B.pos) (card σ), ((ratio.div B.M.ratio_scale B.pos.ne').pow _).congr fun i => ?_⟩
    simp [B.width_eq, div_div_div_cancel_right₀, (τ.N_pos i).ne', div_pow]
  obtain ⟨g, g0, rfl⟩ : ∃ g > 0, t = s - 5 * g := ⟨(s - t) / 5, by linarith, by ring⟩
  obtain ⟨C, size⟩ := exists_norm_le (B.space _) (P.adm_mat B 1 r R'.out) φ
  obtain ⟨x, e, graded, near⟩ := exists_graded top lim ratio complex orth (C + s)
  have error : ∀ᶠ i in τ.𝒰, ∀ b ∈ R'.body φ ⟨1, cut (n i), k (n i)⟩ (B.M i), ∀ l,
      ‖(φ (x l i) • fun k : m × _ => b ((l, k.1), k.2)) - fun k => c l (n i) * b ((l, k.1), k.2)‖ ≤ exp (-(s - g) * τ.N i) := by
    filter_upwards [size, near] with i size near
    rintro _ ⟨y, m, rfl⟩ l
    refine (pi_norm_le_iff_of_nonneg (exp_nonneg _)).2 fun j => ?_
    grw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← sub_mul, norm_mul, near, norm_le_pi_norm, size y m.1, ← exp_add, ← add_mul]
    gcongr; linarith
  have terms := graded.near complex P B r R R' l (θ := 2 * δ * q) (s := s - 2 * g) (t := s - 3 * g) (by positivity) (by linarith) <| by
    filter_upwards [lim.eventually sum, eq, error, below_ratio (a := δ) (b := 2 * δ * q) dim (by nlinarith),
      below_ratio (a := -s) (b := -(s - g)) ratio (by linarith), mul_exp_le (a := -(s - g)) (b := -(s - 2 * g)) (card Λ + 1) (by linarith)]
      with i sum eq error dim depth le
    rw [← eq] at sum
    refine near_mono (s := card Λ * exp (-(s - g) * τ.N i)) sum ?_ le_rfl (by grw [depth, ← le]; simp [add_mul]) (by simpa using dim)
    rintro _ ⟨b, m, rfl⟩
    exact ⟨_, ⟨b, m, rfl⟩, by grw [← Finset.sum_sub_distrib, norm_sum_le_of_le _ fun l _ => error b m l]; simp⟩
  refine Ultrafilter.frequently_iff_eventually.1 (lim.frequently (Eventually.frequently ?_))
  filter_upwards [eventually_all.2 terms, eq, error, above_ratio (a := ε) (b := card Λ * (9 * (4 * loss Λ (card Λ) + 1) * (2 * δ * q))) dim (by nlinarith),
    above_ratio (a := -(s - 5 * g)) (b := -(s - 4 * g)) ratio (by linarith), mul_exp_le (a := -(s - 3 * g)) (b := -(s - 4 * g)) 2 (by linarith)]
    with i terms eq error dim depth le
  rw [← eq]
  refine near_mono (s := exp (-(s - 3 * g) * τ.N i)) (near_iUnion terms) ?_ le_rfl (by grw [← two_mul, le, ← depth]; rfl) (by simpa [mul_assoc] using dim)
  rintro _ ⟨b, m, l, rfl⟩
  exact ⟨_, Set.mem_iUnion.2 ⟨l, b, m, rfl⟩, by grw [norm_sub_rev, error b m l]; gcongr; linarith⟩

end PCurvatureTheory.Hull
