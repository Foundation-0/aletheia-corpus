import PCurvature.Hull.Lengths.Conjugates
import PCurvature.Hull.Steps.Main
import PCurvature.Hull.Unit.Main
import PCurvature.Hull.Words.Scales

noncomputable section
namespace PCurvatureTheory.Hull
open GaussianFoundations GaussianFoundations.Galois Filter Topology NumberField GaussianVarieties RankTwoForms.Planes Setting Ground Steps
open GaussianFoundations.Motives (GalQ)
variable {F m σ γ α : Type} [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] [Fintype m]

namespace Lengths
variable [Ground]

theorem transfer {𝒰 : Ultrafilter ℕ} {n : τ → ℕ} (lim : Tendsto n τ.𝒰 𝒰) {p : ℕ → Prop} (h : ∀ᶠ i in τ.𝒰, p (n i)) : ∀ᶠ N in 𝒰, p N :=
  (lim.frequently h.frequently).eventually

theorem le_add_of_tendsto {a b u v : τ → ℝ} {x y z ε : ℝ} (ha : Tendsto (fun i => a i / u i) τ.𝒰 (𝓝 x)) (hb : Tendsto (fun i => b i / u i) τ.𝒰 (𝓝 y))
    (hv : Tendsto (fun i => v i / u i) τ.𝒰 (𝓝 z)) (l : x ≤ y) (p : 0 < ε * z) (pos : ∀ i, 0 < u i) : ∀ᶠ i in τ.𝒰, a i ≤ b i + ε * v i :=
  (ha.eventually_lt (hb.add (hv.const_mul ε)) (by linarith)).mono fun i h => (div_le_div_iff_of_pos_right (pos i)).1 (by linear_combination h)

theorem exists_spans_hull [Algebra F Qbar] (P : Params F γ α) (R : Recipe F m σ γ α) (B : Board σ) {cut : τ → γ → ℕ} {φ g} (lift : Lifts φ g)
    (r : ∀ c, B.M.Ratio (cut · c) (P.share c)) (a : ℝ) :
    ∃ X, Spans B.frame (algebraMap F Qbar) (B.space m) (fun i => R.hull ⟨φ, cut i, P.const i⟩ (B.M i) a) X ∧
      (∀ a' < a, P.hull R a' B g ≤ X) ∧ X ≤ P.hull R a B g ∧ Bdl (P.hull R a B g) := by
  obtain ⟨X, h, l, l'⟩ := exists_spans B.frame (B.space _) (B.space _) (B.space m) (P.adm_mat B φ r R.test) (P.adm_mat B φ r R.out) (s := fun i => a * B.M i)
    ((B.M.ratio_scale.mul_const a).congr fun i => by rw [Width.N_val]; ring)
  obtain ⟨D, -, d⟩ := matrices.exists_size (P.adm_mat B φ r R.out)
  simp only [Params.hull, ← P.op_mat B lift r]
  exact ⟨X, h, fun _ k => l _ (mul_lt_mul_of_pos_left k B.pos), l', (B.frame.mor _ _ d).bundle_image (Class.map _ (Rules.subbundle_peak ..))⟩

end Lengths
open Lengths
variable (F m σ) [Nonempty σ] (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop)
include h𝒰

theorem wordsTwo : WordsTwo F m σ 𝒰 := by
  intro γ α share k slight M cut fits R a a' lt φ ε pos
  obtain ⟨_, n, lim, one⟩ := exists_ground 𝒰 h𝒰
  let _ : Algebra F Qbar := (IsAlgClosed.lift (R := ℚ)).toRingHom.toAlgebra
  let P : Params F γ α := ⟨share, fun i => k (n i), slight.size lim one⟩
  obtain ⟨B, eq, r⟩ := fits.exists_board σ lim one
  obtain ⟨g, lift⟩ := exists_lift φ
  obtain ⟨X, x, -, l, b⟩ := exists_spans_hull P R B (φ := 1) (g := 1) (fun _ => rfl) r a
  obtain ⟨Y, y, l', -⟩ := exists_spans_hull P R B lift r a'
  have d := Descends.hull P R a
  have t := B.pos
  have vol : Tendsto (fun i => (n i : ℝ) ^ Fintype.card σ / B.width i) τ.𝒰 (𝓝 _) := ((one.div B.M.ratio_scale t.ne').pow (Fintype.card σ)).congr fun i => by
    rw [Pi.div_apply, div_div_div_cancel_right₀ (Width.cast_pos _ i).ne', B.width_eq, div_pow, Nat.cast_pow]
  refine ⟨transfer lim ?_, fun Λ _ f β z s p => transfer lim ?_⟩
  · filter_upwards [eq, le_add_of_tendsto (ε := ε) x.ratio y.ratio vol ((rk_mono l).trans ((d.rk_eq B 1 B g).trans_le (rk_mono (l' a lt))))
      (by positivity) B.width.cast_pos] with i e h
    rwa [e] at h
  have r : (Width.N τ).Ratio (fun i => ⌊s * n i⌋₊) s := by
    have big := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (lim.mono_right h𝒰)
    exact mul_one s ▸ (((tendsto_nat_floor_mul_div_atTop p.le).comp big).mul one).congr' ((big.eventually_gt_atTop 0).mono fun i h => by
      simpa using div_mul_div_cancel₀ h.ne')
  have v (β : 𝓞 F) : 0 ≤ s • zeros matrices (algebraMap F Qbar) β := infty_inf_zeros matrices _ β le_rfl p.le ▸ inf_le_right
  have x := tendsto_length (B.space Λ) x z p r (size_onJets B f).adm
  have y := tendsto_length (B.space Λ) y ((smul_ne_zero_iff_ne φ).2 z) p r (size_onJets B f).adm
  simp only [div_div] at x y
  filter_upwards [eq, le_add_of_tendsto (ε := ε) x y ((one.mul vol).congr fun _ => div_mul_div_comm ..)
    (mul_le_mul_of_nonneg_left ((lenOf_mono (v β) l).trans ((lenOf_conj B d b f p lift z).ge.trans (lenOf_mono (v (φ • β)) (l' a lt)))) (by simp))
    (by positivity) fun i => mul_pos ((Width.N τ).cast_pos i) (B.width.cast_pos i)] with i e h
  rwa [← e, pow_succ']

theorem wordsScales : WordsScales F m σ 𝒰 := by
  intro γ α share k M M' cut cut' fits fits' R a a' lt ε pos
  obtain ⟨_, n, lim, one⟩ := exists_ground 𝒰 h𝒰
  let _ : Algebra F Qbar := (IsAlgClosed.lift (R := ℚ)).toRingHom.toAlgebra
  let P : Params F γ α := ⟨share, fun _ => k, fun _ => .const _⟩
  obtain ⟨B, eq, r⟩ := fits.exists_board σ lim one
  obtain ⟨B', eq', r'⟩ := fits'.exists_board σ lim one
  choose X x _ l _ using fun b => exists_spans_hull P (R b) B (φ := 1) (g := 1) (fun _ => rfl) r (a b)
  choose Y y l' _ using fun b => exists_spans_hull P (R b) B' (φ := 1) (g := 1) (fun _ => rfl) r' (a' b)
  have d b := Descends.hull P (R b) (a b)
  have := (rk_mono (sup_le_sup (l true) (l false))).trans
    ((((d true).sup (d false)).rk_eq B 1 B' 1).trans_le (rk_mono (sup_le_sup (l' _ _ (lt _)) (l' _ _ (lt _)))))
  refine transfer lim ?_
  filter_upwards [eq, eq', ((x true).rep.sup (x false).rep).ratio.eventually_lt (((y true).rep.sup (y false).rep).ratio.add_const ε) (by linarith)] with i e e' h
  rw [← e, ← e', iSup_bool_eq, iSup_bool_eq]
  rw [← extend_sup, ← extend_sup] at h
  simpa [Board.width_eq] using h.le

end PCurvatureTheory.Hull
