import GaussianModel.AllRanks.ShtukaField.FarPoints
import GaussianModel.AllRanks.ShtukaField.LatticeEquidistribution
import GaussianModel.AllRanks.ShtukaField.FrameComparison
import GaussianModel.AllRanks.AmbientModel.FrameIndependence

noncomputable section
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology Grand Grand.𝔸 Matrix Grand.Far
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {R : (τ → Qbar) → Prop} {Q Q' : Width τ} {L Ω : Lin} {n : ℕ} {I α β : Type} {w c ε : ℝ}

namespace RankTwoForms.Planes.Acts
variable (𝒜 : Acts Q R Ω) {S : Finset α} {s : α → Qbar} {ψ : α → ℝ}

theorem model_image [DecidableEq α] {e : β → α} {T : Finset β} (i : Set.InjOn e T) :
    𝒜.model w (T.image e) s ψ = 𝒜.model w T (fun t => s (e t)) fun t => ψ (e t) :=
  congrArg (𝒜.multiples Unit w) (funext fun _ => Finset.prod_image i)

theorem rankExcess_model_mul_le [PolyClosed R] [Q.Linear] [Ranked Ω] (p : ∀ t ∈ S, Powers R (s t)) (z : 0 ≤ c) (l : c ≤ 1) (o : w ≤ 1) :
    exc (𝒜.model w S s ψ) (𝒜.model (c * w) S s (c * ψ ·)) ≤ 1 - c ∧ exc (𝒜.model (c * w) S s (c * ψ ·)) (𝒜.model w S s ψ) ≤ 1 - c := by
  have e (t) : max (c * ψ t) 0 = c * max (ψ t) 0 := by rw [mul_max_of_nonneg _ _ z, mul_zero]
  have : 𝒜.model w S s ψ ⊔ 𝒜.model (c * w) S s (c * ψ ·) ≤ 𝒜.model (max w 0) S s (c * ψ ·) := by
    refine sup_le ?_ (𝒜.model_mono p (by nlinarith [le_max_left w 0, le_max_right w 0]) fun _ _ => le_rfl)
    rw [← 𝒜.model_max, ← 𝒜.model_max (ψ := (c * ψ ·))]
    exact 𝒜.model_mono p le_sup_left fun t _ => (e t).trans_le (mul_le_of_le_one_left le_sup_right l)
  have := rk_mono this
  rw [exc, exc, sup_comm (𝒜.model (c * w) ..)]
  simp only [𝒜.rk_model_eq p, e, ← Finset.mul_sum, min_eq_left o, min_eq_left (show c * w ≤ 1 by nlinarith), min_eq_left (max_le o zero_le_one)] at this ⊢
  have m : 0 ≤ ∑ t ∈ S, max (ψ t) 0 := by positivity
  generalize ∑ t ∈ S, max (ψ t) 0 = M at *
  have k : max (max w 0 - c * M) 0 ≤ 1 - c + max (c * w - c * M) 0 := by
    rcases le_total w 0 with h | h <;> simp only [max_eq_left, max_eq_right, h, max_le_iff] <;> constructor <;>
      nlinarith [le_max_left (c * w - c * M) 0, le_max_right (c * w - c * M) 0]
  have : max (c * w - c * M) 0 ≤ max (w - M) 0 := max_le (by nlinarith [le_max_left (w - M) 0, le_max_right (w - M) 0]) le_sup_right
  constructor <;> linarith

end RankTwoForms.Planes.Acts

namespace Grand

theorem Ordinary.Frame.akin_model [PolyClosed R] [Q.Linear] [Q'.Linear] [Tensor Ω] {𝓜 : Ordinary R Ω} (F : 𝓜.Frame Q) (F' : 𝓜.Frame Q') (z : 0 < Q.scale)
    (z' : 0 < Q'.scale) (w : I → ℝ) {S : I → Finset α} {s : I → α → Qbar} (ψ : I → α → ℝ) (p : ∀ i, ∀ t ∈ S i, Powers R (s i t)) :
    Akin (2 * |Q.scale.log - Q'.scale.log|) (fun i => F.model (w i) (S i) (s i) (ψ i)) fun i => F'.model (w i) (S i) (s i) (ψ i) := by
  wlog l : Q.scale ≤ Q'.scale generalizing Q Q'
  · rw [abs_sub_comm]; exact (this F' F z' z (le_of_not_ge l)).symm
  wlog o : ∀ i, w i ≤ 1 generalizing w
  · simpa only [Acts.model, Acts.multiples_min_one] using this (fun i => min (w i) 1) (by simp)
  wlog d : Disjoint F.sites F'.sites generalizing F'
  · obtain ⟨g, d⟩ := Site.exists_disjoint F'.finite.countable F.finite.countable
    refine (this (F'.move g) (by simpa using d)).trans_alike ?_
    simpa only [move, Acts.map_model] using Alike.perm g _
  have r : Q'.Ratio Q (Q.scale / Q'.scale) := (Tendsto.div Q.ratio_scale Q'.ratio_scale z'.ne').congr fun i =>
    div_div_div_cancel_right₀ (Nat.cast_ne_zero.2 (τ.N_pos i).ne') ..
  have c := (div_le_one z').2 l
  have b := Real.log_le_sub_one_of_pos (div_pos z z')
  rw [Real.log_div z.ne' z'.ne'] at b
  obtain ⟨u, bij, -, e⟩ := F.exists_rescale F' d r c
  have h := (Alike.image bij fun i => F.model (w i) (S i) (s i) (ψ i) ⊓ F'.polys Unit (Q.scale / Q'.scale)).symm
  simp only [e _ _ _ _ (o _) (p _)] at h
  have k (i : I) := F'.rankExcess_model_mul_le (ψ := ψ i) (p i) (div_pos z z').le c (o i)
  refine ((Akin.of_dist (ε := 1 - Q.scale / Q'.scale) fun i => ?_).trans (h.trans_akin ⟨.of_excess_le (k · |>.2), .of_excess_le (k · |>.1)⟩)).mono ?_
  · simpa [dist_comm ⊤, dist_of_le le_top, F'.rk_polys (κ := Unit) (div_pos z z').le (by simpa using c)] using
      dist_inf_inf (F.model (w i) (S i) (s i) (ψ i)) ⊤ (F.model (w i) (S i) (s i) (ψ i)) (F'.polys Unit (Q.scale / Q'.scale))
  · linarith [neg_le_abs (Q.scale.log - Q'.scale.log)]

@[simps] def Far.Cond.shift (v : Fin n → 𝔸) (l : Cond n) : Cond n := (l.1.shift v, l.2)

@[simp] theorem Far.Cond.shift_zero (l : Cond n) : l.shift 0 = l := by simp [Cond.shift]

namespace FarPoint
variable (x : FarPoint n) (𝒜 : Acts Q R Ω) {l l' : Cond n}

theorem site_add (s t) : x.site (s + t) = x.site s + x.site t := by simp [site, add_mul, Finset.sum_add_distrib]
theorem site_sub (s t) : x.site (s - t) = x.site s - x.site t := by simp [site, sub_mul]
theorem site_smul (a : ℚ) (t) : x.site (a • t) = a * x.site t := by simp [site, Finset.mul_sum, mul_assoc]
theorem site_int (g) (α : Fin n → ℤ) (t) : site ⟨g, (α ·)⟩ t = ((α ·) ⬝ᵥ t : ℚ) := by simp [site, dotProduct, mul_comm]

variable (R) in
def Integral (ψ : ContinuousProfile n) : Prop := ∀ t ∈ vectors x.g ψ, Powers R (x.site t)

@[simp] theorem integral_adm (ψ : ContinuousProfile n) : x.Integral (Adm (τ := τ)) ψ := fun _ _ => by simp

theorem frame_eq {S : Finset (Fin n → ℚ)} (h : ∀ t, l.1 (address x.g t) ≠ 0 → t ∈ S) :
    x.frame 𝒜 w l = 𝒜.model (l.2 / w) S x.site fun t => l.1 (address x.g t) / (w * density x.g) :=
  𝒜.model_subset (fun t m => h t (mem_vectors.1 m)) (by simp +contextual)

theorem frame_move (h : GL (Fin n) 𝔸) : x.frame 𝒜 (absDet h * w) (l.move h) = frame ⟨h⁻¹ * x.g, x.α⟩ 𝒜 w l := by
  rw [x.frame_eq 𝒜 (S := vectors (h⁻¹ * x.g) l.1) (by simp [address_mul]), frame]
  simp only [Cond.move_fst, Cond.move_snd, ContinuousProfile.move_apply, address_mul, density_mul, density_inv, mul_div_mul_left _ _ (absDet_pos h).ne', mul_assoc,
    mul_left_comm]; rfl

theorem frame_mul_rat (γ : GL (Fin n) ℚ) : frame ⟨x.g * ratGL γ, x.α ᵥ* γ.1.map (↑)⟩ 𝒜 w l = x.frame 𝒜 w l := by
  have e (t) : x.site (γ.1 *ᵥ t) = site ⟨x.g * ratGL γ, x.α ᵥ* γ.1.map (↑)⟩ t := by
    simp only [site, mulVec, vecMul, dotProduct, Rat.cast_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; congr! 2; simp; ring
  rw [x.frame_eq 𝒜 (S := (vectors (x.g * ratGL γ) l.1).image (γ.1 *ᵥ ·)) fun t h => Finset.mem_image.2 ⟨γ⁻¹.1 *ᵥ t, by simpa [address_mul_rat]⟩,
    𝒜.model_image (mulVec_injective_of_isUnit γ.isUnit).injOn]
  simp [frame, e, address_mul_rat, density]

variable [PolyClosed R] [Q.Linear] [Tensor Ω]

theorem rk_frame (p : 0 < w) (h : x.Integral R l.1) : rk (x.frame 𝒜 w l) = max (min l.2 w - degree x.g l.1) 0 / w := by
  rw [frame, 𝒜.rk_model_eq h, ← max_div_div_right p.le, sub_div, ← min_div_div_right p.le, degree, div_div, Finset.sum_div, mul_comm _ w]
  simp only [← max_div_div_right (mul_pos p (density_pos _)).le, zero_div, div_self p.ne']

theorem dist_frame_le (p : 0 < w) (h : x.Integral R l.1) (h' : x.Integral R l'.1) :
    dist (x.frame 𝒜 w l) (x.frame 𝒜 w l') ≤ (|l.2 - l'.2| + degree x.g |l.1 - l'.1|) / w := by
  set S := vectors x.g l.1 ∪ vectors x.g l'.1
  rw [x.frame_eq 𝒜 (S := S) (by simp +contextual [S]), x.frame_eq 𝒜 (S := S) (by simp +contextual [S]), degree_eq (S := S) (by simp [S]; grind)]
  refine (𝒜.dist_model_le (Finset.forall_mem_union.2 ⟨h, h'⟩) ..).trans_eq ?_
  simp [← sub_div, abs_div, abs_of_pos p, abs_of_pos (density_pos _), add_div, div_div, Finset.sum_div, mul_comm, S]

theorem alike_translate {l : I → Cond n} {s} (p : Powers R (x.site s)) (h : ∀ i, x.Integral R (l i).1) :
    Alike (fun i => x.frame 𝒜 w ((l i).shift (address x.g s))) fun i => x.frame 𝒜 w (l i) := by
  have o : Powers R 1 := by simpa using Powers.nat (R := R) 1
  convert Alike.image (𝒜.bijective_affine one_ne_zero o (by simpa) p) _ with i
  rw [x.frame_eq 𝒜 (l := l i) (S := (vectors x.g ((l i).1.shift (address x.g s))).image (· + s)) fun t h => Finset.mem_image.2 ⟨t - s, by simpa⟩,
    𝒜.model_image (add_left_injective s).injOn, frame, ← 𝒜.image_affine_model _ one_ne_zero o (by simpa) p]
  · simp [site_add]
  · intro t m; simpa [site_add] using (h i (t + s) (by simpa using m)).sub p

theorem alike_smul {l : I → Cond n} {a : Qbar} (n : a ≠ 0) (u : Powers R a) (u' : Powers R a⁻¹) (h : ∀ i, x.Integral R (l i).1) :
    Alike (fun i => x.frame 𝒜 w (l i)) fun i => frame ⟨x.g, a • x.α⟩ 𝒜 w (l i) := by
  have o : Powers R 0 := by simpa using Powers.nat (R := R) 0
  have e : site ⟨x.g, a • x.α⟩ = fun t => a * x.site t + 0 := by ext; simp [site, Finset.mul_sum, mul_left_comm]
  simpa only [frame, e, 𝒜.image_affine_model (h _) n u u' o] using Alike.image (𝒜.bijective_affine n u u' o) fun i => frame ⟨x.g, a • x.α⟩ 𝒜 w (l i)

theorem akin_shift {l : I → Cond n} {s v} (z : 0 < w) (p : Powers R (x.site s)) (h : ∀ i, x.Integral R (l i).1) (h' : ∀ i, x.Integral R ((l i).1.shift v))
    (d : ∀ i, degree x.g |(l i).1.shift (address x.g s) - (l i).1.shift v| ≤ ε * w) :
    Akin ε (fun i => x.frame 𝒜 w (l i)) fun i => x.frame 𝒜 w ((l i).shift v) :=
  (x.alike_translate 𝒜 p h).symm.trans_akin <| .of_dist fun i => (x.dist_frame_le 𝒜 (l := (l i).shift _) (l' := (l i).shift v) z
    (fun t m => by simpa [site_add] using (h i (t + s) (by simpa using m)).sub p) (h' i)).trans (by simpa [div_le_iff₀ z] using d i)

theorem akin_scale [Q'.Linear] {𝓜 : Ordinary R Ω} (F : 𝓜.Frame Q) (F' : 𝓜.Frame Q') (z : 0 < Q.scale) (z' : 0 < Q'.scale) {l : I → Cond n}
    (h : ∀ i, x.Integral R (l i).1) : Akin (2 * |Q.scale.log - Q'.scale.log|) (fun i => x.frame F.toActs w (l i)) fun i => x.frame F'.toActs w (l i) :=
  F.akin_model F' z z' _ _ h

end FarPoint

variable [World L] (W : AllFields τ L)

theorem Far.akin_levels {a b : ℝ} (z : 0 < a) (z' : 0 < b) (w : I → ℝ) (S : I → Finset α) (s : I → α → Qbar) (ψ : I → α → ℝ) :
    Akin (2 * |a.log - b.log|) (fun i => ((levels W).frame a).model (w i) (S i) (s i) (ψ i)) fun i => ((levels W).frame b).model (w i) (S i) (s i) (ψ i) := by
  simpa [Levels.scale_width, z, z'] using ((levels W).frame a).ordinary.akin_model ((levels W).frame b).ordinary
    (by rwa [Levels.scale_width _ z]) (by rwa [Levels.scale_width _ z']) w (S := S) (s := s) ψ (by simp)

theorem FarPoint.model_scale (x : FarPoint n) (ξ : ℝ) (w : Pos) :
    (x.model W).scale ξ w = x.frame ((levels W).frame (ξ.exp * (w * density x.g))).toActs w := by
  funext l
  rw [FarModel.scale, model, Positive.val_mul, Pos.exp_coe, mul_assoc, x.frame_eq _ (S := vectors x.g l.1) (by simp), frame]
  simp [mul_assoc, mul_div_mul_left]

theorem FarPoint.model_act (x : FarPoint n) (h : GL (Fin n) 𝔸) : (x.model W).act h = FarPoint.model W ⟨h⁻¹ * x.g, x.α⟩ := by
  funext w l
  rw [FarModel.act, model, model, Positive.val_mul, Pos.det_coe, frame_move, density_mul, density_inv, mul_left_comm, mul_assoc]

theorem FarPoint.akin_model_scale (x : FarPoint n) (ξ η : ℝ) (w : Pos) : Akin (2 * |ξ - η|) ((x.model W).scale ξ w) ((x.model W).scale η w) := by
  have := mul_pos w.2 (density_pos x.g)
  rw [model_scale, model_scale]
  exact (akin_levels W (mul_pos ξ.exp_pos this) (mul_pos η.exp_pos this) ..).mono (by simp [Real.log_mul (Real.exp_ne_zero _) this.ne'])

theorem FarPoint.alike_frame [Q.Linear] (x : FarPoint n) {W : AllFields τ L} (F : W.ordinary.Frame Q) {w : Pos} (e : Q.scale = w * density x.g) :
    Alike (x.frame F.toActs w) (x.model W w) := by
  have p := mul_pos w.2 (density_pos x.g)
  have s := (levels W).scale_width p
  have := x.akin_scale (w := w) F ((levels W).frame (w * density x.g)).ordinary (e ▸ p) (s.symm ▸ p) (l := id) (by simp)
  rw [e, s, sub_self, abs_zero, mul_zero] at this
  exact ⟨this.le, this.ge⟩

theorem Far.eventually_akin_shift [Finite I] (l : I → Cond n) (z : 0 < w) (p : 0 < ε) : ∀ᶠ g in recedingFilter n, ∀ (α v) {Q : Width τ} [Q.Linear] (𝒜 : Acts Q Adm L),
    Akin ε (fun i => FarPoint.frame ⟨g, α⟩ 𝒜 w (l i)) fun i => FarPoint.frame ⟨g, α⟩ 𝒜 w ((l i).shift v) := by
  obtain ⟨U, u, P, e, h⟩ := eventually_prod_iff.1 (eventually_all.2 fun i => eventually_degree_shift (l i).1 (mul_pos p z))
  filter_upwards [e, eventually_dense u] with g e d α v Q _ 𝒜
  obtain ⟨s, m⟩ := d v
  exact FarPoint.akin_shift _ 𝒜 (s := s) z (by simp) (by simp) (by simp) fun i => by simpa using h m e i v

theorem Far.eventually_akin_act [Finite I] (l : I → Cond n) (w : Pos) (p : 0 < ε) : ∀ᶠ q in 𝓝 1 ×ˢ recedingFilter n, ∀ α,
    Akin ε (fun i => (FarPoint.model W ⟨q.2, α⟩).act q.1 w (l i)) fun i => FarPoint.model W ⟨q.2, α⟩ w (l i) := by
  have t : Tendsto (fun h : GL (Fin n) 𝔸 => 2 * |(absDet h).log|) (𝓝 1) (𝓝 0) :=
    (continuous_const.mul (continuous_absDet.log fun h => (absDet_pos h).ne').abs).tendsto' _ _ (by simp)
  filter_upwards [eventually_all.2 fun i => eventually_degree_move (l i).1 (mul_pos (half_pos p) w.2), (t.eventually_le_const (half_pos p)).prod_inl _]
  rintro ⟨h, g⟩ d b α
  have z := mul_pos w.2 (density_pos g)
  have e (l : Cond n) : (FarPoint.model W ⟨g, α⟩).act h w l =
      FarPoint.frame ⟨g, α⟩ ((levels W).frame (absDet h * (w * density g))).toActs w (density h • l.1.move h, l.2) := by
    rw [FarModel.act, FarPoint.model, Positive.val_mul, Pos.det_coe, mul_assoc, FarPoint.frame_eq _ _ (w := w) (S := vectors g (l.1.move h)) (by simp), FarPoint.frame]
    have := absDet_pos h
    congr 1
    · exact mul_div_mul_left _ _ this.ne'
    · ext; simp [density]; field_simp
  simp only [e]
  refine (((akin_levels W (mul_pos (absDet_pos h) z) z ..).mono (ε' := ε / 2) ?_).trans (.of_dist fun i => ?_)).mono (add_halves ε).le
  · simpa [Real.log_mul (absDet_pos h).ne' z.ne'] using b
  · exact (FarPoint.dist_frame_le ⟨g, α⟩ _ (l := (density h • (l i).1.move h, (l i).2)) w.2 (by simp) (by simp)).trans (by simpa [div_le_iff₀ w.2] using d i)

end Grand
