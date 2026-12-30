import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.Effective.IntegerVariables.Main

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app)

variable {A : Host} {n : ℕ}

private theorem hundred_one_le_J {L : LiftScale A n} (hL : L.Units) : 101 ≤ L.J := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.U_ge.1
  have hx : (100 : ℝ) ≤ L.x := hU.trans hL.size.2.2.2
  have hH : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have hpow : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  have := mul_le_mul hpow (le_refl (L.H + L.x)) (by linarith) (by linarith)
  linarith [hL.size.1]

private theorem h_nonneg {L : LiftScale A n} (hL : L.Units) : 0 ≤ L.h := by
  have := hundred_one_le_J hL
  unfold LiftScale.h
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)

private theorem loss_eq {L : LiftScale A n} (hL : L.Units) : L.loss = (L.U : ℝ) ^ 2 * L.h := by
  have hU : (0 : ℝ) < L.U := by exact_mod_cast (by have := hL.U_ge.1; omega : 0 < L.U)
  unfold LiftScale.loss LiftScale.h
  field_simp

private theorem loss_nonneg {L : LiftScale A n} (hL : L.Units) : 0 ≤ L.loss := by
  rw [loss_eq hL]
  exact mul_nonneg (by positivity) (h_nonneg hL)

private theorem eps_nonneg (L : LiftScale A n) : 0 ≤ L.ε := by
  unfold LiftScale.ε
  positivity

private theorem mu_nonneg {L : LiftScale A n} (hL : L.Units) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.lost.2.2.1

private theorem two_mul_J_le_mu {L : LiftScale A n} (hL : L.Units) : 2 * L.J ≤ L.μ₁ := by
  have hJ := hundred_one_le_J hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.U_ge.1
  have hpow : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have h1 : 2 * L.J ≤ L.J ^ 2 := by nlinarith
  have h2 : L.J ^ 2 ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := le_mul_of_one_le_left (by positivity) hpow
  linarith [hL.lost.2.2.1]

private theorem isRep_mono (S : Window A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → IVar} {w : σ → 𝒜 → A.O} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.IsRep Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.IsRep Z w a y e' p' m' := by
  unfold Window.IsRep Window.Most Window.RepAt at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.one_le_dim)),
    fun P hP hPB => ⟨(hq P hP hPB).1, fun E hE => ((hq P hP hPB).2 E ?_).trans he⟩⟩
  unfold HatAt at *
  exact ⟨hE.1, hE.2.trans hp⟩

private theorem fam_of_exact_config (hb : BoxFacts) {L : LiftScale A n} (hL : L.Units) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → IVar} {z : 𝒜 → ℝ} (hZ : IsConfiguration₂ Z z 0)
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) : L.S.Fam Z L.π := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.U_ge.1
  have hpow : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 := by
    have : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hcard : (Fintype.card 𝒜 : ℝ) ≤ L.N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ L.N := Nat.cast_nonneg _
  have h2 : 2 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have hle : 2 * (Fintype.card 𝒜 : ℝ) * Real.exp (n * L.S.lP - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.prob.2.2.1
  intro P hP
  obtain ⟨E, hE⟩ := (hb Z z L.x hZ).1 L.S hz P hP
  unfold HatAt at *
  exact ⟨E, hE.1, hE.2.trans hle⟩

private theorem blockWeights_orders {σ σ' : Type} (o : σ → ℕ) (o' : σ' → ℕ) :
    blockWeights (orders (n := n) o) (orders o') = orders (Sum.elim o o') := by
  funext q
  rcases q with ⟨α | α, j⟩ <;> rfl

variable {L : LiftScale A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.O} {o : σ → ℕ} {D : ℝ} {c : ℕ}

private theorem sharp_zero (hlb : LiftBasic) (hL : L.Units) (hw : ∀ P, FrameAt P w) :
    L.Sharp z w 0 0 0 := by
  classical
  have h0 : orders (n := n) (0 : σ → ℕ) = 0 := by
    funext q
    simp [orders]
  unfold LiftScale.Sharp
  rw [h0]
  simpa using ((hlb L hL).2 z w).1 hw

private theorem sharp_mono (hlb : LiftBasic) (hL : L.Units) (h : L.Sharp z w o D c) {D' : ℝ}
    {c' : ℕ} (hD : D ≤ D') (hc : c ≤ c') : L.Sharp z w o D' c' := by
  classical
  unfold LiftScale.Sharp at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ hc
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  have h1 := mul_le_mul_of_nonneg_left hD L.S.κ_nonneg
  have h2 := mul_le_mul_of_nonneg_right hc' (loss_nonneg hL)
  have h3 := mul_le_mul_of_nonneg_right hc' (h_nonneg hL)
  linarith

private theorem sharp_lower (hlb : LiftBasic) (hL : L.Units) (h : L.Sharp z w o D c) :
    L.Sharp z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) := by
  classical
  unfold LiftScale.Sharp at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ (Nat.le_succ c)
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.U_ge.1
  have hx : (0 : ℝ) ≤ L.x := by linarith [hL.size.2.2.2]
  have hH : (0 : ℝ) ≤ L.H := by linarith [hL.size.2.2.1]
  have hpow : (L.U : ℝ) ^ 31 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJx : (L.U : ℝ) ^ 30 * L.x * L.U ≤ L.J := by
    have e : (L.U : ℝ) ^ 30 * L.x * L.U = (L.U : ℝ) ^ 31 * L.x := by ring
    have h1 := mul_le_mul_of_nonneg_right hpow hx
    have h2 : (L.U : ℝ) ^ 36 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hL.size.1]
  have hκ : L.S.κ ≤ (L.S.lam : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by positivity
    linarith [hL.lam.2.2]
  have hUpos : (0 : ℝ) < L.U := by linarith
  have key : L.S.κ * ((L.U : ℝ) ^ 30 * L.x) ≤ L.loss := by
    unfold LiftScale.loss
    rw [le_div_iff₀ hUpos]
    have := mul_le_mul hκ hJx (by positivity) (by positivity)
    linarith
  have e : L.S.κ * (D - (L.U : ℝ) ^ 30 * L.x) = L.S.κ * D - L.S.κ * ((L.U : ℝ) ^ 30 * L.x) := by
    ring
  push_cast
  rw [e]
  linarith [h_nonneg hL]

private theorem sharp_rows (hlb : LiftBasic) (hL : L.Units) (h : L.Sharp z w o D c) {τ : Type}
    [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ho : ∀ α, α ∉ Set.range f → o α = 0) : L.Sharp z (w ∘ f) (o ∘ f) D c := by
  classical
  unfold LiftScale.Sharp at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).2.1 f hf fun q hq => ?_
  simp [orders, ho q.1 hq]

private theorem sharp_adapt [DecidableEq σ] (hmk : PairCountingLaws) (hb : BoxFacts) (had : AdaptAt)
    (hL : L.Units) (h : L.Sharp z w o D c) (g : Matrix σ σ A.O) (ho : ∀ α, o α ≤ n)
    (hdet : g.det ≠ 0) (hlog : logNorm g.det ≤ L.J) (hg : ∀ α β, g α β ≠ 0 → o α ≤ o β) (hz : ∀ α, L.x ≤ z α)
    (hN : Fintype.card 𝒜 ≤ L.N) : L.Sharp z (g * Matrix.of w) o D (c + 1) := by
  unfold LiftScale.Sharp LiftScale.Lift Window.IsRep Window.RepAt at *
  intro Z hZ
  obtain ⟨y, ⟨fy, iy, dy⟩, hr⟩ := h Z hZ
  have hfam := fam_of_exact_config hb hL hZ hz hN
  refine ⟨y, ⟨fy, iy, ?_⟩, ?_⟩
  · push_cast
    linarith [loss_nonneg hL, h_nonneg hL]
  · have hunit := (hmk L.S).unit g.det L.J hdet hlog
    refine (hmk L.S).mono ((hmk L.S).and hr hunit) ?_ ?_
    · push_cast
      linarith [two_mul_J_le_mu hL]
    · intro P hP hq
      obtain ⟨⟨hfr, hrep⟩, hu⟩ := hq
      obtain ⟨E₀, hE₀⟩ := hfam P hP
      refine ⟨(had L.S P w E₀ o g hP hfr hE₀.1 ho hu hg).1, fun E hE => ?_⟩
      rw [(had L.S P w E o g hP hfr hE.1 ho hu hg).2]
      refine (hrep E hE).trans ?_
      push_cast
      linarith [eps_nonneg L]

private theorem sharp_forget (hb : BoxFacts) (hf : Finish) (hof : OrderFacts) (hL : L.Units)
    (h : L.Sharp z w o D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜)
    (w' : σ → 𝒜' → A.O) (hf' : Function.Injective f) (hw : ∀ α v, form w α v = form w' α (v ∘ f))
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) (ho : ∀ α, o α ≤ n)
    (hs : ∑ α, o α ≤ L.U) : L.Sharp (z ∘ f) w' o D (c + 1) := by
  classical
  obtain ⟨confComp, -, -, -, -, -, -, freshExists, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, confExistsMv⟩ := AbcNumberFields.E.varTop
  unfold LiftScale.Sharp LiftScale.Lift at *
  intro Z' hZ'
  obtain ⟨V, I, -, hV⟩ := freshExists ∅ z
  have hV0 : IsConfiguration₂ V z 0 := ⟨fun b => ⟨I, hV.1 b⟩, le_of_eq (by rw [hV.2, totalVariation_self])⟩
  have hVf : IsConfiguration₂ (V ∘ f) (z ∘ f) 0 := confComp V z 0 hV0 ⟨f, hf'⟩
  obtain ⟨g, hg⟩ := confExistsMv (V ∘ f) Z' (z ∘ f) 0 0 hVf hZ'
  obtain ⟨y, ⟨fy, -, dy⟩, hr⟩ := h V hV0
  have hD : A.D y ≤ ((1 : ℝ≥0) : ℝ) *
      (L.S.κ * D + ((c + 1 : ℕ) : ℝ) * L.loss + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [loss_nonneg hL, h_nonneg hL]
  have hrep : L.S.IsRep V w ((1 : ℝ≥0) • orders o) y (((1 : ℝ≥0) : ℝ) * (c * L.ε)) (90 * L.π)
      (c * L.μ₁) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact isRep_mono _ hr le_rfl (by linarith [hL.prob.1]) le_rfl
  have hoff : Off (mvF g (app (fun v : 𝒜 → ℤ => v ∘ f) V)) Z' L.π := by
    unfold Off at hg ⊢
    exact hg.trans (by linarith [hL.prob.1])
  have hpulls : Pulls (fun v : 𝒜 → ℤ => v ∘ f) w' w :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf'.extend_apply u 0 α⟩⟩,
      hw⟩
  have hcard : Fintype.card 𝒜' ≤ L.N := (Fintype.card_le_of_injective f hf').trans hN
  have hsum : ∑ q, (orders o q : ℝ) ≤ L.U := (hof L.S o ho).2.1.trans (by exact_mod_cast hs)
  obtain ⟨y', hy', hr'⟩ := hf L hL V Z' (fun v => v ∘ f) w w' (orders o) y g 1 _ _ _ one_pos fy hD
    hrep (fam_of_exact_config hb hL hV0 hz hN) (fun α => hV0.1 α) hoff hpulls hcard hsum
  refine ⟨y', hy', isRep_mono _ hr' ?_ le_rfl ?_⟩
  · push_cast
    linarith [eps_nonneg L]
  · push_cast
    linarith [mu_nonneg hL]

private theorem sharp_sum (hlb : LiftBasic) (hls : LiftSum) (hL : L.Units) (h : L.Sharp z w o D c)
    {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] {z' : 𝒜' → ℝ}
    {w' : σ' → 𝒜' → A.O} {o' : σ' → ℕ} {D' : ℝ} {c' : ℕ} (h' : L.Sharp z' w' o' D' c')
    (hok : L.Ok (Sum.elim z z') (orders (Sum.elim o o'))
      (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.loss) (c + c')) :
    L.Sharp (Sum.elim z z') (blockRows w w') (Sum.elim o o') (D + D') (c + c' + 2) := by
  classical
  obtain ⟨confComp, -⟩ := AbcNumberFields.E.varTop
  have hU : (2 : ℝ) ≤ L.U := by exact_mod_cast (by have := hL.U_ge.1; omega : 2 ≤ L.U)
  have h0 := h_nonneg hL
  have half : ∀ k : ℕ, k ≤ L.U → (k : ℝ) * L.h ≤ L.loss / 2 := by
    intro k hk
    have hk' : (k : ℝ) ≤ L.U := by exact_mod_cast hk
    rw [loss_eq hL]
    have h1 := mul_le_mul_of_nonneg_right hk' h0
    have h3 : 0 ≤ (L.U : ℝ) * ((L.U : ℝ) - 2) * L.h :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) h0
    have h2 : (L.U : ℝ) * L.h ≤ (L.U : ℝ) ^ 2 * L.h / 2 := by nlinarith
    linarith
  have hc : c ≤ L.U := le_trans (Nat.le_add_right c c') hok.cnt
  have hc' : c' ≤ L.U := le_trans (Nat.le_add_left c' c) hok.cnt
  unfold LiftScale.Sharp at *
  intro Z hZ
  have hZl : IsConfiguration₂ (Z ∘ Sum.inl) z 0 := confComp Z (Sum.elim z z') 0 hZ Function.Embedding.inl
  have hZr : IsConfiguration₂ (Z ∘ Sum.inr) z' 0 := confComp Z (Sum.elim z z') 0 hZ Function.Embedding.inr
  obtain ⟨y₁, ⟨fy₁, -, dy₁⟩, -⟩ := h _ hZl
  obtain ⟨y₂, ⟨fy₂, -, dy₂⟩, -⟩ := h' _ hZr
  have n₁ := A.D_nonneg fy₁
  have n₂ := A.D_nonneg fy₂
  have hl₁ : L.Lift z w (orders o) (L.S.κ * D + c * L.loss + L.loss / 2) c :=
    (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ (by linarith [loss_nonneg hL]) le_rfl
  have hl₂ : L.Lift z' w' (orders o') (L.S.κ * D' + c' * L.loss + L.loss / 2) c' :=
    (((hlb L hL).2 z' w').2 _ _ _ h').1 _ _ (by linarith [loss_nonneg hL]) le_rfl
  have e : L.S.κ * D + c * L.loss + L.loss / 2 + (L.S.κ * D' + c' * L.loss + L.loss / 2) =
      L.S.κ * (D + D') + ((c + c' + 1 : ℕ) : ℝ) * L.loss := by
    push_cast
    ring
  have hok' := hok
  rw [← e, ← blockWeights_orders o o'] at hok'
  have hsum := hls L hL z z' w w' _ _ _ _ c c' (by linarith [half c hc])
    (by linarith [half c' hc']) hok' hl₁ hl₂
  rw [e, blockWeights_orders o o'] at hsum
  refine (((hlb L hL).2 _ _).2 _ _ _ hsum).1 _ _ ?_ (by omega) Z hZ
  push_cast
  linarith [loss_nonneg hL]

theorem sharpBasicOf : SharpBasicOf := by
  intro hmk _ hb hf hlb hls hof had A n L hL 𝒜 σ _ _ _ _ z w o D c
  exact ⟨sharp_zero hlb hL, fun h => ⟨fun _ _ hD hc => sharp_mono hlb hL h hD hc,
    sharp_lower hlb hL h,
    fun g ho hdet hlog hg hz hN => sharp_adapt hmk hb had hL h g ho hdet hlog hg hz hN,
    fun f hf' ho => sharp_rows hlb hL h f hf' ho,
    fun f w' hf' hw hz hN ho hs => sharp_forget hb hf hof hL h f w' hf' hw hz hN ho hs,
    fun _ _ _ _ _ hok h' => sharp_sum hlb hls hL h h' hok⟩⟩

end AbcNumberFields.DegreeFree.Layer.Bounded
