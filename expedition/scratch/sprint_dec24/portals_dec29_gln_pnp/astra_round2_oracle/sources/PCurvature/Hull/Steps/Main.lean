import PCurvature.Hull.Steps.Slopes
namespace PCurvatureTheory.Hull.Steps
open GaussianFoundations GaussianFoundations.Rules Maass RankTwoForms.Planes Filter Topology Real Matrix
open GaussianFoundations.Motives (Qbar)

variable {F : Type} [Field F] [NumberField F] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ} {ι ι' ι'' : τ → Type} {κ κ' κ'' : Type}
  [Finite κ] [Finite κ'] [Finite κ''] [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] [∀ i, Fintype (ι'' i)]
  (Φ : Frame W Q) {e : F →+* Qbar} (A : Space Q ι κ) (B : Space Q ι' κ') (C : Space Q ι'' κ'')
  {T : ∀ i, Matrix (ι' i) (ι i) F} {U : ∀ i, Matrix (ι'' i) (ι i) F} (hT : Entries Adm fun i => (T i).map e) (hU : Entries Adm fun i => (U i).map e)
  {s : τ → ℝ} {a : ℝ}

def jumps (Γ : L.Sub κ) : Set ℝ := {a | ¬ContinuousAt (fun w => rk (peak Γ w)) a}

theorem countable_jumps (Γ : L.Sub κ) : (jumps Γ).Countable := Monotone.countable_not_continuousAt fun _ _ l => rk_mono (peak_mono Γ l)

theorem continuousAt_peak {Γ : L.Sub κ} (n : a ∉ jumps Γ) : ContinuousAt (peak Γ) a :=
  tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 (not_not.1 n)).congr fun w =>
    (Super.dist_of_total ((le_total w a).imp (peak_mono Γ ·) (peak_mono Γ ·))).symm)

theorem exists_not_jumps {J : Type} [Countable J] (Γ : J → L.Sub κ) {t : J → ℝ} (n : ∀ j, t j ≠ 0) {a' : ℝ} (l : a < a') :
    ∃ b ∈ Set.Ioo a a', ∀ j, t j * b ∉ jumps (Γ j) := by
  obtain ⟨b, h, m⟩ := ((Set.countable_iUnion fun j => (countable_jumps (Γ j)).preimage (mul_right_injective₀ (n j))).dense_compl ℝ).exists_between l
  exact ⟨b, m, by simpa using h⟩

include hT hU

theorem exists_spans (h : Tendsto (fun i => s i / τ.N i) τ.𝒰 (𝓝 a)) :
    ∃ X, Spans Φ e C (fun i => (Hull.step (T i) (exp (s i))).map (U i).mulVecLin) X ∧
      (∀ a' < a, (Φ.op A C fun i => (U i).map e).image (graphStep (Φ.op A B fun i => (T i).map e) a') ≤ X) ∧
      X ≤ (Φ.op A C fun i => (U i).map e).image (graphStep (Φ.op A B fun i => (T i).map e) a) := by
  classical
  choose G m span using fun i => exists_rows (S := {x | Low (exp (s i)) x ∧ Low (exp (s i)) (T i *ᵥ x)}) (by simp [low_zero, exp_nonneg])
  have low c (l : c > a) : ∀ᶠ i in τ.𝒰, exp (s i) ≤ exp (c * τ.N i) :=
    (h.eventually_le_const l).mono fun i l => exp_le_exp.2 ((div_le_iff₀ (mod_cast τ.N_pos i)).1 l)
  have small c l : ∀ᶠ i in τ.𝒰, ∀ u, Low (exp (c * τ.N i)) ((G i)ᵀ u) := (low c l).mono fun i l u v => low_mono (m i v).1 l u
  have hG := size_of_low W e small
  have hTG := size_of_low W e (T := fun i => T i * (G i)ᵀ) fun c l => (low c l).mono fun i l u v => low_mono (m i v).2 l u
  have S : Spans Φ e A (fun i => Hull.step (T i) (exp (s i))) _ :=
    ⟨fun i => (G i)ᵀ, ⟨_, small _ (lt_add_one a)⟩, .of_forall fun i => (range_mulVecLin _).trans (span i), rfl⟩
  refine ⟨_, S.image C hU, fun a' l => ?_, Lin.Map.image_mono _ fun y k => ?_⟩
  swap
  · have := range_le_peak (D := a • W.infty) (Γ := (Φ.op A B fun i => (T i).map e).graph)
      (((Φ.mor A A hG).pair (Φ.mor A B hTG)).mono (fun _ => le_rfl) (by simp)) (Lin.Map.image_le_iff.2 fun x _ => by simp [Lin.Map.mem_graph, Φ.op_op A A B hT hG.adm])
    obtain ⟨x, top, rfl⟩ := Lin.Map.mem_image.1 k
    rw [map_smul, W.degree_infty, smul_eq_mul, mul_one] at this
    exact Lin.Sub.mem_map.2 ⟨_, this (Lin.Map.mem_image.2 ⟨x, top, rfl⟩), by simp⟩
  obtain ⟨b, l, l'⟩ := exists_between l
  obtain ⟨d, n, _, w⟩ := exists_whole hT
  have hd : Adm fun i => (d : Qbar) ^ τ.N i := .pow _ (.of_ratio (Width.N τ).ratio_self)
  let E i := (d ^ τ.N i : F) • fromCols (T i) (-1 : Matrix (ι' i) (ι' i) F)
  have eq : (fun i => (E i).map e) = fun i => (d : Qbar) ^ τ.N i • fromCols ((T i).map e) (-1) := by ext i u (v | v) <;> simp [E, one_apply, apply_ite e]
  have hE := hT.fromCols Entries.one.neg
  obtain ⟨Ψ, hΨ, kills, ker⟩ := exists_equations Φ (e := e) (A.sum B) B (E := E) (Γ := (Φ.op A B fun i => (T i).map e).graph)
    (whole_of_adm (e := e) (eq ▸ hE.smul hd) (w.mono fun i w u => Sum.rec (fun v => (w u v).1) fun v =>
      ((isIntegral_natCast d).pow _).mul (.neg (by rw [one_apply]; split; exacts [isIntegral_one, isIntegral_zero]))))
    (fun x k => by
      rw [eq, Lin.Map.mem_preimage, Lin.Sub.mem_bot]; ext
      rw [Φ.op_smul _ _ hd hE, Φ.op_fromCols _ _ _ hT Entries.one.neg, Φ.op_neg _ _ .one]
      simp [← Lin.Map.mem_graph.1 k, Φ.op_op A B B .one hT, ← Pi.zero_def]) l
  have R : Φ.Rep C (fun i => extend e ((LinearMap.ker (Ψ i).mulVecLin).map (fromCols (U i) 0).mulVecLin))
      ((Φ.op A C fun i => (U i).map e).image ((Φ.op (A.sum B) (A.sum B) fun i => (Ψ i).map e).ker.map .fst)) :=
    ⟨A.sum B, A.sum B, hU.fromCols .zero, hΨ, by simp [extend_map, extend_ker, fromCols_map], by simp [Φ.op_fromCols _ _ _ hU .zero]⟩
  refine le_trans (Lin.Map.image_mono _ (Lin.Sub.map_mono _ kills)) (R.le (S.image C hU).rep ?_)
  filter_upwards [ker, h.eventually_const_le l'] with i ker l
  refine extend_mono e (Submodule.map_le_iff_le_comap.2 (ker.trans (Submodule.span_le.2 fun v k => ?_)))
  have b := low_mono k.1 (exp_le_exp.2 ((le_div_iff₀ (mod_cast τ.N_pos i)).1 l))
  have : T i *ᵥ (v ∘ .inl) = v ∘ .inr := by simpa [E, smul_mulVec, n, fromCols_mulVec, neg_mulVec, add_neg_eq_zero] using k.2
  exact ⟨v ∘ .inl, Submodule.subset_span ⟨fun _ => b _, this ▸ fun _ => b _⟩, by simp [fromCols_mulVec]⟩

theorem spans_step (h : Tendsto (fun i => s i / τ.N i) τ.𝒰 (𝓝 a)) (n : a ∉ jumps (Φ.op A B fun i => (T i).map e).graph) :
    Spans Φ e C (fun i => (Hull.step (T i) (exp (s i))).map (U i).mulVecLin)
      ((Φ.op A C fun i => (U i).map e).image (graphStep (Φ.op A B fun i => (T i).map e) a)) := by
  obtain ⟨X, S, lower, upper⟩ := exists_spans Φ A B C hT hU h
  simp only [Lin.Map.image_le_iff] at lower
  exact upper.antisymm (Lin.Map.image_le_iff.2 (le_of_tendsto (((Lin.Sub.continuous_map _).tendsto _).comp ((continuousAt_peak n).mono_left nhdsWithin_le_nhds))
    (eventually_nhdsWithin_of_forall (s := .Iio a) lower))) ▸ S

end PCurvatureTheory.Hull.Steps
