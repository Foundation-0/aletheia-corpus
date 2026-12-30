import PCurvature.Hull.Discs.Word

namespace PCurvatureTheory.Hull
open Filter Topology NumberField Real

variable {F R R' : Type} [Field F] [NumberField F] [CommRing R] [CommRing R'] {σ γ : Type} [Fintype σ] [DecidableEq σ] {K M : ℕ}

theorem disc_zero_one : disc M (0 : σ → R) 1 = 1 := (congr_arg Discs.tensor (funext fun _ => Discs.aff_zero_one)).trans Discs.tensor.map_one

theorem disc_map (φ : R →+* R') (a ρ : σ → R) : (disc M a ρ).map φ = disc M (φ ∘ a) (φ ∘ ρ) := by
  ext q p
  simp only [disc, Matrix.map_apply, Matrix.of_apply, map_prod, ← Polynomial.coeff_map]
  simp [-Polynomial.coeff_map]

theorem sum_disc_mulVec (a ρ z : σ → R) (x : (σ → Fin M) → R) :
    ∑ k, (disc M a ρ).mulVec x k * ∏ s, z s ^ (k s).1 = ∑ k, x k * ∏ s, (a s + ρ s * z s) ^ (k s).1 := by
  have (s : σ) (p : Fin M) := congr_arg (Polynomial.eval (z s)) (Discs.sum_coeff_smul (Discs.degree_aff_lt p.2 (a s) (ρ s)))
  simp [Polynomial.eval_finsetSum] at this
  simp only [← this, Fintype.prod_sum, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, Finset.prod_mul_distrib]
  exact Finset.sum_comm.trans (by simp only [disc, Matrix.of_apply, mul_assoc, mul_left_comm])

theorem Grid.exact (K : ℕ) {n : ℕ} (hn : 0 < n) : Grid K (K * n) (·.1 * n) := ⟨n, 0, hn, rfl, by simp⟩

theorem Grid.of_le (hK : 0 < K) (h : K * K ≤ M) : Grid K M (grid K M) :=
  ⟨M / K, M % K, (M.mod_lt hK).trans_le ((Nat.le_div_iff_mul_le hK).2 h), (M.div_add_mod K).symm, fun _ => rfl⟩

theorem Grid.mul {cut : ℕ × ℕ → ℕ} (h : Grid K M cut) {p : ℕ} (hp : 0 < p) : Grid K (p * M) (p * cut ·) := by
  obtain ⟨n, r, hr, rfl, h⟩ := h
  exact ⟨p * n, p * r, by gcongr, by ring, fun c => by simp only [h]; ring⟩

theorem Fits.grid {𝒰 : Filter ℕ} {share : γ → ℝ} {M cut} (h : Fits 𝒰 share M cut) (h𝒰 : 𝒰 ≤ atTop) (hK : 0 < K) :
    Fits 𝒰 (Sum.elim share fun c : ℕ × ℕ => c.1 / K) M (fun N => Sum.elim (cut N) (grid K (M N))) ∧ ∀ᶠ N in 𝒰, Grid K (M N) (grid K (M N)) := by
  obtain ⟨t, ht, hM⟩ := h.scale
  replace hM : Tendsto M 𝒰 atTop := tendsto_natCast_atTop_iff.1 <| (hM.pos_mul_atTop ht (tendsto_natCast_atTop_atTop.mono_left h𝒰)).congr' <|
    ((eventually_ne_atTop 0).filter_mono h𝒰).mono fun N hN => by simp [hN]
  refine ⟨⟨h.scale, Sum.forall.2 ⟨h.share, fun c => ?_⟩⟩, (hM.eventually_ge_atTop _).mono fun _ => .of_le hK⟩
  have := ((tendsto_mod_div_atTop_nhds_zero_nat hK).const_mul (c.2 - c.1 / K : ℝ)).const_add (c.1 / K : ℝ)
  rw [mul_zero, add_zero] at this
  refine (this.congr' (f₂ := fun M : ℕ => (Hull.grid K M c / M : ℝ)) ((eventually_ne_atTop 0).mono fun M _ => ?_)).comp hM
  have e := congr_arg (Nat.cast (R := ℝ)) (M.div_add_mod K)
  simp only [Hull.grid, Nat.cast_add, Nat.cast_mul] at e ⊢
  field_simp
  linear_combination -c.1 * e

variable [Nonempty σ] (α : Type) (l : ℕ × ℕ → γ)

theorem exists_disc (a ρ : σ → F) (hρ : ∀ s, ρ s ≠ 0) {β : F} (hβ : β ≠ 0) {h : ℝ} (hh : 0 ≤ h) :
    ∃ D : ℕ, 0 < D ∧ ∀ ε > 0, ∀ᶠ K : ℕ in atTop, (∀ M : ℕ, (D : ℝ) ^ (M / K) ≤ exp (ε * M)) ∧
    ∃ W : Word F σ γ α, ∀ (e : Env F γ α) (M k : ℕ), Grid K M (e.cut ∘ l) → |k - h * M| ≤ M / K →
      Alike ((D : F) ^ (M / K)) (exp (ε * M)) (Word.eval e M W) (e.conj β ^ k • disc M (e.conj ∘ a) (e.conj ∘ ρ)) := by
  let S (a ρ : F) : Set F := {a, ρ, -a / ρ, ρ⁻¹}
  obtain ⟨D, hD, hS⟩ := Discs.exists_denominator (S := S 0 β ∪ ⋃ s, S (a s) (ρ s)) (by unfold S; exact Set.toFinite _)
  obtain ⟨c, hc⟩ := Discs.exists_word α l (D := (D : F)) (a := a)
    (fun s => ⟨hρ s, isIntegral_natCast D, fun x hx => hS x (.inr (Set.mem_iUnion_of_mem s hx))⟩)
    ⟨hβ, isIntegral_natCast D, fun x hx => hS x (.inl hx)⟩ hh
  refine ⟨D ^ c, by positivity, fun ε hε => .and ?_ (by simpa only [map_natCast, pow_mul, Nat.cast_pow] using hc ε hε)⟩
  exact (Discs.eventually_mul_le hε _).mono fun K hK M =>
    (Discs.pow_le_exp (Nat.cast_nonneg _) le_rfl).trans (exp_le_exp.2 (hK _ M (M.mul_div_le K)))

variable (σ)

theorem exists_scalar {β : F} (hβ : β ≠ 0) {h : ℝ} (hh : 0 ≤ h) :
    ∃ D : ℕ, 0 < D ∧ ∀ ε > 0, ∀ᶠ K : ℕ in atTop, (∀ M : ℕ, (D : ℝ) ^ (M / K) ≤ exp (ε * M)) ∧
    ∃ W : Word F σ γ α, ∀ (e : Env F γ α) (M k : ℕ), Grid K M (e.cut ∘ l) → |k - h * M| ≤ M / K →
      Alike ((D : F) ^ (M / K)) (exp (ε * M)) (Word.eval e M W) (e.conj β ^ k • 1) := by
  have (τ : F ≃ₐ[ℚ] F) M : disc M (τ ∘ (0 : σ → F)) (τ ∘ 1) = 1 := by rw [← disc_zero_one]; congr 1 <;> ext <;> simp
  simpa only [this] using exists_disc α l (0 : σ → F) 1 (by simp) hβ hh

theorem exists_integer {β : F} (hβ : β ≠ 0) (hi : IsIntegral ℤ β) {h : ℝ} (hh : 0 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∃ W : Word F σ γ α, ∀ (e : Env F γ α) (M k : ℕ), Grid K M (e.cut ∘ l) → |k - h * M| ≤ M / K →
      Alike (e.conj β ^ ⌊ε * M⌋₊) (exp (ε * M)) (Word.eval e M W) (e.conj β ^ k • 1) ∧
      ∀ j : ℕ, j + ε * M ≤ k → ∀ q p, IsIntegral ℤ (Word.eval e M W q p / e.conj β ^ j) := by
  have (τ : F ≃ₐ[ℚ] F) M : disc M (τ ∘ (0 : σ → F)) (τ ∘ 1) = 1 := by rw [← disc_zero_one]; congr 1 <;> ext <;> simp
  obtain ⟨c, hc⟩ := Discs.exists_word α l (a := (0 : σ → F)) (ρ := 1) (fun _ => ⟨one_ne_zero, hi, by simp [hi, isIntegral_zero]⟩)
    ⟨hβ, hi, by simp [hi.mul hi, hβ, isIntegral_zero, isIntegral_one]⟩ hh
  filter_upwards [hc ε hε, Discs.eventually_mul_le hε c] with K hW hK
  refine hW.imp fun W hW e M k hM hk => ?_
  replace hi := map_isIntegral_int e.conj hi
  replace hW := (this e.conj M ▸ hW e M k hM hk).pow_mono hi (Nat.le_floor (by simpa using hK _ M (M.mul_div_le K))) le_rfl
  refine ⟨hW, fun j hj q p => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show j + ⌊ε * M⌋₊ ≤ k by rify; linarith [Nat.floor_le (a := ε * M) (by positivity)])
  obtain ⟨d, eq, hd, -⟩ := hW
  convert (hi.pow i).mul (hd.integral q p) using 1
  rw [eq, div_eq_iff (by simp [hβ])]
  simp; ring

end PCurvatureTheory.Hull
