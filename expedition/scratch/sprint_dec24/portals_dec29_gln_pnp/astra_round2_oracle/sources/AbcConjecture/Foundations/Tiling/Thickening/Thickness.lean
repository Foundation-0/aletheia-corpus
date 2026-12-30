module

public import AbcConjecture.Foundations.Tiling.Thickening.PolygonEstimate

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace AbcFoundations.Tiling.Thickening
open Flat (V1)

theorem thickAt_of_quadratic {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Nonempty V] [∀ v, Fintype (X v)]
    {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → E2} {c C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → E2),
      G.val (at' T y) + c * V1 k - C * V1 k ^ 2 ≤ G.val (at' (thicken T A) fun p => y p.1 + k p.2)) :
    ThickAt G T y c := by
  intro A _ _ _ k
  have start : G.val (at' (thicken T A) fun p => y p.1) ≤ G.val (at' T y) := by
    rw [val_thicken_eq_setoidValue, val_eq_setoidValue_entry_leg]
    exact setoidValue_le_of_forall_top_or_le G _ fun p => .inr ⟨p.1, rfl, le_rfl⟩
  have key : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → G.val (at' T y) + c * V1 k ≤
      G.val (at' (thicken T A) fun p => y p.1 + k p.2) + τ * (C * V1 k ^ 2) := fun τ h0 h1 => by
    have conv := (G.convexOn (thicken T A)).2 (Set.mem_univ fun p => y p.1) (Set.mem_univ fun p => y p.1 + k p.2)
      (sub_nonneg.2 h1) h0.le (sub_add_cancel 1 τ)
    have e : ((1 - τ) • fun p : V × A => y p.1) + (τ • fun p : V × A => y p.1 + k p.2) =
        fun p => y p.1 + τ • k p.2 := by
      funext p
      simp only [Pi.add_apply, Pi.smul_apply]
      module
    have small := h A fun a => τ • k a
    rw [V1_smul k h0.le] at small
    simp only [e, smul_eq_mul] at conv
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith [mul_le_mul_of_nonneg_left start (sub_nonneg.2 h1)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpos : 0 < C * V1 k ^ 2 + 1 := by positivity
  refine (key (min 1 (ε / (C * V1 k ^ 2 + 1))) (lt_min one_pos (div_pos hε hpos)) (min_le_left ..)).trans ?_
  have h1 := (le_div_iff₀ hpos).1 (min_le_right 1 (ε / (C * V1 k ^ 2 + 1)))
  linarith [lt_min one_pos (div_pos hε hpos)]

variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem val_le_out (h : ChainTile T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (at' T (chainPlace ξ L)) ≤ (L - 1) * legLog T (.inl true) + legLog T (.inl false) + latArea T ξ +
      legLog T (.inl false) * Y ^ 2 / 4 := by
  classical
  have move := G.move T (chainPlace ξ 1) (.inl true) !₂[0, L] {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    fun x hx => mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩
  have e : Function.update (chainPlace ξ 1) (.inl true) !₂[0, L] = chainPlace ξ L := by
    funext v
    rcases v with (_ | _) | e <;> simp [chainPlace]
  have hd : dist (chainPlace ξ 1 (.inl true)) !₂[0, L] = L - 1 := by
    simp [chainPlace, EuclideanSpace.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 hL)]
  rw [e, G.eucl, hd] at move
  have hin := val_le_in h G one_pos
  unfold legLog at hin ⊢
  linarith

private theorem height_convex (G : Flat) {L η : ℝ} (hL : 0 < L) (hη : 0 ≤ η) :
    (L / 2 + η) * G.val (at' T (chainPlace ξ L)) ≤
      η * G.val (at' T (chainPlace ξ (L / 2))) + L / 2 * G.val (at' T (chainPlace ξ (L + η))) := by
  have hs : 0 < L / 2 + η := by positivity
  have conv := (G.convexOn T).2 (Set.mem_univ (chainPlace ξ (L / 2))) (Set.mem_univ (chainPlace ξ (L + η)))
    (div_nonneg hη hs.le) (div_nonneg (half_pos hL).le hs.le) (by field_simp; ring)
  have e : (η / (L / 2 + η)) • chainPlace ξ (L / 2) + (L / 2 / (L / 2 + η)) • chainPlace ξ (L + η) =
      chainPlace ξ L := by
    ext ((_ | _) | e) i <;> fin_cases i <;> simp [chainPlace] <;> field_simp <;> ring
  simp only [e, smul_eq_mul] at conv
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hs] at conv
  linarith

section sum
variable (h : ChainTile T ξ Y Γ ρ) (G : Flat) {L D δ Q : ℝ} (hL : 2 ≤ L)
  (hio : legLog T (.inl false) ≤ legLog T (.inl true) + δ) (hQ : ∀ s, legLog T (.inl s) * Y ^ 2 ≤ Q)
  (hf : L * legLog T (.inl true) + latArea T ξ - D ≤ G.val (at' T (chainPlace ξ L)))
include h hL hQ hf

include hio in
private theorem height_gain {η : ℝ} (hη : 0 ≤ η) :
    G.val (at' T (chainPlace ξ L)) + (legLog T (.inl true) - 2 * ((D + δ + Q / 4) / L)) * η ≤
      G.val (at' T (chainPlace ξ (L + η))) := by
  have hL0 : 0 < L := by linarith
  have half : G.val (at' T (chainPlace ξ (L / 2))) ≤
      G.val (at' T (chainPlace ξ L)) - L / 2 * legLog T (.inl true) + L * ((D + δ + Q / 4) / L) := by
    rw [mul_div_cancel₀ _ hL0.ne']
    linarith [val_le_out h G (L := L / 2) (by linarith), hQ false]
  refine le_of_mul_le_mul_left ?_ (half_pos hL0)
  linarith [height_convex (T := T) (ξ := ξ) G hL0 hη, mul_le_mul_of_nonneg_left half hη]

private theorem out_le_in (hQ0 : 0 ≤ Q) : legLog T (.inl true) - (D + Q / 8) / L ≤ legLog T (.inl false) := by
  have hL0 : 0 < L := by linarith
  have h1 : legLog T (.inl false) * Y ^ 2 / (4 * L) ≤ Q / 8 :=
    div_le_div₀ hQ0 (hQ false) (by norm_num) (by linarith)
  rw [sub_le_comm, le_div_iff₀ hL0]
  linarith [val_le_in h G hL0]

include hio in
private theorem sum_boxed (hD : 0 ≤ D) (hδ : 0 ≤ δ) {A : Type} [Fintype A] [DecidableEq A] {k : A → E2} {q : A}
    {ϖ : ℝ} (hk : Boxed k q ϖ) (hlow : ∃ a, k a 1 = 0) :
    G.val (at' T (chainPlace ξ L)) + (legLog T (.inl true) - 4 * (D + δ + Q) / L) * V1 k -
        legLog T (.inl true) / L * V1 k ^ 2 ≤ G.val (at' (thicken T A) fun p => chainPlace ξ L p.1 + k p.2) := by
  have hL0 : 0 < L := by linarith
  have hout := legLog_nonneg T (.inl true)
  have hQ0 : 0 ≤ Q := (mul_nonneg hout (sq_nonneg Y)).trans (hQ true)
  have hη := (hk.box q).2.2
  have hsplit := Vup_add_Vlow_eq_V1 k
  have hup := le_Vup k q
  have hlow : 0 ≤ LowerHalfIntrinsicVolume k := by simpa [hlow.choose_spec] using neg_coord_le_Vlow k hlow.choose
  have hV := V1_nonneg k
  have hϖ : ϖ ≤ V1 k := by
    obtain ⟨a, ha⟩ := hk.left
    have h1 := PiLp.dist_apply_le (k q) (k a) 0
    rw [hk.right, ha, Real.dist_eq, zero_sub, neg_neg, abs_of_nonneg hk.nonneg] at h1
    exact h1.trans (V1_eq_halfPerimeter k ▸ dist_le_halfPerimeter (Set.finite_range k).isBounded ⟨q, rfl⟩ ⟨a, rfl⟩)
  have e1 : (D + δ + Q / 4) / L * k q 1 ≤ (D + δ + Q / 4) / L * V1 k := by gcongr; linarith
  have e2 : (D + Q / 8) / L * LowerHalfIntrinsicVolume k ≤ (D + Q / 8) / L * V1 k := by gcongr; linarith
  have e3 : V1 k * (Y / L) ^ 2 * legLog T (.inl true) ≤ Q / 2 / L * V1 k := by
    have : legLog T (.inl true) * Y ^ 2 / L / L ≤ Q / 2 / L := by gcongr; exact hQ true
    calc _ = legLog T (.inl true) * Y ^ 2 / L / L * V1 k := by ring
      _ ≤ _ := by gcongr
  have e4 : V1 k * (ϖ / L) * legLog T (.inl true) ≤ legLog T (.inl true) / L * V1 k ^ 2 :=
    calc _ ≤ V1 k * (V1 k / L) * legLog T (.inl true) := by gcongr
      _ = _ := by ring
  have total : (2 * ((D + δ + Q / 4) / L) + (D + Q / 8) / L + Q / 2 / L) * V1 k ≤ 4 * (D + δ + Q) / L * V1 k := by
    have : 2 * ((D + δ + Q / 4) / L) + (D + Q / 8) / L + Q / 2 / L = (3 * D + 2 * δ + 9 * Q / 8) / L := by ring
    rw [this]
    gcongr
    linarith
  have hVout : V1 k * legLog T (.inl true) = (Vup k + LowerHalfIntrinsicVolume k) * legLog T (.inl true) := by rw [hsplit]
  linarith [le_thicken h G hk hL0, height_gain h G hL hio hQ hf hη,
    mul_le_mul_of_nonneg_left (out_le_in h G hL hQ hf hQ0) hlow]

include hio in
theorem thickAt_chain (hD : 0 ≤ D) (hδ : 0 ≤ δ) :
    ThickAt G T (chainPlace ξ L) (legLog T (.inl true) - 4 * (D + δ + Q) / L) := by
  refine thickAt_of_quadratic (C := legLog T (.inl true) / L) (div_nonneg (legLog_nonneg ..) (by linarith))
    fun A _ _ _ k => ?_
  obtain ⟨q, hq⟩ := Finite.exists_max fun a => k a 0
  obtain ⟨l, hl⟩ := Finite.exists_min fun a => k a 0
  obtain ⟨b, hb⟩ := Finite.exists_min fun a => k a 1
  let c : E2 := !₂[-k q 0, -k b 1]
  have hk : Boxed (fun a => k a + c) q (k q 0 - k l 0) :=
    ⟨fun a => by simp [c, hq a, hl a, hb a], ⟨l, by simp [c]; ring⟩, by simp [c]⟩
  have h1 := sum_boxed h G hL hio hQ hf hD hδ hk ⟨b, by simp [c]⟩
  have h2 := G.translate (at' (thicken T A) fun p => chainPlace ξ L p.1 + k p.2) c
  simp only [V1_translate, ← add_assoc] at h1
  exact h1.trans h2.le

end sum

end AbcFoundations.Tiling.Thickening
