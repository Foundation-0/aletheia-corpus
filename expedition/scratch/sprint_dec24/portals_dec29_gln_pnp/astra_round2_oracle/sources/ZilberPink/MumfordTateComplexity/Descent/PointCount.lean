import ZilberPink.MumfordTateComplexity.Descent.ReducedPairSizes

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.MumfordTateComplexityBound.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem up {x y : ℝ} {a : ℕ} (hx : 2 ≤ x) (h0 : 0 ≤ y) (h : y ≤ x ^ a) (c : ℕ) :
    (y + 2) ^ c ≤ x ^ ((a + 2) * c) := by
  rw [pow_mul, pow_add]
  have := one_le_pow₀ (n := a) (one_le_two.trans hx)
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two hx 2) (zero_le_one.trans this)
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem count {ι α : Type} [Fintype ι] [Nonempty α] (P : ℕ) (Φ : (ι → ℤ) → α → Prop)
    (h : ∀ d p q, Φ d p → Φ d q → p = q) : ∃ S : Finset α, S.card ≤ (2 * P + 1) ^ Fintype.card ι ∧
      ∀ d p, (∀ i, |(d i : ℝ)| ≤ P) → Φ d p → p ∈ S := by
  classical
  refine ⟨(Fintype.piFinset fun _ => Finset.Icc (-P : ℤ) P).image fun d => Classical.epsilon (Φ d),
    Finset.card_image_le.trans (le_of_eq ?_), fun d p h1 h2 => Finset.mem_image.2 ⟨d,
      Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast h1 i)),
      h d _ _ (Classical.epsilon_spec ⟨p, h2⟩) h2⟩⟩
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
  congr 1
  omega

theorem cen (h1 : L1) (h3 : L3) (h4 : L4) (d1 : D1b) (z2 : MumfordTateComplexity.Z2) (g6 : G6) {c : ℝ} (hc : 0 < c) :
    ∃ a : ℕ, ∀ (𝔫 : Lie g) τ (X : ℕ) (x : ℝ), X + 2 ≤ x → Reduced c τ → Nor 𝔫 τ → Den (st 𝔫) X →
    ∃ (𝔷 : Lie g) (D : ℕ), Nor 𝔷 τ ∧ (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) ∧
      (∀ Y, IsSymplecticLie Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ rs 𝔷) ∧ Den (st 𝔷) D ∧ D ≤ x ^ a := by
  obtain ⟨κ, H⟩ := g6 g c hc
  obtain ⟨b, Z⟩ := z2 (SymplecticIndex g)
  obtain ⟨-, ⟨𝔰, s1, s2⟩, -, s3, -⟩ := h4 g
  refine ⟨(((κ + 2) * b + 2) * b + 2) * κ, fun 𝔫 τ X x hx r n d => ?_⟩
  obtain ⟨𝔷, z1, z3⟩ := s3 (st 𝔫)
  have n' : Nor (𝔰 ⊓ 𝔷) τ := ⟨r.1, fun A hA => (s1 A).1 hA.1, fun A hA => (realSpan_inf₃ h4 _ _).ge
    ⟨((h3 g).2.2 𝔰).2.2.1 _ ((s2 _).2 ((h1 g).1 τ r.1).2.1) _ (toR_mem_rs₃ hA.1), (z3 _).2 fun B hB => by
      have k := (z3 _).1 (toR_mem_rs₃ hA.2)
      linear_combination (norm := noncomm_ring) cx τ * k B hB - k B hB * cx τ -
        commute_of_mem_rs k (n.2.2 B hB)⟩⟩
  obtain ⟨-, a1, a2⟩ := Z ((X + 2) ^ κ) (by positivity)
  obtain ⟨D, b1, b2⟩ := (H _ τ n').2 _ (by positivity) ((Z (((X + 2) ^ κ + 2) ^ b)
    (by positivity)).2.2 𝔰.toSubmodule 𝔷.toSubmodule (by
      convert a1 _ (d1 g).1 using 1
      refine Set.ext fun A => (s1 A).trans ?_
      change _ ↔ Aᵀ * toQ _ + toQ _ * A = 0
      rw [← zero_sub, toQ_sub, toQ_J, show toQ (0 : Mat g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
        zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, IsSymplecticLie]) (by
      convert (a2 𝔫.toSubmodule ⊥ ((H 𝔫 τ n).1 X r d) fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
      exact Set.ext fun A => (z1 A).trans (forall₂_congr fun B _ => sub_eq_zero.symm))).2.1
  have x2 : 2 ≤ x := le_trans (le_add_of_nonneg_left X.cast_nonneg) hx
  exact ⟨_, D, n', fun A hA B hB => ((z1 B).1 hB.2 A hA).symm, fun Y y1 y2 => (realSpan_inf₃ h4 _ _).ge
    ⟨(s2 Y).2 y1, (z3 Y).2 y2⟩, b1, b2.trans (up x2 (by positivity) (up x2 (by positivity)
      (up x2 (by positivity) (pow_le_pow_left₀ (by positivity) hx κ) b) b) κ)⟩

theorem proj_le (h3 : L3) (h5 : L5) {𝔩 𝔩' : Lie g} {τ τ' N v} (h : Nor 𝔩 τ) (h' : Nor 𝔩' τ')
    (p : IsProj 𝔩 N v) (p' : IsProj 𝔩' N v) : 𝔩 ≤ 𝔩' := fun A hA => (((h3 g).2.2 𝔩').2.1 A).1
  (((rs 𝔩').smul_mem_iff (Nat.cast_ne_zero.2 p.1.ne')).1
    (((h5 g 𝔩 τ h).2.2.2.2.2 N v p).2.1 _ (toR_mem_rs₃ hA) ▸ ((h5 g 𝔩' τ' h').2.2.2.2.2 N v p').1 _))

theorem conj_mem_realSpan {γ : Sp g} {𝔩 𝔩' : Lie g} (h : IsConjugateLieAlgebra (toQ γ.1) 𝔩 𝔩') {Y} (hY : Y ∈ rs 𝔩) :
    intMatrixToReal γ.1 * Y * intMatrixToReal γ⁻¹.1 ∈ rs 𝔩' :=
  rs_le_of_toR_mem (P := (rs 𝔩').comap (LinearMap.mulRight ℝ (intMatrixToReal γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (intMatrixToReal γ.1)))
    (fun A hA => by
      have := toR_mem_rs₃ ((h A).1 hA)
      rwa [← toQ_inv, toR_mul, toR_mul, toR_toQ_eq_intMatrixToReal, toR_toQ_eq_intMatrixToReal] at this) hY

theorem pin_conj_act (h2 : L2) {γ : Sp g} {𝔩 𝔩' : Lie g} (h : IsConjugateLieAlgebra (toQ γ.1) 𝔩 𝔩') {t τ} (hτ : τ ∈ siegel g)
    (p : Pin 𝔩 t τ) : Pin 𝔩' (γ.1 * t * γ⁻¹.1) (act γ.1 τ) := by
  have i1 : toQ γ⁻¹.1 * toQ γ.1 = 1 := by rw [← toQ_mul, inv_mul, toQ_one]
  have i2 := mul_eq_one_comm.1 i1
  have i3 := inv_mulR γ
  simp only [IsConjugateLieAlgebra, ← toQ_inv] at h
  rw [Pin, toQ_mul, toQ_mul, cx_act_eq_conj h2 γ hτ]
  refine ⟨(h _).1 p.1, fun A' hA e => ?_⟩
  obtain ⟨A, rfl⟩ : ∃ A, A' = toQ γ.1 * A * toQ γ⁻¹.1 := ⟨toQ γ⁻¹.1 * A' * toQ γ.1, by
    rw [mul_assoc, mul_assoc, i2, mul_one, ← mul_assoc, i2, one_mul]⟩
  have := p.2 A ((h A).2 hA) (by
    simpa only [← mul_assoc, i1, one_mul, show ∀ x, x * toQ γ⁻¹.1 * toQ γ.1 = x from fun x => by
      rw [mul_assoc, i1, mul_one]] using congrArg (fun x => toQ γ⁻¹.1 * x * toQ γ.1) e)
  rw [toR_mul, toR_mul, toR_toQ_eq_intMatrixToReal, toR_toQ_eq_intMatrixToReal]
  linear_combination (norm := noncomm_ring) intMatrixToReal γ.1 * (this + cx τ * i3 * toR A - toR A * i3 * cx τ) *
    intMatrixToReal γ⁻¹.1

theorem off (h1 : L1) (h5 : L5) (h10 : TightHullExists) {𝔫 𝔷 : Lie g} {τ D v} (h : Tight 𝔫 τ) (hz : Nor 𝔷 τ)
    (hc : ∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A)
    (hm : ∀ Y, IsSymplecticLie Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ rs 𝔷) (p : IsProj 𝔷 D v) :
    (D : ℝ) • cx τ - app (intMatrixToReal v) (cx τ) ∈ rs 𝔫 := by
  obtain ⟨A, a1, a2⟩ := (h5 g 𝔫 τ h.1).2.2.2.2.1
  obtain ⟨-, q0, -, -, -, q⟩ := h5 g 𝔷 τ hz
  obtain ⟨q1, q2, q3, -⟩ : (∀ Y, app (intMatrixToReal v) Y ∈ rs 𝔷) ∧ (∀ Y ∈ rs 𝔷, app (intMatrixToReal v) Y = (D : ℝ) • Y) ∧
    (∀ Y Z, (app (intMatrixToReal v) Y * Z).trace = (Y * app (intMatrixToReal v) Z).trace) ∧ _ := q D v p
  have m := hm (cx τ - A) (by
    have s1 : _ = _ := ((h1 g).1 τ h.1.1).2.1
    have s2 : _ = _ := isSp_of_mem_realSpan₂ h.1.2.1 a1
    rw [IsSymplecticLie, transpose_sub]
    linear_combination (norm := noncomm_ring) s1 - s2) fun B hB => (a2 _ (toR_mem_rs₃ hB)).1
  have k : ∀ Z ∈ rs 𝔷, (A * Z).trace = 0 := fun Z hZ => trace_mul_eq_zero_of_mem_rs (fun B hB => by
    rw [trace_mul_comm]
    refine trace_mul_eq_zero_of_mem_rs (fun C hC => ?_) a1
    rw [← toR_mul, trace_toR₂, Rat.cast_eq_zero]
    refine (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ B))).2 ?_
      (((h10 g 𝔫 τ).2 h).2.1 C hC)
    rintro _ ⟨a, ha, b, -, rfl⟩
    change (B * (a * b - b * a)).trace = 0
    rw [← trace_bracket_mul_eq_trace_mul_bracket, hc a ha B hB, sub_self, zero_mul, trace_zero]) hZ
  have := q0 _ (sub_mem (q1 (cx τ)) (Submodule.smul_mem _ (D : ℝ) m)) fun Z hZ => by
    rw [sub_mul, trace_sub, q3, q2 Z hZ, mul_smul_comm, smul_mul_assoc, sub_mul, smul_sub, trace_sub,
      trace_smul _ (A * Z), k Z hZ, smul_zero, sub_zero, sub_self]
  rw [sub_eq_zero.1 this, ← smul_sub, sub_sub_cancel]
  exact Submodule.smul_mem _ _ a1

theorem t3 (h1 : L1) (h2 : L2) (h3 : L3) (h4 : L4) (h5 : L5) (h9 : L9) (h10 : TightHullExists) (h12 : LieTransportOfStructure)
    (s4 : S4) (s5 : S5) (ls : ReducedIntegralTensorBound) (d1 : D1b) (z2 : MumfordTateComplexity.Z2) (g6 : G6) (ta : T3a) (tb : T3b) : T3 :=
    fun g c hc => by
  obtain ⟨a, Ha⟩ := cen (g := g) h1 h3 h4 d1 z2 g6 hc
  obtain ⟨C1, H1⟩ := ta g c hc
  obtain ⟨C2, H2⟩ := ls g c hc
  obtain ⟨c', hc', w⟩ := s4 g c hc
  obtain ⟨C3, H3⟩ := s5 (SymplecticIndex g) c' hc'
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max (max C1 C2) (max C3 1)) (one_lt_two (α := ℝ))
  simp only [max_lt_iff] at hk
  let ι := Option ((SymplecticIndex g × SymplecticIndex g) × SymplecticIndex g × SymplecticIndex g ⊕ (SymplecticIndex g × SymplecticIndex g) × SymplecticIndex g × SymplecticIndex g ⊕ SymplecticIndex g × SymplecticIndex g)
  refine ⟨(k + (a + 1) * 2 + 2) * Fintype.card ι, fun τ X Y r => ?_⟩
  obtain ⟨S, S1, S2⟩ := count ((X + Y + 2) ^ (k + (a + 1) * 2)) (fun (d : ι → ℤ) (p : Pt g) =>
    ∃ 𝔩, Nor 𝔩 p ∧ IsProj 𝔩 X (of fun i j => d (some (.inr (.inl (i, j))))) ∧
      Pin 𝔩 (of fun i j => d (some (.inr (.inr (i, j))))) p ∧ (d none : ℝ) ≠ 0 ∧
      (d none : ℝ) • cx p - app (intMatrixToReal (of fun i j => d (some (.inl (i, j))))) (cx τ) ∈ rs 𝔩) (by
    rintro d p q ⟨𝔩, p1, p2, p3, p4, p5⟩ ⟨𝔩', q1, q2, q3, -, q5⟩
    obtain rfl := le_antisymm (proj_le h3 h5 p1 q1 p2 q2) (proj_le h3 h5 q1 p1 q2 p2)
    refine tb g 𝔩 _ q p q1 ⟨p1.1, ((rs 𝔩).smul_mem_iff p4).1 ?_⟩ q3 p3
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem p5 q5)
  refine ⟨S, S1.trans ?_, fun 𝔫 t τ' γ h d hw p hY r' => ?_⟩
  · rw [pow_mul _ (_ + 2), pow_add _ _ 2]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.one_le_pow (k + (a + 1) * 2) (X + Y + 2) (by omega)
    have := Nat.mul_le_mul_left ((X + Y + 2) ^ (k + (a + 1) * 2))
      (Nat.pow_le_pow_left (Nat.le_add_left 2 (X + Y)) 2)
    omega
  have X0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have Y0 : (0 : ℝ) ≤ Y := Y.cast_nonneg
  obtain ⟨𝔷, D, z1, z3, z4, z5, z6⟩ := Ha 𝔫 τ X (X + Y + 2) (by linarith) r h.1 d
  obtain ⟨v, pv⟩ := ((h5 g 𝔷 τ z1).2.2.2.1 D).1 z5
  obtain ⟨a1, -, a2⟩ := h12 g _ ((h2 g).2.1 γ).1
  obtain ⟨𝔩, cj⟩ := a1 𝔫
  obtain ⟨-, a3, a4⟩ := a2 _ _ cj
  have n' := (a4 τ' hw.1).1 ((h9 g 𝔫 τ h.1).2.1 τ' hw).1
  rw [← (h2 g).1] at n'
  obtain ⟨v', b1, b2⟩ := H2 𝔩 _ X r' n' (a3 γ rfl X d)
  have p' := pin_conj_act h2 cj hw.1 p
  refine S2 (fun o => o.elim D (Sum.elim (fun i => (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v) i.1 i.2)
    (Sum.elim (fun i => v' i.1 i.2) fun i => (γ.1 * t * γ⁻¹.1) i.1 i.2))) _ ?_
    ⟨𝔩, n', ⟨d.1, b2⟩, p', by simpa using z5.1.ne', ?_⟩
  · have x1 : (1 : ℝ) ≤ X + Y + 2 := by linarith
    have e1 := le_self_pow₀ x1 a.succ_ne_zero
    have e2 := z6.trans (pow_le_pow_right₀ x1 a.le_succ)
    have e3 := le_self_pow₀ (x1.trans e1) two_ne_zero
    have fin : ∀ {s C y : ℝ}, s ≤ C * y → C < 2 ^ k → 0 ≤ y → y ≤ ((X + Y + 2) ^ (a + 1)) ^ 2 →
        s ≤ ((X + Y + 2) ^ (k + (a + 1) * 2) : ℕ) := fun h0 h1 h2 h3 => h0.trans (by
      push_cast
      rw [pow_add _ k, pow_mul]
      exact mul_le_mul (h1.le.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) h3 h2
        (by positivity))
    rintro (_ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
    · exact fin (by simp) hk.2.2 D.cast_nonneg (e2.trans e3)
    · refine fin ?_ hk.1.1 (sq_nonneg _) (pow_le_pow_left₀ D.cast_nonneg e2 2)
      have := H1 𝔫 𝔷 τ τ' γ D v r h.1 z1 z3 hw r' pv j.1 j.2 i.1 i.2
      rwa [← transpose_transpose γ⁻¹.1, ← app_kron, ← app_mul, app_single] at this
    · exact fin (b1 i j) hk.1.2 (sq_nonneg _) (pow_le_pow_left₀ X0 (le_trans (by linarith) e1) 2)
    · have u := (isUnit_iff_isUnit_det _).1 ((h1 g).1 _ r'.1).2.2.1.isUnit
      have s : _ = _ := isSp_of_mem_realSpan₂ n'.2.1 (toR_mem_rs₃ p'.1)
      have s' := p'.2 _ p'.1 rfl
      rw [toR_toQ_eq_intMatrixToReal] at s s'
      have e : (intMatrixToReal (γ.1 * t * γ⁻¹.1))ᵀ * qf (act γ.1 τ') =
          -(qf (act γ.1 τ') * intMatrixToReal (γ.1 * t * γ⁻¹.1)) := by
        rw [qf]
        linear_combination (norm := noncomm_ring) -(s * cx (act γ.1 τ')) - J (Fin g) ℝ * s'
      refine fin (H3 _ _ (Y + 1) {γ.1 * t * γ⁻¹.1} (w _ r').1 (by linarith) (fun B hB => ?_) _ rfl ?_ i j)
        hk.2.1 (by linarith) (le_trans (by linarith) (e1.trans e3))
      · rw [hB, e, trace_mul_comm, neg_mul, mul_neg, mul_assoc (qf _), nonsing_inv_mul_cancel_left _ _ u,
          ← intMatrixToReal_mul, trace_neg, ← toR_toQ_eq_intMatrixToReal, trace_toR₂, toQ_trace, ← mul_assoc, trace_mul_comm]
        simp only [← mul_assoc, inv_mul, one_mul, show ∀ x, x * γ⁻¹.1 * γ.1 = x from fun x => by
          rw [mul_assoc, inv_mul, mul_one]]
        exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl)
      · rw [mul_assoc _ _ (qf _), e, mul_neg, nonsing_inv_mul_cancel_left _ _ u]
        exact neg_mem (Submodule.subset_span ⟨_, rfl, rfl⟩)
  · change ((D : ℤ) : ℝ) • _ - app (intMatrixToReal (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v)) _ ∈ _
    rw [intMatrixToReal_mul, app_mul, show intMatrixToReal (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ) = kroneckerMap (· * ·) (intMatrixToReal γ.1)
      (intMatrixToReal γ⁻¹.1)ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _, app_kron, transpose_transpose,
      cx_act_eq_conj h2 γ hw.1, ← smul_mul_assoc, ← mul_smul_comm, ← sub_mul, ← mul_sub, Int.cast_natCast]
    refine conj_mem_realSpan cj ?_
    simpa only [smul_sub, sub_add_sub_cancel] using add_mem (Submodule.smul_mem _ (D : ℝ) hw.2)
      (off h1 h5 h10 h z1 z3 z4 pv)

theorem t6a (h4 : L4) (h9 : L9) (h11 : SpecialDomainsAdmissible) (z2 : MumfordTateComplexity.Z2) (g6 : G6) {c : ℝ} (hc : 0 < c) :
    ∃ κ : ℕ, ∀ (𝔫 : Lie g) τ τ₁ X N₁, Reduced c τ₁ → Nor 𝔫 τ → 𝔫 ≤ mt τ → τ₁ ∈ ws 𝔫 τ → Den (st 𝔫) X →
      HasDerivedComplexity τ₁ N₁ → ∃ N, HasDerivedComplexity τ N ∧ N ≤ (X + N₁ + 2) ^ κ := by
  obtain ⟨κ, H⟩ := g6 g c hc
  obtain ⟨b, Z⟩ := z2 (SymplecticIndex g)
  refine ⟨(((κ + 2) * b + κ + 2) * b + κ + 2) * κ, fun 𝔫 τ τ₁ X N₁ r n hm hw d ⟨𝔨, ⟨a1, a2⟩, d'⟩ => ?_⟩
  have n1 := ((h9 g 𝔫 τ n).2.1 τ₁ hw).1
  have key : ∀ x ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule,
      ∀ y ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule, ∃ a ∈ 𝔫, ∃ b ∈ 𝔨 ⊓ 𝔫.normalizer,
        ∃ b' ∈ 𝔨 ⊓ 𝔫.normalizer, x * y - y * x = a + (b * b' - b' * b) := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    refine ⟨_, sub_mem (add_mem (𝔫.lie_mem ha ha') ((𝔫.mem_normalizer_iff b).1 hb.2 a' ha'))
      ((𝔫.mem_normalizer_iff b').1 hb'.2 a ha), b, hb, b', hb', ?_⟩
    simp only [Ring.lie_def]
    noncomm_ring
  let 𝔥 : Lie g := { 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule with
    lie_mem' := fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
      exact Submodule.mem_sup.2 ⟨a, ha, _, (𝔨 ⊓ 𝔫.normalizer).lie_mem hb hb', e.symm⟩ }
  have ad : Adm 𝔥 τ := ⟨n.1, fun x hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    have s1 : _ = _ := n.2.1 a ha
    have s2 : _ = _ := a1.2.1 b hb.1
    rw [IsSymplecticLie, transpose_add]
    linear_combination (norm := noncomm_ring) s1 + s2, sub_sub_cancel (cx τ₁) (cx τ) ▸ sub_mem
      (realSpan_mono₄ (𝔩' := 𝔥) (fun _ h => Submodule.mem_sup_right h) ((realSpan_inf₃ h4 _ _).ge
        ⟨a1.2.2, ((h4 g).2.2.1 𝔫 _).2 n1.2.2⟩))
      (realSpan_mono₄ (𝔩' := 𝔥) (fun _ h => Submodule.mem_sup_left h) hw.2)⟩
  have X0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have N0 : (0 : ℝ) ≤ N₁ := N₁.cast_nonneg
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = X + N₁ + 2 := ⟨_, rfl⟩
  have x2 : 2 ≤ x := by linarith
  have x1 := one_le_two.trans x2
  have xp := fun a => pow_nonneg (zero_le_one.trans x1) a
  have mo : ∀ {U : Set (Mat g ℚ)} {y : ℝ} {e a a' : ℕ}, MumfordTateComplexity.Small U ((y + 2) ^ e) → 0 ≤ y →
      (y + 2) ^ e ≤ x ^ a → a ≤ a' → MumfordTateComplexity.Small U (x ^ a') := fun h h0 h1 h2 =>
    (Z _ (by positivity)).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  have s1 := fun a => mo (a' := a + κ) ((H 𝔫 τ₁ n1).1 X r d) X0
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ a)
  have s2 := mo ((H 𝔨 τ₁ ((h11 g τ₁).2.1 𝔨 a1).1).1 N₁ r d') N0
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ ((κ + 2) * b))
  have s3 := mo ((Z _ (xp _)).2.2 𝔫.toSubmodule 𝔫.toSubmodule (s1 0) (s1 0)).2.2 (xp _)
    (up x2 (xp _) (by rw [zero_add]) b) (Nat.le_add_right _ κ)
  have s4 := mo ((Z _ (xp _)).2.2 𝔨.toSubmodule 𝔫.normalizer.toSubmodule s2 (by
    convert s3 using 1
    exact Set.ext fun A => 𝔫.mem_normalizer_iff A)).2.1 (xp _) (up x2 (xp _) le_rfl b)
      (Nat.le_add_right _ κ)
  obtain ⟨N, b1, b2⟩ := (H 𝔥 τ ((h11 g τ).2.1 𝔥 ad).1).2 _ (xp _)
    ((Z _ (xp _)).2.2 𝔫.toSubmodule (𝔨 ⊓ 𝔫.normalizer).toSubmodule (s1 _) s4).1
  refine ⟨N, ⟨𝔥, ⟨ad, fun x hx y hy => ?_⟩, b1⟩, ?_⟩
  · obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
    exact e ▸ add_mem (hm ha) (((h4 g).2.2.2.2 τ₁ hw.1).2 _ (sub_add_cancel (cx τ₁) (cx τ) ▸ add_mem
      (realSpan_mono₄ hm hw.2) ((h4 g).2.2.2.2 τ n.1).1.2.2) (a2 b hb.1 b' hb'.1))
  · exact_mod_cast hx ▸ b2.trans (up x2 (xp _) le_rfl κ)

theorem t6 (rd : SiegelReductionExists) (h2 : L2) (h4 : L4) (h9 : L9) (h11 : SpecialDomainsAdmissible) (h12 : LieTransportOfStructure) (z2 : MumfordTateComplexity.Z2) (g4 : G4)
    (g6 : G6) : T6 := fun g => by
  obtain ⟨c, hc, R⟩ := rd g
  obtain ⟨κ, H⟩ := t6a (g := g) h4 h9 h11 z2 g6 hc
  refine ⟨κ, fun 𝔫 τ τ₁ X N₁ n hm hw d x => ?_⟩
  obtain ⟨γ, r⟩ := R τ₁ hw.1
  have s := ((h2 g).2.1 γ).1
  obtain ⟨a1, a0, a2⟩ := h12 g _ s
  obtain ⟨𝔩, cj⟩ := a1 𝔫
  obtain ⟨-, a3, a4⟩ := a2 _ _ cj
  obtain ⟨a5, -, -, a6, -⟩ := a4 τ n.1
  have u : IsUnit (toQ γ.1).det := SymplecticGroup.symplectic_det s
  obtain ⟨N, b1, b2⟩ := H 𝔩 _ _ X N₁ r (a5 n) (fun A hA => by
    have e : toQ γ.1 * ((toQ γ.1)⁻¹ * (A * toQ γ.1)) * (toQ γ.1)⁻¹ = A := by
      rw [mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv_cancel_right _ _ u]
    exact e ▸ ((a0 τ n.1).1 _).1 (hm ((cj _).2 (e.symm ▸ hA)))) (a6.subset ⟨τ₁, hw, ((h2 g).1 _ _).symm⟩)
    (a3 γ rfl X d) ((g4 g γ τ₁).1 N₁ x)
  have := (g4 g γ⁻¹ _).1 N b1
  rw [(h2 g).1, ← (((h2 g).2.2.2 _ s).2 τ n.1).2.2 _ ((h2 g).2.1 γ⁻¹).1, ← toQ_mul, inv_mul, toQ_one,
    ((h2 g).2.2.1 τ).1] at this
  exact ⟨N, this, b2⟩

end SiegelZilberPink.MumfordTateComplexityBound.T
