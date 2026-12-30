import ZilberPink.MumfordTateComplexity.Descent.PointCount

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.MumfordTateComplexityBound.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem same (h1 : L1) (h5 : L5) (h9 : L9) {𝔩 𝔫 : Lie g} {τ} (h : 𝔩 ≤ 𝔫) (n : Nor 𝔩 τ) (n' : Nor 𝔫 τ)
    (hw : ws 𝔩 τ = ws 𝔫 τ) {A} (hA : A ∈ 𝔫) : ∃ B ∈ 𝔩, cx τ * toR (A - B) = toR (A - B) * cx τ := by
  obtain ⟨-, q0, ⟨N, hN, d⟩, -⟩ := h5 g 𝔩 τ n
  obtain ⟨m, A', hm, e⟩ := scale A
  obtain ⟨B, b1, b2⟩ := d A'
  have s := mul_ne_zero (show (N : ℚ) ≠ 0 from Nat.cast_ne_zero.2 hN.ne') hm
  have b3 : ((N : ℚ) * m)⁻¹ • toQ B ∈ 𝔩 := 𝔩.toSubmodule.smul_mem _ b1
  have j1 := ((h1 g).1 τ n.1).1
  refine ⟨_, b3, (sub_eq_zero.1 (q0 _ (sub_mem_comm_iff.1 (((h9 g 𝔫 τ n').2.2.2.1 𝔩 n).1.1 hw.ge
    ⟨commutator_mem_realSpan n' (toR_mem_rs₃ (sub_mem hA (h b3))), ?_⟩)) fun Z hZ => ?_)).symm⟩
  · generalize toR _ = C
    change cx τ * (cx τ * C - C * cx τ) + (cx τ * C - C * cx τ) * cx τ = 0
    linear_combination (norm := noncomm_ring) j1 * C - C * j1
  · rw [trace_bracket_mul_eq_trace_mul_bracket]
    refine trace_mul_eq_zero_of_mem_rs (fun Y hY => ?_) (commutator_mem_realSpan n hZ)
    rw [← toR_mul, trace_toR₂, Rat.cast_eq_zero, ← smul_eq_zero_iff_right s, ← trace_smul,
      ← smul_mul_assoc, smul_sub, smul_inv_smul₀ s, mul_smul, ← e, b2 Y hY]

theorem mt_commute_of_cx_commute (h4 : L4) {τ : Pt g} (h : τ ∈ siegel g) {C A} (hC : cx τ * toR C = toR C * cx τ)
    (hA : A ∈ mt τ) : A * C = C * A := by
  obtain ⟨𝔷, z1, z2⟩ := (h4 g).2.2.2.1 {C}
  exact (z1 A).1 (((h4 g).2.2.2.2 τ h).2 𝔷 ((z2 _).2 fun B hB => hB ▸ hC) hA) C rfl

theorem g7 (h1 : L1) (_h3 : L3) (h4 : L4) (h5 : L5) (h9 : L9) (h10 : TightHullExists) (h11 : SpecialDomainsAdmissible) : G7 :=
    fun g τ hτ => by
  obtain ⟨m1, m2⟩ := (h4 g).2.2.2.2 τ hτ
  have n := ((h11 g τ).2.1 _ m1).1
  have j1 := ((h1 g).1 τ hτ).1
  refine ⟨(h5 g _ τ n).2.2.1.imp fun N d => ⟨_, ⟨m1, fun A a B b => (mt τ).lie_mem a b⟩, d⟩,
    fun 𝔥 ⟨a1, a2⟩ => ?_, ((h10 g _ τ).1 n).imp fun 𝔩 h => ⟨h.2.1, h.1, h.2.2.1⟩,
    fun 𝔩 h A => same h1 h5 h9 h.2.1 h.1.1 n h.2.2, fun 𝔫 p hm n' => ?_⟩
  · rw [sd, md, md, show rs 𝔥 ⊓ anti τ = rs (mt τ) ⊓ anti τ from le_antisymm (fun Y hY => ⟨?_, hY.2⟩)
      (inf_le_inf_right _ (realSpan_mono₄ (m2 𝔥 a1.2.2)))]
    have k : cx τ * Y - Y * cx τ ∈ rs (mt τ) := rs_le_of_toR_mem (P := (rs (mt τ)).comap (LinearMap.mulRight ℝ Y -
      LinearMap.mulLeft ℝ Y)) (fun A hA => rs_le_of_toR_mem (P := (rs (mt τ)).comap (LinearMap.mulLeft ℝ (toR A) -
        LinearMap.mulRight ℝ (toR A))) (fun B hB => by
          have := toR_mem_rs₃ (a2 A hA B hB)
          rwa [toR_sub, toR_mul, toR_mul] at this) hY.1) a1.2.2
    have ha : cx τ * Y + Y * cx τ = 0 := hY.2
    have := commutator_mem_realSpan n k
    rw [show cx τ * (cx τ * Y - Y * cx τ) - (cx τ * Y - Y * cx τ) * cx τ = -(4 • Y) by
      linear_combination (norm := noncomm_ring) 3 • (j1 * Y) + Y * j1 - 2 • (cx τ * ha), neg_mem_iff,
      ← Nat.cast_smul_eq_nsmul ℝ] at this
    exact ((rs _).smul_mem_iff (by simp)).1 this
  · obtain ⟨𝔩, l1, l2, l3, l4⟩ := (h10 g 𝔫 τ).1 n'
    refine le_antisymm l1 (fun A hA => (Submodule.span_le (p := 𝔩.toSubmodule)).2 ?_ (p hA)) ▸ l2
    rintro _ ⟨A, hA, A', hA', rfl⟩
    obtain ⟨B, b1, b2⟩ := same h1 h5 h9 l1 l2.1 n' l3 hA'
    rw [show A * A' - A' * A = A * B - B * A by
      linear_combination (norm := noncomm_ring) mt_commute_of_cx_commute h4 hτ b2 (hm hA)]
    exact (𝔩.mem_normalizer_iff A).1 (l4 hA) B b1

theorem g8 (h4 : L4) (h11 : SpecialDomainsAdmissible) (d1 : D1b) (z2 : MumfordTateComplexity.Z2) (g6 : G6) (g7 : G7) : G8 := fun g c hc => by
  obtain ⟨κ, H⟩ := g6 g c hc
  obtain ⟨b, Z⟩ := z2 (SymplecticIndex g)
  obtain ⟨-, ⟨𝔰, s1, -⟩, -, s3, s4⟩ := h4 g
  refine ⟨(((b + 1 + 2) * b + b + 2) * b + κ + 2) * κ, fun 𝔩 τ N X r h d hX sm => ?_⟩
  obtain ⟨𝔢, e1, -⟩ := s3 (st (mt τ))
  obtain ⟨𝔷, z1, -⟩ := s3 (st 𝔢)
  obtain ⟨m1, -⟩ := s4 τ r.1
  have e2 : ∀ A, A ∈ 𝔢 ↔ cx τ * toR A = toR A * cx τ := fun A => (e1 A).trans
    ⟨fun h => (commute_of_mem_rs (fun B hB => by rw [← toR_mul, h B hB, toR_mul]) m1.2.2).symm,
      fun h B hB => (mt_commute_of_cx_commute h4 r.1 h hB).symm⟩
  have key : ∀ x ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule,
      ∀ y ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule, x * y - y * x ∈ 𝔩 := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    rw [show (a + b) * (a' + b') - (a' + b') * (a + b) = a * a' - a' * a by
      linear_combination (norm := noncomm_ring) (e1 b).1 hb.2.1 a' (h.2.1 ha') -
        (e1 b').1 hb'.2.1 a (h.2.1 ha) + (z1 b).1 hb.2.2 b' hb'.2.1]
    exact 𝔩.lie_mem ha ha'
  let 𝔥 : Lie g := { 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule with
    lie_mem' := fun {x y} hx hy => Submodule.mem_sup_left (key x hx y hy) }
  have ad : Adm 𝔥 τ := ⟨r.1, fun x hx => (s1 x).1 (sup_le (a := 𝔩.toSubmodule)
    (b := (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule) (c := 𝔰.toSubmodule) (fun A hA => (s1 A).2 (h.1.1.2.1 A hA)) (fun A hA => hA.1) hx), realSpan_mono₄ (𝔩' := 𝔥) (fun A hA => by
      obtain ⟨B, b1, b2⟩ := (g7 g τ r.1).2.2.2.1 𝔩 h A hA
      have := sub_mem hA (h.2.1 b1)
      exact Submodule.mem_sup.2 ⟨B, b1, A - B, ⟨(s1 _).2 (m1.2.1 _ this), (e2 _).2 b2, (z1 _).2
        fun C hC => ((e1 C).1 hC _ this).symm⟩, add_sub_cancel _ _⟩) m1.2.2⟩
  have X0 := N.cast_nonneg.trans hX
  have x2 : 2 ≤ X + 2 := by linarith
  have x1 := one_le_two.trans x2
  have xp := fun a => pow_nonneg (zero_le_one.trans x1) a
  have mo : ∀ {U : Set (Mat g ℚ)} {y : ℝ} {a a' : ℕ}, MumfordTateComplexity.Small U y → 0 ≤ y →
      y ≤ (X + 2) ^ a → a ≤ a' → MumfordTateComplexity.Small U ((X + 2) ^ a') := fun h h0 h1 h2 =>
    (Z _ h0).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  replace sm : MumfordTateComplexity.Small (st 𝔢) X := by
    convert sm using 1
    refine Set.ext fun A => (e2 A).trans ?_
    change _ ↔ -cx τ * toR A = toR A * -cx τ
    rw [neg_mul, mul_neg, neg_inj]
  have t1 : MumfordTateComplexity.Small (st 𝔷) ((X + 2) ^ b) := by
    convert ((Z X X0).2.2 𝔢.toSubmodule ⊥ sm fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
    exact Set.ext fun A => (z1 A).trans (forall₂_congr fun B _ => sub_eq_zero.symm)
  have t2 : MumfordTateComplexity.Small (st 𝔰) ((X + 2) ^ b) := by
    convert (Z X X0).2.1 _ (d1 g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * toQ _ + toQ _ * A = 0
    rw [← zero_sub, toQ_sub, toQ_J, show toQ (0 : Mat g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, IsSymplecticLie]
  have t3 := mo ((Z _ (xp _)).2.2 𝔢.toSubmodule 𝔷.toSubmodule (mo (a := 1) sm X0 (by linarith)
    (Nat.le_add_left 1 b)) (mo t1 (xp _) le_rfl b.le_succ)).2.1 (by positivity) (up x2 (xp _) le_rfl b)
    (Nat.le_add_right _ b)
  have t4 := mo ((Z _ (xp _)).2.2 𝔰.toSubmodule (𝔢 ⊓ 𝔷).toSubmodule (mo t2 (xp _) le_rfl
    (Nat.le_add_left b _)) t3).2.1 (by positivity) (up x2 (xp _) le_rfl b) (Nat.le_add_right _ κ)
  obtain ⟨N', b1, b2⟩ := (H 𝔥 τ ((h11 g τ).2.1 𝔥 ad).1).2 _ (xp _) ((Z _ (xp _)).2.2 𝔩.toSubmodule
    (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule (mo ((H 𝔩 τ h.1.1).1 N r d) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ _)) t4).1
  exact ⟨N', ⟨𝔥, ⟨ad, fun x hx y hy => h.2.1 (key x hx y hy)⟩, b1⟩, b2.trans (up x2 (xp _) le_rfl κ)⟩

theorem shift (d1 : D1b) {M : ℕ} (hM : 0 < M) {τ : Pt g} (h : τ ∈ siegel g) (a : SymplecticIndex g → ℤ) :
    ∃ (c : LevelCharacteristic g M) (ζ : ℂ), ζ ^ (8 * M ^ 2) = 1 ∧ (th τ fun i => (a i : ℚ) / M) = ζ * thetaNull₂ M τ c := by
  obtain ⟨t1, t2⟩ := (d1 g).2 τ h
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have M1 : (0 : ℤ) < M := Int.natCast_pos.2 hM
  obtain ⟨c, m, hc⟩ : ∃ (c : LevelCharacteristic g M) (m : SymplecticIndex g → ℤ), ∀ i, ((c i : ℕ) : ℤ) = a i + M * m i :=
    ⟨fun i => ⟨(a i % M).toNat, (Int.toNat_lt (Int.emod_nonneg _ M1.ne')).2 (Int.emod_lt_of_pos _ M1)⟩,
      fun i => -(a i / M), fun i => by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ M1.ne'), Int.emod_def]; ring⟩
  obtain ⟨z, hz⟩ : ∃ z : ℤ, MumfordTateComplexity.om (-J (Fin g) ℤ) (MumfordTateComplexity.zv m) (fun i => ((a i : ℚ) / M : ℚ)) = z / M :=
    ⟨m ⬝ᵥ (-J (Fin g) ℤ) *ᵥ a, by
      simp only [MumfordTateComplexity.om, MumfordTateComplexity.zv, dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div,
        mul_div_assoc, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]⟩
  have e1 : MumfordTateComplexity.ee (z / M / 2) ^ (8 * M ^ 2) = 1 := by
    rw [MumfordTateComplexity.ee, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (4 * M * z)]
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    congr 1
    push_cast
    field_simp
    ring
  have e2 : MumfordTateComplexity.Tr (-J (Fin g) ℤ) (MumfordTateComplexity.zv m) (thR τ) (fun i => ((a i : ℚ) / M : ℚ)) =
      MumfordTateComplexity.ee (z / M / 2) * thetaNull₂ M τ c := by
    rw [MumfordTateComplexity.Tr, hz, thetaNull₂, ← t2]
    congr 2
    ext i
    have : ((c i : ℕ) : ℝ) = a i + M * m i := by exact_mod_cast hc i
    simp [MumfordTateComplexity.zv, this, add_div, M0]
  rw [← t2]
  obtain p | p := t1.per m <;> rw [p] at e2
  · exact ⟨c, _, e1, e2⟩
  · exact ⟨c, -_, (Even.neg_pow ⟨4 * M ^ 2, by ring⟩ _).trans e1, by rw [neg_mul, ← e2, Pi.neg_apply, neg_neg]⟩

theorem t4 (h2 : L2) (d1 : D1b) (f1 : MumfordTateComplexity.F1) : T4 := fun g M c 𝒯 b hM => by
  classical
  have M8 : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (LevelCharacteristic g M → LevelCharacteristic g M)) ×ˢ
    Fintype.piFinset fun _ : LevelCharacteristic g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  refine ⟨F.card, fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, a4⟩ := f1 k (LevelCharacteristic g M × LevelCharacteristic g M) (fun p => ratio M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * thetaNull₂ M w.2 (w.1.1 p.2) / (w.1.2 p.1 * thetaNull₂ M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, κ0, v⟩ := m.val
      obtain ⟨π, ζ, z1, -, z2⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := z2 τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff M8.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 x2 using fun c : LevelCharacteristic g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (thetaNull₂ M τ c) = κ / s * (ξ c / ζ (f c) * thetaNull₂ M (act γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using z1 (f c)
        rw [x2] at this
        rw [s2, show σ (thetaNull₂ M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), act γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset M8 _).2 (by rw [div_pow, x1, z1, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [ratio, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero κ0 s0)]
  exact ⟨k₁, ⟨m.src, a1, a2 hζ, fun c₀ c => a4 (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩

end SiegelZilberPink.MumfordTateComplexityBound.T
