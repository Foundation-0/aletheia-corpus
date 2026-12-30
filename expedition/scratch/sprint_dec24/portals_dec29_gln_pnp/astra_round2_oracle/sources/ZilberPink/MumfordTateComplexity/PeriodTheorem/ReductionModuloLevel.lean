import ZilberPink.MumfordTateComplexity.PeriodTheorem.Nondegeneracy
import ZilberPink.MumfordTateComplexity.PeriodTheorem.Estimate.RationalComponents

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.MumfordTateComplexityBound
open Matrix Complex MumfordTateComplexity
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev rd (N : ℕ) : Mat g ℤ →+* Mat g (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix

theorem cong_iff_rd_eq {N : ℕ} {A B : Mat g ℤ} : SiegelZilberPink.Cong N A B ↔ rd N A = rd N B := by
  rw [← Matrix.ext_iff]
  exact forall₂_congr fun i j => dvd_sub_comm.trans (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).symm

theorem cong_dvd {N N' : ℕ} {A B : Mat g ℤ} (d : N ∣ N') (h : SiegelZilberPink.Cong N' A B) : SiegelZilberPink.Cong N A B :=
  fun i j => (Int.natCast_dvd_natCast.2 d).trans (h i j)

theorem ex_div (k : ℤ) (z : ℂ) : ex (k / z) = ex (1 / z) ^ k := by
  rw [ex, ex, ← exp_int_mul]
  congr 1
  ring

theorem ee_om_fr_eq_ex_pow (E : Mat g ℤ) (N : ℕ) (a b : SymplecticIndex g → ℤ) :
    ee (om E (fr N a) (fr N b) / 2) = ex (1 / (2 * N ^ 2 : ℕ)) ^ (a ⬝ᵥ E *ᵥ b) := by
  have : om E (fr N a) (fr N b) = (a ⬝ᵥ E *ᵥ b : ℤ) / N ^ 2 := by
    simp only [om, fr, dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← ex_div, this, ee, ex]
  congr 2
  push_cast
  ring

theorem tr_zero (E : Mat g ℤ) (N : ℕ) (θ : (SymplecticIndex g → ℝ) → ℂ) : Tr E (fr N 0) θ = θ := by
  ext p
  simp [Tr, show fr N (0 : SymplecticIndex g → ℤ) = 0 from funext fun i => by simp [fr], om, ee]

theorem th_fr (d : D1b) {τ : Pt g} (h : τ ∈ siegel g) (N : ℕ) (a : SymplecticIndex g → ℤ) :
    (th τ fun i => (a i : ℚ) / N) = thR τ (fr N a) := by
  rw [← ((d g).2 τ h).2]
  congr 1
  ext i
  simp [fr]

theorem nul_eq_thR_torsion (d : D1b) {τ : Pt g} (h : τ ∈ siegel g) (M : ℕ) (c : LevelCharacteristic g M) :
    thetaNull₂ M τ c = thR τ (fr M fun i => (c i : ℕ)) := by
  rw [← th_fr d h, thetaNull₂]
  simp

theorem g3 (l10 : TightHullExists) (cj : WeaklySpecialConjugate) (d : D1b) : G3 := by
  intro g σ τ u N mk N0
  refine ⟨⟨?_, fun a b => ?_⟩, fun 𝔩 hl => ?_⟩
  · obtain ⟨κ, -, h⟩ := mk.val
    exact ⟨κ, 0, fun a => by rw [tr_zero, ← th_fr d mk.src, ← th_fr d mk.src, h N _ (by positivity) dvd_rfl]⟩
  · obtain ⟨k, h1, h2⟩ := mk.mul (2 * N ^ 2) (by positivity)
    obtain ⟨m, hm⟩ := cong_iff.1 h2
    have z := ex_prim (n := 2 * N ^ 2) (by positivity)
    rw [ee_om_fr_eq_ex_pow, ee_om_fr_eq_ex_pow, map_zpow₀, h1, ex_div, ← _root_.zpow_mul, ← vecMul_transpose (u _) a, ← dotProduct_mulVec,
      mulVec_mulVec, mulVec_mulVec, mul_neg, neg_mul, hm, neg_add, ← smul_neg, ← smul_neg, add_mulVec, smul_mulVec,
      smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, zpow_add₀ (z.ne_zero (by positivity)),
      smul_eq_mul, smul_eq_mul, _root_.zpow_mul _ (_ : ℕ), zpow_natCast, z.pow_eq_one, _root_.one_zpow, mul_one]
  · obtain ⟨𝔩', t, ca, fr, -, le, -⟩ := (cj g σ τ τ u mk).2 𝔩 hl.1
    obtain rfl : 𝔩' = 𝔩 := LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq
      (((l10 g 𝔩' τ).2 t).2.2 𝔩 τ hl.1.1 (hl.2.2 ▸ fun x hx =>
        ⟨hx.1, Submodule.span_mono (Set.image_mono (le hl.2.1)) hx.2⟩)) fr)
    exact ca N N0

theorem g1 (base : ThetaBaseExists) (a1 : GaloisMarkingExists) (a4 : GaloisMarkingComposition) (d : D1b) (c2 : C2a) : G1 := by
  intro g
  refine lev_imp (lev_and (base g 1 one_pos) (a1 g)) ?_
  rintro M hM ⟨⟨m4, 𝒯, B⟩, a1⟩ τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast ex_prim (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (root_mem hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), ex_div] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : SiegelZilberPink.Cong (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, κ0, h⟩ := mk.val
  replace h : ∀ c, σ (thetaNull₂ M τ c) = κ * thetaNull₂ M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [tr_zero] at p
    rw [nul_eq_thR_torsion d hk.1, nul_eq_thR_torsion d mk.tgt, ← th_fr d hk.1, h M _ (by positivity) dvd_rfl, th_fr d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := cong_iff.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, red, red, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, T0⟩ := B.chi τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 T0 c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * thetaNull₂ M τ c₀ / σ (thetaNull₂ M τ c₀), div_ne_zero (mul_ne_zero κ0 n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [ratio, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have γ4 := (B.cong γ hγ).imp (cong_dvd (m4.mul_left 2)) (cong_dvd (m4.mul_left 2))
  have d4 : 4 ∣ 2 * M ^ 2 := (m4.pow two_ne_zero).mul_left 2
  have u4 := (cong_iff_rd_eq.1 (mk.coh 4 _ (by positivity) d4)).trans (cong_iff_rd_eq.1 (cong_dvd d4 u1))
  refine ⟨_, (a4 g).1 σ _ _ _ _ _ _ mk ((a4 g).2 γ τ' mk.tgt γ4), ?_⟩
  simpa only [cong_iff_rd_eq, map_mul, u4, map_one, mul_one] using γ4

theorem iso {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] {U V x x' y y' ω : Matrix n n R} {k : ℤ}
    (hω : ω * ω = -1) (hk : Uᵀ * ω * U = k • ω) (hV : V * U = 1) (hx : U * x = x' * U) (hy : U * y = y' * U) :
    (x'ᵀ * ω * y' * ω).trace = (xᵀ * ω * y * ω).trace := by
  have hU := mul_eq_one_comm.1 hV
  obtain rfl : U * x * V = x' := by rw [hx, mul_assoc, hU, mul_one]
  obtain rfl : U * y * V = y' := by rw [hy, mul_assoc, hU, mul_one]
  have e1 : k • V = -(ω * (Uᵀ * ω)) := by
    rw [← mul_one (Uᵀ * ω), ← hU, ← mul_assoc _ U, hk, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hω, neg_one_mul,
      smul_neg, neg_neg]
  have e2 : k • V * (ω * Vᵀ) = ω := by
    rw [e1, neg_mul, mul_assoc, mul_assoc, ← mul_assoc ω ω, hω, neg_one_mul, mul_neg, ← transpose_mul, hV,
      transpose_one, mul_neg, mul_one, neg_neg]
  calc _ = (Vᵀ * (xᵀ * (Uᵀ * ω * U) * y * (V * ω))).trace := by simp only [transpose_mul, mul_assoc]
    _ = (xᵀ * ω * y * (k • V * (ω * Vᵀ))).trace := by
      rw [trace_mul_comm, hk]
      simp only [mul_assoc, smul_mul_assoc, mul_smul_comm]
    _ = _ := by rw [e2]

theorem link_int {u u' : ℕ → Mat g ℤ} (coh : ∀ N N', 0 < N' → N ∣ N' → SiegelZilberPink.Cong N (u N) (u N'))
    (iv : ∀ N, 0 < N → SiegelZilberPink.Cong N (u' N * u N) 1) {ψ : Mat g ℤ} {φ : Mat g ℚ} (h : Link u u (toQ ψ) φ) :
    ∃ ψ', toQ ψ' = φ ∧ ∀ N, 0 < N → SiegelZilberPink.Cong N (u N * ψ) (ψ' * u N) := by
  obtain ⟨D, A, B, D0, hA, hB, h⟩ := h
  obtain rfl : A = (D : ℤ) • ψ := eq_of_zq_eq (hA.trans (cast_smul_compat D ψ).symm)
  obtain ⟨m, rfl⟩ : ∃ m, B = (D : ℤ) • m := by
    have a := cong_iff_rd_eq.1 (h D D0)
    have b := mul_eq_one_comm.1 ((map_mul _ _ _).symm.trans ((cong_iff_rd_eq.1 (iv D D0)).trans (map_one _)))
    have c : rd D ((D : ℤ) • ψ) = rd D 0 := cong_iff_rd_eq.1 (cong_iff.2 ⟨ψ, (zero_add _).symm⟩)
    rw [map_mul, map_mul, c, map_zero, mul_zero] at a
    simpa using cong_iff.1 (cong_iff_rd_eq.2 (show rd D B = rd D 0 by
      rw [← mul_one (rd D B), ← b, ← mul_assoc, ← a, zero_mul, map_zero]))
  refine ⟨m, smul_right_injective _ (show (D : ℚ) ≠ 0 by positivity) ((cast_smul_compat D m).symm.trans hB), fun N N0 => ?_⟩
  rw [cong_iff_rd_eq, map_mul, map_mul, cong_iff_rd_eq.1 (coh N (D * N) (by positivity) (dvd_mul_left _ _)), ← map_mul, ← map_mul,
    ← cong_iff_rd_eq]
  intro i j
  have := h (D * N) (by positivity) i j
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Nat.cast_mul] at this
  exact (mul_dvd_mul_iff_left (by positivity)).1 this

theorem form_pos (l1 : L1) {τ : Pt g} (h : τ ∈ siegel g) {x : Mat g ℤ} (c : cx τ * qr (zq x) = qr (zq x) * cx τ)
    (hx : x ≠ 0) : 0 < -(xᵀ * J _ ℤ * x * J _ ℤ).trace := by
  obtain ⟨sq, -, p, -⟩ := (l1 g).1 τ h
  have := tr_pos p p.inv fun h : qr (zq x) = 0 => hx (eq_of_zq_eq (qr_inj (h.trans (map_zero (qR.comp intMatrixToRatHom)).symm)))
  have iq : (qf τ)⁻¹ = -(cx τ * J _ ℝ) := inv_eq_right_inv (by
    rw [qf, neg_mul_neg, mul_assoc, ← mul_assoc (cx τ), sq, neg_one_mul, mul_neg, J_squared, neg_neg])
  have jj : qr (zq (J (Fin g) ℤ)) = J _ ℝ := by
    ext (i | i) (j | j) <;> simp [qr, zq, J, one_apply] <;> split_ifs <;> simp
  rw [iq, qf, mul_neg, mul_neg, neg_mul, neg_mul, neg_neg, mul_assoc _ _ (qr _), mul_assoc (J _ ℝ), c,
    mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (cx τ), sq, neg_one_mul, mul_neg, mul_neg, mul_neg, trace_neg, ← jj,
    show (qr (zq x))ᵀ = qr (zq xᵀ) from rfl, ← qr_mul, ← qr_mul, ← qr_mul, ← intMatrixToRat_mul, ← intMatrixToRat_mul, ← intMatrixToRat_mul, tr_qr,
    trace_zq, ← mul_assoc, ← mul_assoc] at this
  exact_mod_cast this

theorem int_ext {a b : ℤ} (h : ∀ n : ℕ, 0 < n → (a : ZMod n) = b) : a = b :=
  (sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1
    (h ((b - a).natAbs + 1) (by omega))) (by omega))).symm

theorem trace_form_cast_zmod_eq_of_cong {n : ℕ} {k : ℤ} {u v x x' y y' : Mat g ℤ} (hk : SiegelZilberPink.Cong n (uᵀ * J _ ℤ * u) (k • J _ ℤ))
    (hv : SiegelZilberPink.Cong n (v * u) 1) (hx : SiegelZilberPink.Cong n (u * x) (x' * u)) (hy : SiegelZilberPink.Cong n (u * y) (y' * u)) :
    (((x'ᵀ * J (Fin g) ℤ * y' * J (Fin g) ℤ).trace : ℤ) : ZMod n) = ((xᵀ * J (Fin g) ℤ * y * J (Fin g) ℤ).trace : ℤ) := by
  have t : ∀ x : Mat g ℤ, ((x.trace : ℤ) : ZMod n) = (rd n x).trace := fun x =>
    AddMonoidHom.map_trace (Int.castRingHom (ZMod n)) x
  have r : ∀ x : Mat g ℤ, rd n xᵀ = (rd n x)ᵀ := fun _ => rfl
  simp only [cong_iff_rd_eq, t, r, map_mul, map_zsmul, map_one] at hk hv hx hy ⊢
  exact iso (by rw [← map_mul, J_squared, map_neg, map_one]) hk hv hx hy

theorem g2 (l1 : L1) (a3 : GaloisMarkingInverse) (f0 : F0) : G2 := by
  intro g σ τ u mk h4 N N0 ψ hψ
  obtain ⟨⟨u', -, iv⟩, a3⟩ := a3 g σ τ τ u mk
  let A : AddSubgroup (Mat g ℤ) := ((Subring.centralizer {cx τ}).comap (qR.comp intMatrixToRatHom)).toAddSubgroup
  have hA : ∀ x, x ∈ A ↔ cx τ * qr (zq x) = qr (zq x) * cx τ := fun x => forall_eq
  clear_value A
  have : ∀ x : A, ∃ y : A, ∀ N, 0 < N → SiegelZilberPink.Cong N (u N * x.1) (y.1 * u N) := fun x => by
    obtain ⟨φ, l, c⟩ := a3 _ ((hA x).1 x.2)
    obtain ⟨y, rfl, h⟩ := link_int mk.coh iv l
    exact ⟨⟨y, (hA y).2 c⟩, h⟩
  choose ρ hρ using this
  let B : A →+ A →+ ℤ := .mk' (fun x => .mk' (fun y => -(x.1ᵀ * J _ ℤ * y.1 * J _ ℤ).trace) fun y z => by
    rw [AddSubgroup.coe_add, mul_add, add_mul, trace_add, neg_add]) fun x z => AddMonoidHom.ext fun y => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, AddSubgroup.coe_add, transpose_add, add_mul,
        trace_add, neg_add]
  have := f0 A B ρ (fun x y => congrArg Neg.neg ?_) (fun x hx => ?_) (fun x y => congrArg Neg.neg ?_) (fun x => ?_)
    ⟨ψ, (hA ψ).2 (by simpa using hψ)⟩
  · have e := hρ ⟨ψ, (hA ψ).2 (by simpa using hψ)⟩ N N0
    rwa [this] at e
  · rw [← trace_transpose, transpose_mul, trace_mul_comm]
    simp [mul_assoc]
  · exact form_pos l1 mk.src ((hA _).1 x.2) fun h => hx (Subtype.ext h)
  · refine int_ext fun n n0 => ?_
    obtain ⟨k, -, hk⟩ := mk.mul n n0
    exact trace_form_cast_zmod_eq_of_cong hk (iv n n0) (hρ x n n0) (hρ y n n0)
  · obtain ⟨m, hm⟩ := cong_iff.1 (cong_iff_rd_eq.2 (show rd 4 (ρ x).1 = rd 4 x.1 by
      have := cong_iff_rd_eq.1 (hρ x 4 (by omega))
      obtain h | h := h4 <;> simpa only [map_mul, cong_iff_rd_eq.1 h, map_neg, map_one, one_mul, mul_one, neg_mul, mul_neg,
        neg_inj] using this.symm))
    have e : (ρ x - x).1 = 4 • m := (sub_eq_iff_eq_add'.2 hm).trans (natCast_zsmul m 4)
    refine ⟨⟨m, (hA m).2 ?_⟩, Subtype.ext e⟩
    have := (hA _).1 (ρ x - x).2
    rw [e, show qr (zq (4 • m)) = 4 • qr (zq m) from map_nsmul (qR.comp intMatrixToRatHom) 4 m, ← Nat.cast_smul_eq_nsmul ℝ,
      mul_smul_comm, smul_mul_assoc] at this
    exact smul_right_injective _ (by simp) this

end SiegelZilberPink.MumfordTateComplexityBound
