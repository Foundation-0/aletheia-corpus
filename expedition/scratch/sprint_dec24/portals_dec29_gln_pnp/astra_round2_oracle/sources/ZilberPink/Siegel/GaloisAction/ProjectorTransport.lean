import ZilberPink.MumfordTateComplexity.DescentStatements
import ZilberPink.Siegel.GaloisConjugation.Basic

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.MarkingGaloisAction
open Matrix Complex SiegelZilberPink.P1
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open SiegelZilberPink.MumfordTateComplexityBound (G2 G3 G7 IsDerivedAdmissible Hull)

theorem toQ_add₂ (A B : Mat g ℤ) : toQ (A + B) = toQ A + toQ B := by ext i j; simp [toQ]
theorem toQ_sub₂ (A B : Mat g ℤ) : toQ (A - B) = toQ A - toQ B := by ext i j; simp [toQ]
theorem toQ_zsmul (n : ℤ) (A : Mat g ℤ) : toQ (n • A) = (n : ℚ) • toQ A := by
  ext i j; simp only [toQ, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
theorem toR_mul (A B : Mat g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem toR_sub (A B : Mat g ℚ) : toR (A - B) = toR A - toR B := by ext i j; simp [toR]
theorem toR_mem_rs₂ {𝔩 : Lie g} {A : Mat g ℚ} (h : A ∈ 𝔩) : toR A ∈ rs 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem trace_toR_eq_cast (A : Mat g ℚ) : (toR A).trace = (A.trace : ℚ) := by simp [toR, Matrix.trace]
theorem tr_toQ (A : Mat g ℤ) : (toQ A).trace = (A.trace : ℤ) := by simp [toQ, Matrix.trace]
theorem trace_rd (N : ℕ) (A : Mat g ℤ) : (rd N A).trace = (A.trace : ℤ) := by simp [rd, Matrix.trace]
theorem mem_anti {τ : Pt g} {Y : Mat g ℝ} : Y ∈ anti τ ↔ cx τ * Y + Y * cx τ = 0 := Iff.rfl

theorem perp_comm (l1 : L1) (l5 : L5) (l9 : L9) (l4 : L4) (l11 : SpecialDomainsAdmissible) {𝔥 𝔩 : Lie g} {τ : Pt g}
    (a : IsDerivedAdmissible 𝔥 τ) (hl : Hull 𝔩 τ) {C : Mat g ℚ} (hC : C ∈ 𝔥) (o : ∀ Y ∈ 𝔩, (C * Y).trace = 0) :
    cx τ * toR C = toR C * cx τ := by
  have J2 := ((l1 g).1 τ a.1.1).1
  have am := ((l4 g).2.2.2.2 τ a.1.1).1
  have b1 : ∀ Z ∈ rs 𝔥, Z * toR C - toR C * Z ∈ rs (mt τ) := fun Z hZ => by
    induction hZ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have := toR_mem_rs₂ (a.2 A hA C hC)
      rwa [toR_sub, toR_mul, toR_mul] at this
    | zero => simp
    | add x y _ _ hx hy => convert add_mem hx hy using 1; noncomm_ring
    | smul c x _ hx => convert Submodule.smul_mem _ c hx using 1; rw [smul_sub, smul_mul_assoc, mul_smul_comm]
  have b2 : cx τ * toR C - toR C * cx τ ∈ rs 𝔩 := by
    refine (((l9 g _ τ ((l11 g τ).2.1 _ am).1).2.2.2.1 𝔩 hl.1.1).1.1 hl.2.2.ge) ⟨b1 _ a.1.2.2, mem_anti.2 ?_⟩
    rw [mul_sub, sub_mul, ← mul_assoc, mul_assoc (toR C), J2]; noncomm_ring
  have o' : ∀ Z ∈ rs 𝔩, (toR C * Z).trace = 0 := fun Z hZ => by
    induction hZ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      exact (congrArg Matrix.trace (toR_mul C A)).symm.trans (by rw [trace_toR_eq_cast, o A hA, Rat.cast_zero])
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
    | smul c x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]
  refine sub_eq_zero.1 ((l5 g 𝔩 τ hl.1.1).2.1 _ b2 fun Z hZ => ?_)
  induction hZ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have := o' _ (hl.1.1.2.2 A hA)
    rw [mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_comm (toR C * toR A), ← mul_assoc] at this
    rw [sub_mul, trace_sub, ← neg_sub, neg_eq_zero]
    exact this
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
  | smul c x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]

theorem cong_cancel {D N : ℕ} (h : 0 < D) {A B : Mat g ℤ} (c : Cong (D * N) ((D : ℤ) • A) ((D : ℤ) • B)) :
    Cong N A B := fun i j => by
  have := c i j
  rw [← smul_sub, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul] at this
  exact Int.dvd_of_mul_dvd_mul_left (by positivity) this

theorem carry_adm (l1 : L1) (l4 : L4) (l5 : L5) (l9 : L9) (l11 : SpecialDomainsAdmissible) (c0 : C0) (g2 : G2) (g3 : G3)
    (g7 : G7) {σ : ℂ ≃+* ℂ} {τ : Pt g} {u : ℕ → Mat g ℤ} (mk : Mark σ τ τ u)
    (h4 : Cong 4 (u 4) 1 ∨ Cong 4 (u 4) (-1)) {𝔥 : Lie g} (a : IsDerivedAdmissible 𝔥 τ) : Carry u 𝔥 𝔥 := by
  intro N N0 A hA
  obtain ⟨𝔩, hl⟩ := (g7 g τ mk.src).2.2.1
  have le : 𝔩 ≤ 𝔥 := hl.2.1.trans (((l4 g).2.2.2.2 τ mk.src).2 𝔥 a.1.2.2)
  obtain ⟨D, D0, hD⟩ := (l5 g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨B, hB, o⟩ := hD A
  have p : 0 < D * N := by positivity
  have eC : toQ ((D : ℤ) • A - B) = (D : ℚ) • toQ A - toQ B := by rw [toQ_sub₂, toQ_zsmul, Int.cast_natCast]
  have mC : toQ ((D : ℤ) • A - B) ∈ 𝔥 := eC ▸ sub_mem (𝔥.smul_mem _ hA) (le hB)
  have cC : Cong (D * N) _ _ := g2 g σ τ u mk h4 _ p ((D : ℤ) • A - B) (by
    have := perp_comm l1 l5 l9 l4 l11 a hl mC (eC ▸ o)
    rw [neg_mul, mul_neg]; exact congrArg Neg.neg this)
  obtain ⟨B', hB', cB⟩ := (g3 g σ τ u _ mk p).2 𝔩 hl B hB
  replace cB : Cong (D * N) _ _ := cB
  have c1 : Cong (D * N) ((D : ℤ) • (u (D * N) * A)) ((B' + ((D : ℤ) • A - B)) * u (D * N)) := by
    rw [cong_iff] at cB cC ⊢
    rw [add_mul, map_add, ← cB, ← cC, ← map_add, ← mul_add, add_sub_cancel, mul_smul_comm]
  obtain ⟨u', -, hu⟩ := (c0 g σ τ τ u mk).1
  have c2 : ∀ i j, (D : ℤ) ∣ (B' + ((D : ℤ) • A - B)) i j := fun i j => by
    have e := cong_mul (cong_refl _ (B' + ((D : ℤ) • A - B))) (hu _ p).2.1
    rw [← mul_assoc] at e
    have := cong_dvd (Dvd.intro N rfl) (cong_trans (cong_mul c1 (cong_refl _ (u' (D * N)))) e) i j
    rw [mul_one, smul_mul_assoc, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
    exact (dvd_sub_right (Dvd.intro _ rfl)).1 this
  choose E hE using c2
  have eE : B' + ((D : ℤ) • A - B) = (D : ℤ) • Matrix.of E := by ext i j; exact hE i j
  refine ⟨Matrix.of E, ?_, ?_⟩
  · have m : toQ (B' + ((D : ℤ) • A - B)) ∈ 𝔥 := toQ_add₂ B' _ ▸ add_mem (le hB') mC
    rw [eE, toQ_zsmul] at m
    have := 𝔥.smul_mem ((D : ℤ) : ℚ)⁻¹ m
    rwa [inv_smul_smul₀ (by positivity)] at this
  · rw [eE, smul_mul_assoc] at c1
    have co := mk.coh N (D * N) p (Dvd.intro_left D rfl)
    exact cong_trans (cong_mul co (cong_refl _ A))
      (cong_trans (cong_cancel D0 c1) (cong_mul (cong_refl _ _) (cong_symm co)))

theorem proj_tr {𝔥 : Lie g} {D : ℕ} {v : MatrixTensorSquare₂ g ℤ} (p : IsProj 𝔥 D v) (A : Mat g ℤ) {Y : Mat g ℤ} (h : toQ Y ∈ 𝔥) :
    (app v A * Y).trace = D * (A * Y).trace := by
  have := (p.2 A).2 _ h
  rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, ← toQ_mul, ← toQ_mul, tr_toQ, tr_toQ, sub_eq_zero,
    smul_eq_mul] at this
  exact_mod_cast this.symm
theorem app_cong {N : ℕ} (v : MatrixTensorSquare₂ g ℤ) {A B : Mat g ℤ} (h : Cong N A B) : Cong N (app v A) (app v B) := fun i j => by
  simp only [app, Matrix.sub_apply, Matrix.of_apply]
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun q _ => mul_sub (v _ q) _ _ ▸ (h q.1 q.2).mul_left _

theorem proj_carry {u u' : ℕ → Mat g ℤ} (coh : ∀ N N', 0 < N' → N ∣ N' → Cong N (u N) (u N'))
    (inv : ∀ N, 0 < N → Cong N (u' N * u N) 1 ∧ Cong N (u N * u' N) 1) {𝔥 𝔥' : Lie g} (k : Carry u 𝔥 𝔥')
    (k' : Carry u' 𝔥' 𝔥) {D : ℕ} {v v' : MatrixTensorSquare₂ g ℤ} (p : IsProj 𝔥 D v) (p' : IsProj 𝔥' D v') {N : ℕ} (N0 : 0 < N)
    {A B : Mat g ℤ} (h : Cong N (u N * A) (B * u N)) : Cong N (u N * app v A) (app v' B * u N) := by
  have q : 0 < D * N := Nat.mul_pos p.1 N0
  have d : N ∣ D * N := Dvd.intro_left D rfl
  have co := coh N _ q d
  obtain ⟨i1, i2⟩ := inv _ q
  obtain ⟨E, hE, cE⟩ := k _ q (app v A) (p.2 A).1
  have k2 := k' _ q
  generalize u (D * N) = U at *
  generalize u' (D * N) = U' at *
  have cB : Cong N (U * A * U') B := by
    have a := cong_iff.1 h
    have b := cong_iff.1 (cong_dvd d i2)
    rw [cong_iff] at co ⊢
    simp only [map_mul, map_one] at *
    rw [co] at a
    rw [a, mul_assoc, b, mul_one]
  have mZ : toQ (E - app v' (U * A * U')) ∈ 𝔥' := toQ_sub₂ E _ ▸ sub_mem hE (p'.2 _).1
  have cZ : Cong N E (app v' (U * A * U')) := fun i j => by
    obtain ⟨Y', hY', cY⟩ := k2 _ (p'.2 (single j i 1)).1
    have t1 := proj_tr p' (single j i 1) mZ
    have t2 := proj_tr p' (U * A * U') (p'.2 (single j i 1)).1
    have t3 := proj_tr p A hY'
    generalize app v' (single j i 1) = Y at *
    have t4 : ((D * N : ℕ) : ℤ) ∣ (Y * (E - app v' (U * A * U'))).trace := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, trace_mul_comm, sub_mul, trace_sub, t2]
      have s : ∀ X : Mat g ℤ, (((U * X * U' * Y).trace : ℤ) : ZMod (D * N)) = ((X * Y').trace : ℤ) := fun X => by
        rw [← trace_rd, ← trace_rd, mul_assoc, mul_assoc, map_mul, trace_mul_comm, map_mul, cong_iff.1 cY, mul_assoc,
          map_mul, mul_assoc, ← map_mul _ U', cong_iff.1 i1, map_one, mul_one, map_mul]
      have s2 : (((E * Y).trace : ℤ) : ZMod (D * N)) = ((U * app v A * U' * Y).trace : ℤ) := by
        rw [← trace_rd, ← trace_rd, map_mul _ _ Y, map_mul _ _ Y, map_mul _ _ U', cong_iff.1 cE, map_mul, mul_assoc _ (rd _ U),
          ← map_mul _ U, cong_iff.1 i2, map_one, mul_one]
      rw [Int.cast_sub, Int.cast_mul, s2, s, s, t3, Int.cast_mul, sub_self]
    rw [t1, trace_single_mul, one_smul, Nat.cast_mul] at t4
    exact Int.dvd_of_mul_dvd_mul_left (by have := p.1; positivity) t4
  exact cong_trans (cong_mul co (cong_refl _ _)) (cong_trans (cong_dvd d cE)
    (cong_mul (cong_trans cZ (app_cong v' cB)) (cong_symm co)))

theorem cong_app_of_cong (l1 : L1) (l4 : L4) (l5 : L5) (l9 : L9) (l11 : SpecialDomainsAdmissible) (c0 : C0) (g2 : G2) (g3 : G3)
    (g7 : G7) {σ : ℂ ≃+* ℂ} {τ : Pt g} {u : ℕ → Mat g ℤ} (mk : Mark σ τ τ u)
    (h4 : Cong 4 (u 4) 1 ∨ Cong 4 (u 4) (-1)) {𝔥 : Lie g} (a : IsDerivedAdmissible 𝔥 τ) {D : ℕ} {v : MatrixTensorSquare₂ g ℤ} (p : IsProj 𝔥 D v)
    {N : ℕ} (N0 : 0 < N) {A B : Mat g ℤ} (h : Cong N (u N * A) (B * u N)) :
    Cong N (u N * app v A) (app v B * u N) := by
  obtain ⟨u', mk', hu⟩ := (c0 g σ τ τ u mk).1
  refine proj_carry mk.coh (fun N h => ⟨(hu N h).1, (hu N h).2.1⟩)
    (carry_adm l1 l4 l5 l9 l11 c0 g2 g3 g7 mk h4 a)
    (carry_adm l1 l4 l5 l9 l11 c0 g2 g3 g7 mk' (h4.imp (fun h => ?_) fun h => ?_) a) p p N0 h
  all_goals
    have e := cong_iff.1 (hu 4 (by norm_num)).1
    rw [cong_iff] at h ⊢
    rw [map_mul, h] at e
    simpa [neg_eq_iff_eq_neg] using e

end SiegelZilberPink.MarkingGaloisAction
