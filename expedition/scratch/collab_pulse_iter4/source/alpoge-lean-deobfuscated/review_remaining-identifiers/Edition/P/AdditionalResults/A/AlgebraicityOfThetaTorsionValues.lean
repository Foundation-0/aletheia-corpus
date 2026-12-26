/- Reading edition
Develops the exponential ex(t)=exp(πit), the symplectic pairing and rational
characteristic points, then uses finite character sums and projections to transfer
algebraic values of theta functions under symplectic transformations.
-/

import P.AdditionalResults.F.FourierCoefficientsOfThetaType

namespace Transcendence.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {F : V n → ℂ} {m : ℕ}

namespace PiIExponential

theorem ex_add (s t : ℂ) : ex (s + t) = ex s * ex t := by rw [ex, ex, ex, mul_add, exp_add]

theorem ex_zero : ex 0 = 1 := by simp [ex]

theorem ex_ne_zero (t : ℂ) : ex t ≠ 0 := exp_ne_zero _

theorem ex_intCast (k : ℤ) : ex k = (-1) ^ k := by rw [ex, mul_comm, exp_int_mul, exp_pi_mul_I]

theorem ex_eq_of_sub_even {s t : ℂ} (k : ℤ) (h : s = t + 2 * k) : ex s = ex t := by
  rw [h, ex_add, show (2 * k : ℂ) = (2 * k : ℤ) by push_cast; rfl, ex_intCast, _root_.zpow_mul]
  simp

theorem isAlgebraic_ex_rat (r : ℚ) : IsAlgebraic ℚ (ex r) := by
  refine IsAlgebraic.of_pow (n := 2 * r.den) (by have := r.den_pos; omega) ?_
  rw [ex, ← exp_nat_mul, show ((2 * r.den : ℕ) : ℂ) * (Real.pi * I * r) = r.num * (2 * Real.pi * I) by
    rw [← Rat.cast_intCast (α := ℂ), ← Rat.mul_den_eq_num]; push_cast; ring, exp_int_mul_two_pi_mul_I]
  exact isAlgebraic_one

section
omit [DecidableEq n]
variable (a b c : V n) (l l' : (n → ℤ) × (n → ℤ))

theorem sym_add_left : sym (a + b) c = sym a c + sym b c := by simp [sym]; ring
theorem sym_add_right : sym a (b + c) = sym a b + sym a c := by simp [sym]; ring
theorem sym_smul_left (t : ℝ) : sym (t • a) b = t * sym a b := by simp [sym]; ring
theorem sym_smul_right (t : ℝ) : sym a (t • b) = t * sym a b := by simp [sym]; ring
theorem sym_neg_left : sym (-a) b = -sym a b := by simp [sym]; ring
theorem sym_antisymm : sym a b = -sym b a := by simp [sym, dotProduct_comm]
theorem sym_self : sym a a = 0 := by simp [sym, dotProduct_comm]

theorem sym_latticePoint : sym (localShiftPoint l) (localShiftPoint l') = (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) := by
  simp [sym, localShiftPoint, dotProduct]

omit [Fintype n] in
theorem latticePoint_add : localShiftPoint (l + l') = localShiftPoint l + localShiftPoint l' := by ext <;> simp [localShiftPoint]

omit [Fintype n] in
theorem latticePoint_zsmul (k : ℤ) : localShiftPoint (k • l) = (k : ℝ) • localShiftPoint l := by ext <;> simp [localShiftPoint]

omit [Fintype n] in
theorem latticePoint_zero : localShiftPoint (0 : (n → ℤ) × (n → ℤ)) = 0 := by ext <;> simp [localShiftPoint]

theorem translate_zero2 (F : V n → ℂ) : translateWitt 1 0 F = F := by funext a; simp [translateWitt, sym, ex]

theorem translate_smul (z : ℂ) (F : V n → ℂ) : translateWitt 1 a (z • F) = z • translateWitt 1 a F := by
  funext a; simp [translateWitt]; ring

theorem translate_finset_sum {ι : Type} (s : Finset ι) (F : ι → V n → ℂ) :
    translateWitt 1 a (∑ i ∈ s, F i) = ∑ i ∈ s, translateWitt 1 a (F i) := by
  funext a; simp [translateWitt, Finset.mul_sum]

end

section
omit [Fintype n] [DecidableEq n]
variable {a b : V n}

theorem isRat_latticePoint (l : (n → ℤ) × (n → ℤ)) : IsRat (localShiftPoint l) := ⟨1, l, one_ne_zero, by simp⟩

theorem isRat_add (ha : IsRat a) (hb : IsRat b) : IsRat (a + b) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  obtain ⟨k, l', h₃, h₄⟩ := hb
  refine ⟨j * k, (k : ℤ) • l + (j : ℤ) • l', mul_ne_zero h₁ h₃, ?_⟩
  rw [latticePoint_add, latticePoint_zsmul, latticePoint_zsmul, ← h₂, ← h₄]
  push_cast
  module

theorem isRat_zsmul (ha : IsRat a) (k : ℤ) : IsRat ((k : ℝ) • a) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  exact ⟨j, k • l, h₁, by rw [latticePoint_zsmul, ← h₂, smul_comm]⟩

def up (b : LayeredIndex n m) : (n → ℤ) × (n → ℤ) := (fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ))

theorem torsionPoint_eq_inv_smul (b : LayeredIndex n m) : point2 b = (m : ℝ)⁻¹ • localShiftPoint (up b) := by
  ext <;> simp [point2, localShiftPoint, up, div_eq_inv_mul]

theorem equivariant (b : LayeredIndex n m) : ∃ l, (m : ℝ) • point2 b = localShiftPoint l := by
  by_cases h : m = 0
  · exact ⟨0, by simp [h, latticePoint_zero]⟩
  · exact ⟨up b, by rw [torsionPoint_eq_inv_smul, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]⟩

theorem isRat_torsionPoint (b : LayeredIndex n m) : IsRat (point2 b) := by
  by_cases h : m = 0
  · exact ⟨1, 0, one_ne_zero, by rw [torsionPoint_eq_inv_smul]; simp [h, latticePoint_zero]⟩
  · exact (equivariant b).elim fun l hl => ⟨m, l, h, hl⟩

theorem reduce2 [NeZero m] (l : (n → ℤ) × (n → ℤ)) :
    ∃ r : LayeredIndex n m, ∀ c, ∃ l', up c + l = up (c + r) + (m : ℤ) • l' := by
  have k : ∀ z : ℤ, ∃ r : Fin m, ∀ c : Fin m, ∃ y : ℤ,
      (c : ℕ) + z = ((c + r : Fin m) : ℕ) + m * y := fun z => by
    have h : (0 : ℤ) < m := Int.natCast_pos.2 (NeZero.pos m)
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z h.ne')
    refine ⟨⟨r, by have := Int.emod_lt_of_pos z h; omega⟩, fun c => ⟨z / m + (c + r) / m, ?_⟩⟩
    rw [Fin.val_add]
    push_cast
    linear_combination -Int.emod_add_mul_ediv z m - Int.emod_add_mul_ediv (c + r) m + hr
  choose r y h using k
  exact ⟨(fun i => r (l.1 i), fun i => r (l.2 i)), fun c =>
    ⟨(fun i => y (l.1 i) (c.1 i), fun i => y (l.2 i) (c.2 i)),
      Prod.ext (funext fun i => h _ _) (funext fun i => h _ _)⟩⟩

end

theorem sum_residues_shift_invariant [NeZero m] {X : Type} [AddCommMonoid X] (φ : (n → ℤ) × (n → ℤ) → X)
    (h : ∀ l l', φ (l + (m : ℤ) • l') = φ l) (l : (n → ℤ) × (n → ℤ)) :
    ∑ c : LayeredIndex n m, φ (up c + l) = ∑ c : LayeredIndex n m, φ (up c) := by
  obtain ⟨r, hr⟩ := reduce2 (m := m) l
  rw [← Equiv.sum_comp (Equiv.addRight r) fun c : LayeredIndex n m => φ (up c)]
  exact Finset.sum_congr rfl fun c _ => (hr c).elim fun l' e => by rw [e, h]; rfl

omit [DecidableEq n] in
theorem isAlgebraic_ex_sym_of_isRat {a b : V n} (ha : IsRat a) (hb : IsRat b) (k : ℤ) :
    IsAlgebraic ℚ (ex (k * sym a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := sym_latticePoint l l'
  rw [← h₂, ← h₄, sym_smul_left, sym_smul_right] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * sym a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have hJCastNeZero : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert isAlgebraic_ex_rat (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem character_orthogonality [NeZero m] {c : LayeredIndex n m} (hc : c ≠ 0) :
    ∑ b : LayeredIndex n m, ex (-2 * sym (point2 b) (localShiftPoint (up c))) = 0 := by
  have m0 : (m : ℝ) ≠ 0 := NeZero.ne _
  obtain ⟨l, x, x₀, x₁⟩ : ∃ (l : (n → ℤ) × (n → ℤ)) (x : Fin m), x ≠ 0 ∧
      sym (localShiftPoint l) (localShiftPoint (up c)) = x := by
    by_cases h : c.2 = 0
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 fun e : c.1 = 0 => hc (Prod.ext e h)
      exact ⟨(0, Pi.single i (-1)), c.1 i, hi, by rw [sym_latticePoint]; simp [up]⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact ⟨(Pi.single i 1, 0), c.2 i, hi, by rw [sym_latticePoint]; simp [up]⟩
  have k := sum_residues_shift_invariant (m := m) (fun l => ex (-2 * sym ((m : ℝ)⁻¹ • localShiftPoint l) (localShiftPoint (up c))))
    (fun l l' => ex_eq_of_sub_even (-(l'.1 ⬝ᵥ (up c).2 - l'.2 ⬝ᵥ (up c).1)) (by
      rw [latticePoint_add, latticePoint_zsmul, smul_add, Int.cast_natCast, inv_smul_smul₀ m0, sym_add_left, sym_latticePoint]
      push_cast
      ring)) l
  simp only [latticePoint_add, smul_add, sym_add_left, ofReal_add, mul_add, ex_add, ← Finset.sum_mul,
    ← torsionPoint_eq_inv_smul] at k
  refine eq_zero_of_mul_eq_self_right (fun e => ?_) k
  rw [sym_smul_left, x₁, ex, exp_eq_one_iff] at e
  obtain ⟨j, hj⟩ := e
  have m1 : (m : ℂ) ≠ 0 := NeZero.ne _
  have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e : ((x : ℕ) : ℂ) = m * -j := by
    push_cast at hj
    field_simp at hj
    linear_combination -hj
  have e' : ((x : ℕ) : ℤ) = m * -j := by exact_mod_cast e
  exact x₀ (Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e'⟩) x.2))

noncomputable def S (l : (n → ℤ) × (n → ℤ)) (F : V n → ℂ) : V n → ℂ :=
  ex (l.1 ⬝ᵥ l.2 : ℤ) • translateWitt 1 (localShiftPoint l) F

theorem translate_shiftOp (l l' : (n → ℤ) × (n → ℤ)) (F : V n → ℂ) :
    translateWitt 1 (localShiftPoint l) (S l' F) = ex (l.1 ⬝ᵥ l.2 : ℤ) • S (l' + l) F := by
  rw [S, S, translate_smul, translate_translate2, smul_smul, smul_smul, ← ex_add, ← ex_add, latticePoint_add, add_comm (localShiftPoint l),
    sym_latticePoint]
  congr 1
  refine ex_eq_of_sub_even (-(l.1 ⬝ᵥ l.2) - l'.2 ⬝ᵥ l.1) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2]
  push_cast
  ring

theorem shiftOp_periodic (hm : Even m) (hl : ∀ l, translateWitt 1 ((m : ℝ) • localShiftPoint l) F = F)
    (l l' : (n → ℤ) × (n → ℤ)) : S (l + (m : ℤ) • l') F = S l F := by
  obtain ⟨k, rfl⟩ := hm
  conv_rhs => rw [S, ← hl l', translate_translate2, smul_smul, ← ex_add]
  rw [S, latticePoint_add, latticePoint_zsmul, Int.cast_natCast, sym_smul_left, sym_latticePoint]
  congr 1
  refine ex_eq_of_sub_even (2 * k * (l'.2 ⬝ᵥ l.1) + 2 * k ^ 2 * (l'.1 ⬝ᵥ l'.2)) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2,
    Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

noncomputable def P (b : LayeredIndex n m) (F : V n → ℂ) : V n → ℂ :=
  ∑ c : LayeredIndex n m, ex (-2 * sym (point2 b) (localShiftPoint (up c))) • S (up c) F

theorem sum_projections_eq_card_smul [NeZero m] : ∑ b : LayeredIndex n m, P b F = (Fintype.card (LayeredIndex n m) : ℂ) • F := by
  simp only [P]
  rw [Finset.sum_comm, Finset.sum_eq_single 0 (fun c _ hc => by
    rw [← Finset.sum_smul, character_orthogonality hc, zero_smul]) (by simp)]
  have : up (0 : LayeredIndex n m) = 0 := rfl
  rw [← Finset.sum_smul]
  simp [this, S, latticePoint_zero, translate_zero2, sym, ex_zero]

theorem projection_eq_smul_translate_theta [NeZero m] (h : CellAssignment Ω) (hm : Even m) (hF : IsHolomorphicAtIdentity Ω 1 F)
    (hl : ∀ l, translateWitt 1 ((m : ℝ) • localShiftPoint l) F = F) (b : LayeredIndex n m) :
    ∃ c : ℂ, P b F = c • translateWitt 1 (point2 b) (thetaChar Ω) := by
  have h₁ : IsHolomorphicAtIdentity Ω 1 (P b F) := Finset.sum_induction _ _ (fun _ _ => IsHolomorphicAtIdentity.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.translateWitt h _).smul _).smul _
  obtain ⟨u, hu⟩ := equivariant b
  have h₂ : ∀ l, translateWitt 1 (localShiftPoint l) (P b F) = ex (l.1 ⬝ᵥ l.2 : ℤ) • ex (2 * sym (point2 b) (localShiftPoint l)) • P b F := by
    intro l
    rw [P, translate_finset_sum, ← sum_residues_shift_invariant (fun c => ex (-2 * sym (point2 b) (localShiftPoint c)) • S c F) (fun c c' => by
      rw [shiftOp_periodic hm hl]
      congr 1
      refine ex_eq_of_sub_even (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [latticePoint_add, latticePoint_zsmul, sym_add_right, sym_smul_right, ← sym_smul_left, Int.cast_natCast, hu,
        sym_latticePoint]
      push_cast
      ring) l, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [translate_smul, translate_shiftOp, smul_comm, smul_smul (ex (2 * _)), ← ex_add, latticePoint_add, sym_add_right]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.uniqueness2 (h₁.translateWitt h (-point2 b)) fun l => by
    have e := congrArg (translateWitt 1 (-point2 b)) (h₂ l)
    rw [translate_translate2, translate_smul, translate_smul, ex_intCast, smul_comm, ← inv_smul_eq_iff₀ (ex_ne_zero _)] at e
    rw [← e, translate_translate2, add_comm, smul_smul, sym_antisymm (localShiftPoint l), sym_neg_left]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (ex_ne_zero _), ← ex_add]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← translate_smul, ← hc, translate_translate2, sym_neg_left, sym_self, add_neg_cancel, translate_zero2]
  simp [ex_zero]

section
variable (h : CellAssignment Ω) (h' : CellAssignment Ω') (T : V n →ₗ[ℝ] V n) (M : Matrix n n ℂ)
  (hM : ∀ a, remaining_condition Ω' (T a) = M *ᵥ remaining_condition Ω a) (hs : ∀ a b, sym (T a) (T b) = sym a b)

include h h' hM hs in
theorem isThetaType_theta_comp : IsHolomorphicAtIdentity Ω 1 fun a => thetaChar Ω' (T a) := by
  simpa using IsHolomorphicAtIdentity.abelianProd h (α := Unit) (k := 1) (l := fun _ => 1) (fun _ => h') (fun _ => h'.holomorphic)
    (fun _ => T) (fun _ => M) (fun _ => hM) (by simpa using hs)

include h' hs in
theorem theta_comp_ne_zero : (fun a => thetaChar Ω' (T a)) ≠ 0 := fun e => h'.thetaChar_ne_zero (funext fun y => by
  have : Function.Injective T := (injective_iff_map_eq_zero T).2 fun a ha => by
    have e := hs a (-a.2, a.1)
    rw [ha] at e
    simp only [sym, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, dotProduct_neg, sub_neg_eq_add,
      sub_zero] at e
    have h₁ : 0 ≤ a.1 ⬝ᵥ a.1 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h₂ : 0 ≤ a.2 ⬝ᵥ a.2 := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (dotProduct_self_eq_zero.1 (by linarith))
  obtain ⟨a, rfl⟩ := LinearMap.injective_iff_surjective.1 this y
  exact congrFun e a)

include h' hs in
theorem translate_theta_comp {u : V n} {l l' : (n → ℤ) × (n → ℤ)} (e : T u = localShiftPoint l + (2 : ℝ) • localShiftPoint l') :
    (translateWitt 1 u fun a => thetaChar Ω' (T a)) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • fun a => thetaChar Ω' (T a) := by
  funext a
  have k := congrFun (h'.translate_lattice_thetaChar (l + (2 : ℤ) • l')) (T a)
  rw [latticePoint_add, latticePoint_zsmul, Int.cast_ofNat, ← e, translateWitt, hs, ← map_add, ← ex_intCast,
    ex_eq_of_sub_even (s := ((l + (2 : ℤ) • l').1 ⬝ᵥ _ : ℤ)) (t := (l.1 ⬝ᵥ l.2 : ℤ))
      (l.1 ⬝ᵥ l'.2 + l'.1 ⬝ᵥ l.2 + 2 * (l'.1 ⬝ᵥ l'.2)) (by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add,
        Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring), ex_intCast] at k
  exact k

end

end PiIExponential

open PiIExponential

theorem CellAssignment.span_bounded_elements_eq_top (h : CellAssignment Ω) (hm : Even m) (h0 : m ≠ 0) (hF : IsHolomorphicAtIdentity Ω 1 F)
    (hl : ∀ l, translateWitt 1 ((m : ℝ) • localShiftPoint l) F = F) :
    ∃ c : LayeredIndex n m → ℂ, F = ∑ b, c b • translateWitt 1 (point2 b) (thetaChar Ω) := by
  have := NeZero.mk h0
  choose c hc using projection_eq_smul_translate_theta h hm hF hl
  have k : (Fintype.card (LayeredIndex n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun b => (Fintype.card (LayeredIndex n m) : ℂ)⁻¹ * c b, ?_⟩
  simp only [mul_smul, ← hc]
  rw [← Finset.smul_sum, sum_projections_eq_card_smul, inv_smul_smul₀ k]

theorem CellAssignment.hasAlgebraicValues_of_level (h : CellAssignment Ω) (h0 : m ≠ 0) (hF : IsHolomorphicAtIdentity Ω 1 F) (hn : F ≠ 0)
    (hl : ∀ l, translateWitt 1 ((m : ℝ) • localShiftPoint l) F = F) (ha : HasAlgebraicRatValues F) : HasAlgebraicRatValues (thetaChar Ω) := by
  have := NeZero.mk (mul_ne_zero two_ne_zero h0)
  have k : (Fintype.card (LayeredIndex n (2 * m)) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_projections_eq_card_smul (m := 2 * m) (F := F)).trans_ne (smul_ne_zero k hn))
  obtain ⟨c, hc⟩ := projection_eq_smul_translate_theta h (even_two_mul m) hF (fun l => by
    convert hl ((2 : ℤ) • l) using 2
    rw [latticePoint_zsmul, smul_smul, mul_comm]
    simp) b
  have c0 : c ≠ 0 := by
    rintro rfl
    exact hb (by rw [hc, zero_smul])
  obtain ⟨d, hd⟩ := ha
  refine ⟨d / c, fun a r => ?_⟩
  have r₁ : IsRat (a - point2 b) := by
    simpa [sub_eq_add_neg] using isRat_add r (isRat_zsmul (isRat_torsionPoint b) (-1))
  choose x x₁ x₂ using fun l : LayeredIndex n (2 * m) => hd _ (isRat_add r₁ (isRat_latticePoint (up l)))
  have e := congrFun hc (a - point2 b)
  simp only [P, S, translateWitt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, x₂, sub_add_cancel] at e
  refine ⟨(∑ l : LayeredIndex n (2 * m), ex (-2 * sym (point2 b) (localShiftPoint (up l))) * (ex ((up l).1 ⬝ᵥ (up l).2 : ℤ) *
    (ex ((1 : ℝ) * sym (localShiftPoint (up l)) (a - point2 b)) * x l))) / ex ((1 : ℝ) * sym (point2 b) (a - point2 b)), ?_, ?_⟩
  · rw [div_eq_mul_inv]
    refine IsAlgebraic.mul (Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero
      fun l _ => IsAlgebraic.mul ?_ (IsAlgebraic.mul ?_ (IsAlgebraic.mul ?_ (x₁ l)))) (IsAlgebraic.inv ?_)
    · simpa using isAlgebraic_ex_sym_of_isRat (isRat_torsionPoint b) (isRat_latticePoint _) (-2)
    · simpa only [Rat.cast_intCast] using isAlgebraic_ex_rat ((up l).1 ⬝ᵥ (up l).2 : ℤ)
    · simpa using isAlgebraic_ex_sym_of_isRat (isRat_latticePoint _) r₁ 1
    · simpa using isAlgebraic_ex_sym_of_isRat (isRat_torsionPoint b) r₁ 1
  · rw [div_mul_div_comm, eq_div_iff (mul_ne_zero c0 (ex_ne_zero _)), mul_comm, mul_assoc, ← e,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring

theorem CellAssignment.hasAlgebraicValues_of_transform (h : CellAssignment Ω) (h' : CellAssignment Ω') (T : V n →ₗ[ℝ] V n) (M : Matrix n n ℂ)
    (hM : ∀ a, remaining_condition Ω' (T a) = M *ᵥ remaining_condition Ω a) (hs : ∀ a b, sym (T a) (T b) = sym a b)
    (hT : ∀ a, IsRat a → IsRat (T a)) (ha : HasAlgebraicRatValues (thetaChar Ω')) : HasAlgebraicRatValues (thetaChar Ω) := by
  obtain ⟨s, hs'⟩ := Module.Finite.fg_top (R := ℤ) (M := (n → ℤ) × (n → ℤ))
  choose D u D₀ hD using fun l => hT _ (isRat_latticePoint l)
  have key : ∀ l, ∃ l', ((∏ i ∈ s, D i : ℕ) : ℝ) • T (localShiftPoint l) = localShiftPoint l' := fun l => by
    have : l ∈ Submodule.span ℤ (s : Set _) := hs' ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem D hx
      exact ⟨(k : ℤ) • u x, by rw [hk, latticePoint_zsmul, ← hD, smul_smul, mul_comm]; simp⟩
    | zero => exact ⟨0, by simp [latticePoint_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', hx⟩ := hx
      obtain ⟨y', hy⟩ := hy
      exact ⟨x' + y', by rw [latticePoint_add, latticePoint_add, map_add, smul_add, hx, hy]⟩
    | smul k x _ hx =>
      obtain ⟨x', hx⟩ := hx
      exact ⟨k • x', by rw [latticePoint_zsmul, latticePoint_zsmul, map_smul, smul_comm, hx]⟩
  refine h.hasAlgebraicValues_of_level (m := 2 * ∏ i ∈ s, D i)
    (mul_ne_zero two_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => D₀ i)) (isThetaType_theta_comp h h' T M hM hs)
    (theta_comp_ne_zero h' T hs) (fun l => ?_) (ha.imp fun c hc a r => hc _ (hT a r))
  obtain ⟨l', e⟩ := key l
  rw [translate_theta_comp h' T hs (l := 0) (l' := l') (by
    rw [latticePoint_zero, zero_add, ← e, map_smul, smul_smul, Nat.cast_mul, Nat.cast_ofNat])]
  simp

theorem CellAssignment.exists_scalar_transform (h : CellAssignment Ω) (h' : CellAssignment Ω') (T : V n →ₗ[ℝ] V n) (M : Matrix n n ℂ)
    (hM : ∀ a, remaining_condition Ω' (T a) = M *ᵥ remaining_condition Ω a) (hs : ∀ a b, sym (T a) (T b) = sym a b)
    (hT : ∀ l, ∃ l', T (localShiftPoint l) = localShiftPoint l + (2 : ℝ) • localShiftPoint l') :
    ∃ c : ℂ, c ≠ 0 ∧ (∀ a, thetaChar Ω' (T a) = c * thetaChar Ω a) ∧ ∀ m : ℕ,
      (∀ l, ∃ l', T (localShiftPoint l) = localShiftPoint l + (2 * m ^ 2 : ℝ) • localShiftPoint l') →
        ∀ a, scaledTranslatedThetaChar m Ω' (T a) = c • scaledTranslatedThetaChar m Ω a := by
  obtain ⟨c, hc⟩ := h.uniqueness2 (isThetaType_theta_comp h h' T M hM hs) fun l => (hT l).elim fun _ => translate_theta_comp h' T hs
  have k : ∀ a, thetaChar Ω' (T a) = c * thetaChar Ω a := congrFun hc
  refine ⟨c, fun e => theta_comp_ne_zero h' T hs (by rw [hc, e, zero_smul]), k, fun m hm a => funext fun b => ?_⟩
  obtain ⟨l, hl⟩ := hm (up b)
  obtain ⟨u, hu⟩ := equivariant b
  have e₁ : T (point2 b) = point2 b + (2 * m : ℝ) • localShiftPoint l := by
    rw [torsionPoint_eq_inv_smul, map_smul, hl, smul_add, smul_smul]
    congr 2
    by_cases h : (m : ℝ) = 0
    · simp [h]
    · field_simp
  have e₂ := congrFun (h'.translate_lattice_thetaChar ((2 * m : ℤ) • l)) (T ((m : ℝ) • a) + point2 b)
  rw [← ex_intCast, ex_eq_of_sub_even (t := 0) (2 * m ^ 2 * (l.1 ⬝ᵥ l.2)) (by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    ring), ex_zero, one_smul, latticePoint_zsmul, translateWitt] at e₂
  push_cast at e₂
  have e₃ := k ((m : ℝ) • a + point2 b)
  have e₄ := hs (point2 b) ((m : ℝ) • a)
  rw [map_add, e₁, ← add_assoc] at e₃
  rw [e₁, sym_add_left] at e₄
  rw [Pi.smul_apply, scaledTranslatedThetaChar, scaledTranslatedThetaChar, translateWitt, translateWitt, smul_eq_mul, ← map_smul, ← e₂, e₃, ← mul_assoc, ← ex_add,
    mul_left_comm]
  congr 2
  refine ex_eq_of_sub_even (l.1 ⬝ᵥ u.2 - l.2 ⬝ᵥ u.1) ?_
  rw [← e₄, sym_add_right, sym_smul_left _ (point2 b), mul_assoc 2, ← sym_smul_right, hu, sym_latticePoint]
  push_cast
  ring

omit [DecidableEq n] in
theorem HasAlgebraicRatValues.mul_vec_eq_of_cm_fixed_torsion (ha : HasAlgebraicRatValues (thetaChar Ω)) : ∃ c : ℂ, ∀ (m : ℕ) a, IsRat a → ∀ b,
    ∃ x : ℂ, IsAlgebraic ℚ x ∧ scaledTranslatedThetaChar m Ω a b = c * x := by
  obtain ⟨c, hc⟩ := ha
  refine ⟨c, fun m a r b => ?_⟩
  have r₁ : IsRat ((m : ℝ) • a) := by simpa using isRat_zsmul r m
  obtain ⟨x, x₁, x₂⟩ := hc _ (isRat_add r₁ (isRat_torsionPoint b))
  refine ⟨_, (isAlgebraic_ex_sym_of_isRat (isRat_torsionPoint b) r₁ 1).mul x₁, ?_⟩
  rw [K.scaledTranslatedThetaChar, translateWitt, x₂, mul_left_comm]
  simp

theorem CellAssignment.thetaTorsion_zero_eq_smul_iff (h : CellAssignment Ω) (h' : CellAssignment Ω') (h0 : m ≠ 0) (c : ℂ) : scaledTranslatedThetaChar m Ω 0 = c • scaledTranslatedThetaChar m Ω' 0 ↔
    ∀ l, thetaChar Ω ((m : ℝ)⁻¹ • localShiftPoint l) = c * thetaChar Ω' ((m : ℝ)⁻¹ • localShiftPoint l) := by
  have := NeZero.mk h0
  have e : ∀ W b, scaledTranslatedThetaChar m W 0 b = thetaChar W (point2 (n := n) b) := fun W b => by simp [scaledTranslatedThetaChar, translateWitt, sym, ex_zero]
  refine ⟨fun k l => ?_, fun k => funext fun b => by rw [Pi.smul_apply, e, e, torsionPoint_eq_inv_smul, k, smul_eq_mul]⟩
  obtain ⟨r, hr⟩ := reduce2 (m := m) l
  obtain ⟨l', hl⟩ := hr 0
  rw [show up (0 : LayeredIndex n m) = 0 from rfl, zero_add, zero_add] at hl
  have k₁ := congrFun k r
  have k₂ := congrFun (h.translate_lattice_thetaChar l') (point2 r)
  have k₃ := congrFun (h'.translate_lattice_thetaChar l') (point2 r)
  rw [Pi.smul_apply, e, e] at k₁
  rw [hl, latticePoint_add, latticePoint_zsmul, smul_add, Int.cast_natCast, inv_smul_smul₀ (NeZero.ne _), ← torsionPoint_eq_inv_smul]
  simp only [translateWitt, Pi.smul_apply, smul_eq_mul] at k₁ k₂ k₃
  refine mul_left_cancel₀ (ex_ne_zero _) (k₂.trans ?_)
  rw [mul_left_comm, k₃, k₁, mul_left_comm]

end Transcendence.K
