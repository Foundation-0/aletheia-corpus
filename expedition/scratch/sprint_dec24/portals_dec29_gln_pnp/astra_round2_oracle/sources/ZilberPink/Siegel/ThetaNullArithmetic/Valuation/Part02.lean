import ZilberPink.Siegel.ThetaNullArithmetic.Valuation.Part01

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.ThetaNullArithmetic
open Matrix SiegelZilberPink.SiegelHeightBound
variable {g : ℕ}

lemma dvd_of_forall_dvd_sp {l : ℤ} {d : SymplecticIntVec g} (H : ∀ n, l ∣ sp n d) (i : SymplecticIndex g) : l ∣ d i := by
  rcases i with j | j
  · have := H (Pi.single (.inr j) 1)
    simpa [sp, J, fromBlocks_mulVec] using this
  · have := H (Pi.single (.inl j) 1)
    simpa [sp, J, fromBlocks_mulVec, neg_mulVec] using this
lemma cong_iff {N : ℕ} {A B : Mat g ℤ} : Cong N A B ↔ ∃ C : Mat g ℤ, A = B + (N : ℤ) • C := by
  constructor
  · intro H
    choose C hC using H
    refine ⟨Matrix.of C, ?_⟩
    ext i j
    have := hC i j
    simp only [Matrix.sub_apply] at this
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    omega
  · rintro ⟨C, rfl⟩ i j
    exact ⟨C i j, by rw [add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]⟩

section inj
variable {F : Type} [Field F] {l : ℤ} {ζ : ℤ → F} {u : SymplecticIntVec g → F}

def W (ζ : ℤ → F) (u : SymplecticIntVec g → F) (x c : SymplecticIntVec g) : F := ζ (sp x c) * u (c + x)
def ThetaRelationAtPair (l : ℤ) (ζ : ℤ → F) (u : SymplecticIntVec g → F) (x x' : SymplecticIntVec g) (κ : F) : Prop :=
  ∀ c, W ζ u x (l • c) = κ * W ζ u x' (l • c)

lemma nzW (S : Sys (2 * l) ζ u) (H : NullNonzeroInEachClass (2 * l) u) (x : SymplecticIntVec g) : ∃ c, W ζ u x (l • c) ≠ 0 := by
  obtain ⟨m, hm⟩ := H x
  refine ⟨(2 : ℤ) • m, mul_ne_zero (isUnit_zeta S _).ne_zero ?_⟩
  have : l • (2 : ℤ) • m + x = x + (2 * l) • m := by module
  rwa [this]
lemma ThetaRelationAtPair.refl (x : SymplecticIntVec g) : ThetaRelationAtPair l ζ u x x 1 := fun _ => (one_mul _).symm
lemma ThetaRelationAtPair.trans {x y z : SymplecticIntVec g} {α β : F} (h1 : ThetaRelationAtPair l ζ u x y α) (h2 : ThetaRelationAtPair l ζ u y z β) :
    ThetaRelationAtPair l ζ u x z (α * β) := fun c => by rw [h1, h2, mul_assoc]
lemma ThetaRelationAtPair.uniq (S : Sys (2 * l) ζ u) (H : NullNonzeroInEachClass (2 * l) u) {x y : SymplecticIntVec g} {α β : F} (h1 : ThetaRelationAtPair l ζ u x y α)
    (h2 : ThetaRelationAtPair l ζ u x y β) : α = β := by
  obtain ⟨c, hc⟩ := nzW S H y
  exact mul_right_cancel₀ hc ((h1 c).symm.trans (h2 c))
lemma ThetaRelationAtPair.ne (S : Sys (2 * l) ζ u) (H : NullNonzeroInEachClass (2 * l) u) {x y : SymplecticIntVec g} {α : F} (h1 : ThetaRelationAtPair l ζ u x y α) : α ≠ 0 := by
  obtain ⟨c, hc⟩ := nzW S H x
  rintro rfl
  exact hc (by rw [h1, zero_mul])

lemma add_formula (S : Sys (2 * l) ζ u) (x y a b c s : SymplecticIntVec g) :
    2 ^ g * (W ζ u (x + y) (l • a) * W ζ u (x - y) (l • b) * u (l • c) * u (l • ((2 : ℤ) • s - a - b - c))) =
      ∑ m : SymplecticIndex g → Fin 2, ζ (16 * l ^ 2 * S.riemannRelation₂.choose m - 4 * l ^ 2 * sp s (hf m)) *
        (W ζ u y (l • (a - s + (2 : ℤ) • hf m)) * W ζ u y (l • (s - b - (2 : ℤ) • hf m)) *
          W ζ u x (l • (s - c - (2 : ℤ) • hf m)) * W ζ u x (l • (a + b + c - s - (2 : ℤ) • hf m))) := by
  have R := S.riemannRelation₂.choose_spec (l • a + (x + y)) (l • b + (x - y)) (l • c) (l • ((2 : ℤ) • s - a - b - c))
    (-(l • s) - x) (by module)
  have R' := congrArg (fun t => ζ (sp (x + y) (l • a)) * ζ (sp (x - y) (l • b)) * t) R
  simp only [Finset.mul_sum] at R'
  refine Eq.trans (by simp only [W]; ring) (R'.trans (Finset.sum_congr rfl fun m _ => ?_))
  have e1 : l • a + (x + y) + (-(l • s) - x) + (2 * l) • hf m = l • (a - s + (2 : ℤ) • hf m) + y := by module
  have e2 : l • b + (x - y) + (-(l • s) - x) + (2 * l) • hf m = -(l • (s - b - (2 : ℤ) • hf m) + y) := by module
  have e3 : l • c + (-(l • s) - x) + (2 * l) • hf m = -(l • (s - c - (2 : ℤ) • hf m) + x) := by module
  have e4 : l • ((2 : ℤ) • s - a - b - c) + (-(l • s) - x) + (2 * l) • hf m =
    -(l • (a + b + c - s - (2 : ℤ) • hf m) + x) := by module
  rw [e1, e2, e3, e4, S.even, S.even, S.even]
  have z : ζ (sp (x + y) (l • a)) * ζ (sp (x - y) (l • b)) * 
      ζ (4 * (2 * l) ^ 2 * S.riemannRelation₂.choose m + 2 * (2 * l) * sp (-(l • s) - x) (hf m)) =
      ζ (16 * l ^ 2 * S.riemannRelation₂.choose m - 4 * l ^ 2 * sp s (hf m)) * ζ (sp y (l • (a - s + (2 : ℤ) • hf m))) *
        ζ (sp y (l • (s - b - (2 : ℤ) • hf m))) * ζ (sp x (l • (s - c - (2 : ℤ) • hf m))) *
          ζ (sp x (l • (a + b + c - s - (2 : ℤ) • hf m))) := by
    simp only [← S.zetaAdd]; congr 1
    simp only [sp_add_left, sp_add_right, sp_sub_left, sp_sub_right, sp_neg_left, sp_smul_left, sp_smul_right]; ring
  simp only [W]
  linear_combination (u (l • (a - s + (2 : ℤ) • hf m) + y) * u (l • (s - b - (2 : ℤ) • hf m) + y) *
    u (l • (s - c - (2 : ℤ) • hf m) + x) * u (l • (a + b + c - s - (2 : ℤ) • hf m) + x)) * z

lemma ThetaRelationAtPair.add (S : Sys (2 * l) ζ u) (H : NullNonzeroInEachClass (2 * l) u) (h2 : (2 : F) ≠ 0) {x x' y y' : SymplecticIntVec g} {α β : F}
    (hx : ThetaRelationAtPair l ζ u x x' α) (hy : ThetaRelationAtPair l ζ u y y' β) (a b : SymplecticIntVec g) :
    W ζ u (x + y) (l • a) * W ζ u (x - y) (l • b) =
      α ^ 2 * β ^ 2 * (W ζ u (x' + y') (l • a) * W ζ u (x' - y') (l • b)) := by
  obtain ⟨m, hm⟩ := H (l • (a + b))
  obtain ⟨m', hm'⟩ := H 0
  have e1 : l • (a + b) + (2 * l) • m = l • (a + b + (2 : ℤ) • m) := by module
  have e2 : (0 : SymplecticIntVec g) + (2 * l) • m' = l • ((2 : ℤ) • (a + b + m + m') - a - b - (a + b + (2 : ℤ) • m)) := by
    module
  rw [e1] at hm; rw [e2] at hm'
  have R := add_formula S x y a b (a + b + (2 : ℤ) • m) (a + b + m + m')
  have R' := congrArg (fun t => α ^ 2 * β ^ 2 * t)
    (add_formula S x' y' a b (a + b + (2 : ℤ) • m) (a + b + m + m'))
  simp only [Finset.mul_sum] at R'
  have E := R.trans ((Finset.sum_congr rfl fun m _ => by rw [hx, hx, hy, hy]; ring).trans R'.symm)
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero g h2) (mul_ne_zero hm hm')) ?_
  linear_combination E

lemma thetaRelationAtPair_add_period (S : Sys (2 * l) ζ u) (x n : SymplecticIntVec g) : ThetaRelationAtPair l ζ u (x + (16 * l) • n) x (ζ (16 * l * sp n x)) := fun c => by
  have : l • c + (x + (16 * l) • n) = l • c + x + (4 * (2 * l)) • ((2 : ℤ) • n) := by module
  rw [W, W, this, sys_add_even_period S, ← mul_assoc (ζ _) (ζ _) (u _), ← mul_assoc (ζ _) (ζ _) (u _), ← S.zetaAdd, ← S.zetaAdd]
  congr 1
  refine zeta_congr_of_period S (sp n c) ?_
  simp only [sp_add_left, sp_add_right, sp_smul_left, sp_smul_right]; ring

lemma inj (L : ℕ) (hL : Odd L) (S : Sys (2 * L) ζ u) (H : NullNonzeroInEachClass (2 * L) u) (h2 : (2 : F) ≠ 0) (hP : Prim L ζ)
    {x x' : SymplecticIntVec g} {κ : F} (hx : ThetaRelationAtPair L ζ u x x' κ) (i : SymplecticIndex g) : (L : ℤ) ∣ (x - x') i := by
  obtain ⟨d, hd⟩ : ∃ d, d = x - x' := ⟨_, rfl⟩
  rw [← hd]
  obtain ⟨κ1, h1⟩ : ∃ κ1, ThetaRelationAtPair L ζ u d 0 κ1 := by
    obtain ⟨a, ha⟩ := nzW S H (x + x')
    refine ⟨κ ^ 2 * W ζ u (x' + x') ((L : ℤ) • a) / W ζ u (x + x') ((L : ℤ) • a), fun b => ?_⟩
    have := hx.add S H h2 (ThetaRelationAtPair.refl x') a b
    rw [← hd, sub_self] at this
    field_simp
    linear_combination this
  have : ∀ y, ∃ μ, ThetaRelationAtPair L ζ u (y + d) y μ := fun y => by
    obtain ⟨b, hb⟩ := nzW S H (y - d)
    refine ⟨κ1 ^ 2 * W ζ u y ((L : ℤ) • b) / W ζ u (y - d) ((L : ℤ) • b), fun a => ?_⟩
    have := (ThetaRelationAtPair.refl y).add S H h2 h1 a b
    rw [add_zero, sub_zero] at this
    field_simp
    linear_combination this
  choose μ hμ using this
  have μ0 : μ 0 ≠ 0 := (hμ 0).ne S H
  have q : ∀ y z, μ (y + z) * μ (y - z) = μ y ^ 2 := fun y z => by
    obtain ⟨a, ha⟩ := nzW S H (y + z)
    obtain ⟨b, hb⟩ := nzW S H (y - z)
    have := (hμ y).add S H h2 (ThetaRelationAtPair.refl z) a b
    have e1 : y + d + z = y + z + d := by module
    have e2 : y + d - z = y - z + d := by module
    rw [e1, e2, hμ, hμ] at this
    refine mul_right_cancel₀ (mul_ne_zero ha hb) ?_
    linear_combination this
  obtain ⟨χ, hχ⟩ : ∃ χ : SymplecticIntVec g → F, ∀ a, μ a ^ 2 = μ 0 ^ 2 * χ a :=
    ⟨fun a => μ a ^ 2 / μ 0 ^ 2, fun a => by field_simp⟩
  have m2 := pow_ne_zero 2 μ0
  have χadd : ∀ a b, χ (a + b) = χ a * χ b := fun a b => by
    have q1 := q a a
    have q2 := q b b
    have q3 := q (a + b) (a - b)
    have e1 : a + b + (a - b) = a + a := by module
    have e2 : a + b - (a - b) = b + b := by module
    rw [sub_self, hχ] at q1 q2
    rw [e1, e2, hχ] at q3
    refine mul_left_cancel₀ (mul_ne_zero m2 m2) ?_
    linear_combination (-(μ 0 ^ 2)) * q3 + (μ (b + b) * μ 0) * q1 + (μ 0 ^ 2 * χ a) * q2
  have χ0 : χ 0 = 1 := mul_left_cancel₀ m2 (by rw [mul_one]; exact (hχ 0).symm)
  have χpow : ∀ (j : ℕ) a, χ ((j : ℤ) • a) = χ a ^ j := fun j a => by
    induction j with
    | zero => simp [χ0]
    | succ j ih => rw [pow_succ, ← ih, ← χadd]; congr 1; push_cast; module
  have st : ∀ j : ℕ, ∃ ν : SymplecticIntVec g → F, ∀ y, ThetaRelationAtPair L ζ u (y + (j : ℤ) • d) y (ν y) ∧ ν y ^ 2 = ν 0 ^ 2 * χ y ^ j := by
    intro j
    induction j with
    | zero => exact ⟨fun _ => 1, fun y => ⟨by simpa using ThetaRelationAtPair.refl y, by simp⟩⟩
    | succ j ih =>
      obtain ⟨ν, hν⟩ := ih
      refine ⟨fun y => μ (y + (j : ℤ) • d) * ν y, fun y => ⟨?_, ?_⟩⟩
      · have e : y + ((j + 1 : ℕ) : ℤ) • d = y + (j : ℤ) • d + d := by push_cast; module
        rw [e]; exact (hμ _).trans (hν y).1
      · rw [mul_pow, mul_pow, hχ, hχ (0 + _), (hν y).2, χadd, χadd, χ0]; ring
  obtain ⟨ν, hν⟩ := st (16 * L)
  have cast : ((16 * L : ℕ) : ℤ) = 16 * L := by push_cast; rfl
  have νe : ∀ y, ν y = ζ (16 * L * sp d y) := fun y => by
    have := (hν y).1
    rw [cast] at this
    exact this.uniq S H (thetaRelationAtPair_add_period S y d)
  refine dvd_of_forall_dvd_sp (fun n => ?_) i
  have a1 := (hν n).2
  rw [νe, νe, ← χpow, cast, sp_zero_right, mul_zero, S.z0, one_pow, one_mul] at a1
  have a2 : μ ((16 * L : ℤ) • n) * 1 = ζ (16 * L * sp n d) * μ 0 := by
    have p1 := thetaRelationAtPair_add_period S 0 n
    rw [zero_add, sp_zero_right, mul_zero, S.z0] at p1
    have p2 := thetaRelationAtPair_add_period S d n
    have p3 := hμ 0
    rw [zero_add] at p3
    rw [add_comm] at p2
    exact ((hμ _).trans p1).uniq S H (p2.trans p3)
  have a3 : ζ (16 * L * sp n d) ^ 2 = ζ (16 * L * sp d n) ^ 2 := by
    refine mul_left_cancel₀ m2 ?_
    rw [a1, ← hχ, ← mul_one (μ (_ • n)), a2]; ring
  have a4 : ζ (32 * L * (2 * sp n d)) = 1 := by
    have e : (32 * L * (2 * sp n d) : ℤ) = (4 : ℕ) * (16 * L * sp n d) := by push_cast; ring
    have z := zneg S (16 * L * sp n d)
    rw [← mul_neg, ← symplecticForm_swap₃] at z
    rw [e, zeta_nat_mul S]
    calc _ = ζ (16 * L * sp n d) ^ 2 * ζ (16 * L * sp n d) ^ 2 := by ring
      _ = (ζ (16 * L * sp n d) * ζ (16 * L * sp d n)) ^ 2 := by rw [mul_pow, ← a3]
      _ = 1 := by rw [z, one_pow]
  obtain ⟨k, hk⟩ := hL
  exact IsCoprime.dvd_of_dvd_mul_left (x := (L : ℤ)) (y := 2) ⟨1, -k, by rw [hk]; push_cast; ring⟩ (hP _ a4)

lemma free0 (L : ℕ) (hL : Odd L) (S : Sys (2 * L) ζ u) (H : NullNonzeroInEachClass (2 * L) u) (h2 : (2 : F) ≠ 0) (hP : Prim L ζ)
    {A B : Mat g ℤ} (hA : Cong 32 A 1) (hB : Cong 32 B 1) {κ : F} (e : ∀ a, u (A *ᵥ a) = κ * u (B *ᵥ a)) :
    Cong L A B := by
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (L : ℤ) ^ 2 = 1 + 8 * t := by
    obtain ⟨k, hk⟩ := hL
    obtain ⟨r, hr⟩ := Int.even_mul_succ_self k
    exact ⟨r, by rw [hk]; push_cast; linear_combination 4 * hr⟩
  have key : ∀ {A : Mat g ℤ}, Cong 32 A 1 → ∀ b c, W ζ u ((32 : ℤ) • A *ᵥ b) ((L : ℤ) • c) =
      u (A *ᵥ (((L : ℤ) ^ 3) • c + (32 : ℤ) • b)) := by
    intro A hA b c
    obtain ⟨C, hC⟩ := cong_iff.1 hA
    obtain ⟨x, hx⟩ : ∃ x, x = A *ᵥ b := ⟨_, rfl⟩
    have e1 : A *ᵥ (((L : ℤ) ^ 3) • c + (32 : ℤ) • b) =
        (L : ℤ) • c + (32 : ℤ) • x + (4 * (2 * L) : ℤ) • (t • c + (4 * L ^ 2 : ℤ) • C *ᵥ c) := by
      have : (L : ℤ) ^ 3 = L + 8 * L * t := by linear_combination L * ht
      rw [mulVec_add, mulVec_smul, mulVec_smul, ← hx, hC, add_mulVec, one_mulVec, smul_mulVec]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      linear_combination (c i) * this
    rw [e1, ← hx, sys_add_even_period S, W]
    congr 1
    refine zeta_congr_of_period S (L * sp x c - L * sp (C *ᵥ c) ((L : ℤ) • c + (32 : ℤ) • x)) ?_
    simp only [sp_add_left, sp_add_right, sp_smul_left, sp_smul_right, symplecticForm_self₆, symplecticForm_swap₃ x c]
    linear_combination (-(32 * L * sp x c)) * ht
  intro i j
  have := inj L hL S H h2 hP (x := (32 : ℤ) • A *ᵥ Pi.single j 1) (x' := (32 : ℤ) • B *ᵥ Pi.single j 1) (κ := κ)
    (fun c => by rw [key hA, key hB, e]) i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_single_one, col_apply, ← mul_sub] at this
  obtain ⟨k, hk⟩ := hL
  have c2 : IsCoprime (L : ℤ) 2 := ⟨1, -k, by rw [hk]; push_cast; ring⟩
  have c32 : IsCoprime (L : ℤ) 32 := by simpa using c2.pow_right (n := 5)
  exact c32.dvd_of_dvd_mul_left this
end inj

end SiegelZilberPink.ThetaNullArithmetic
