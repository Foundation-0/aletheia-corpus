import ZilberPink.Siegel.HeightBound.ThetaConstantSystems

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.ThetaNullArithmetic
open Matrix SiegelZilberPink.SiegelHeightBound
variable {g : ℕ}

lemma sp_eq (a b : SymplecticIntVec g) : sp a b = ∑ j, (a (.inr j) * b (.inl j) - a (.inl j) * b (.inr j)) := by
  have : J (Fin g) ℤ *ᵥ b = Sum.elim (fun j => - b (.inr j)) (fun j => b (.inl j)) := by
    rw [J, fromBlocks_mulVec]; ext (j | j) <;> simp [neg_mulVec]
  rw [sp, this, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]; ring
lemma symplecticForm_swap₃ (a b : SymplecticIntVec g) : sp b a = -sp a b := by
  rw [sp_eq, sp_eq, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring
@[simp] lemma symplecticForm_self₆ (a : SymplecticIntVec g) : sp a a = 0 := by have := symplecticForm_swap₃ a a; omega
@[simp] lemma sp_add_left (a b c : SymplecticIntVec g) : sp (a + b) c = sp a c + sp b c := by simp [sp, add_dotProduct]
@[simp] lemma sp_add_right (a b c : SymplecticIntVec g) : sp a (b + c) = sp a b + sp a c := by
  simp [sp, mulVec_add, dotProduct_add]
@[simp] lemma sp_smul_left (k : ℤ) (a b : SymplecticIntVec g) : sp (k • a) b = k * sp a b := by
  rw [sp, sp, smul_dotProduct, smul_eq_mul]
@[simp] lemma sp_smul_right (k : ℤ) (a b : SymplecticIntVec g) : sp a (k • b) = k * sp a b := by
  rw [sp, sp, mulVec_smul, dotProduct_smul, smul_eq_mul]
@[simp] lemma sp_neg_left (a b : SymplecticIntVec g) : sp (-a) b = -sp a b := by simp [sp]
@[simp] lemma sp_neg_right (a b : SymplecticIntVec g) : sp a (-b) = -sp a b := by simp [sp, mulVec_neg]
@[simp] lemma sp_sub_left (a b c : SymplecticIntVec g) : sp (a - b) c = sp a c - sp b c := by
  rw [sub_eq_add_neg, sp_add_left, sp_neg_left]; ring
@[simp] lemma sp_sub_right (a b c : SymplecticIntVec g) : sp a (b - c) = sp a b - sp a c := by
  rw [sub_eq_add_neg, sp_add_right, sp_neg_right]; ring
@[simp] lemma sp_zero_left (a : SymplecticIntVec g) : sp 0 a = 0 := by simp [sp]
@[simp] lemma sp_zero_right (a : SymplecticIntVec g) : sp a 0 = 0 := by simp [sp]
lemma latticeQuadraticForm_smul (k : ℤ) (n : SymplecticIntVec g) : sg (k • n) = k ^ 2 * sg n := by
  rw [sg, sg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

section ring
variable {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : SymplecticIntVec g → F}

lemma zneg (S : Sys h ζ u) (a : ℤ) : ζ a * ζ (-a) = 1 := by rw [← S.zetaAdd, add_neg_cancel, S.z0]
lemma isUnit_zeta (S : Sys h ζ u) (a : ℤ) : IsUnit (ζ a) := IsUnit.of_mul_eq_one _ (zneg S a)
lemma zeta_nat_mul (S : Sys h ζ u) (a : ℤ) (n : ℕ) : ζ (n * a) = ζ a ^ n := by
  induction n with
  | zero => simp [S.z0]
  | succ n ih => rw [pow_succ, ← ih, ← S.zetaAdd]; congr 1; push_cast; ring
lemma zeta_mul_eq_one_of_eq_one (S : Sys h ζ u) {t : ℤ} (ht : ζ t = 1) (n : ℤ) : ζ (t * n) = 1 := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [mul_comm, zeta_nat_mul S, ht, one_pow]
  · have := zneg S (k * t)
    rw [zeta_nat_mul S, ht, one_pow, one_mul] at this
    rw [← this]; congr 1; ring
lemma zper (S : Sys h ζ u) (n : ℤ) : ζ (8 * h ^ 2 * n) = 1 := by
  refine zeta_mul_eq_one_of_eq_one S ?_ n
  have : 8 * h ^ 2 = 4 * h ^ 2 + 4 * h ^ 2 := by ring
  rw [this, S.zetaAdd, S.zeta_half]; ring
lemma zeta_congr_of_period (S : Sys h ζ u) {a b : ℤ} (n : ℤ) (e : a = b + 8 * h ^ 2 * n) : ζ a = ζ b := by
  rw [e, S.zetaAdd, zper S, mul_one]
lemma sys_add_even_period (S : Sys h ζ u) (a n : SymplecticIntVec g) : u (a + (4 * h) • n) = ζ (4 * h * sp n a) * u a := by
  have : (4 * h) • n = (2 * h) • ((2 : ℤ) • n) := by module
  rw [this, S.per, latticeQuadraticForm_smul, sp_smul_left]
  congr 1
  exact zeta_congr_of_period S (2 * sg n) (by ring)

lemma sys_map {F' : Type} [CommRing F'] (S : Sys h ζ u) (f : F →+* F') :
    Sys h (fun n => f (ζ n)) (fun a => f (u a)) where
  z0 := by simp [S.z0]
  zetaAdd a b := by simp [S.zetaAdd]
  zeta_half := by simp [S.zeta_half]
  even a := by simp [S.even]
  per a n := by simp only [S.per, map_mul]
  riemannRelation₂ := S.riemannRelation₂.imp fun s R a b c d y e => by
    have := congrArg f (R a b c d y e)
    simpa only [map_mul, map_pow, map_sum, map_ofNat] using this
lemma sys_comap {F' : Type} [CommRing F'] (f : F →+* F') (hf : Function.Injective f)
    (S : Sys h (fun n => f (ζ n)) (fun a => f (u a))) : Sys h ζ u where
  z0 := hf (by simpa using S.z0)
  zetaAdd a b := hf (by simpa using S.zetaAdd a b)
  zeta_half := hf (by simpa using S.zeta_half)
  even a := hf (S.even a)
  per a n := hf (by simpa only [map_mul] using S.per a n)
  riemannRelation₂ := S.riemannRelation₂.imp fun s R a b c d y e => hf (by
    simpa only [map_mul, map_pow, map_sum, map_ofNat] using R a b c d y e)
lemma sys_smul (S : Sys h ζ u) (κ : F) : Sys h ζ (fun a => κ * u a) where
  z0 := S.z0
  zetaAdd := S.zetaAdd
  zeta_half := S.zeta_half
  even a := by simp [S.even]
  per a n := by simp only [S.per]; ring
  riemannRelation₂ := S.riemannRelation₂.imp fun s R a b c d y e => by
    have := congrArg (fun t => κ ^ 4 * t) (R a b c d y e)
    simp only [Finset.mul_sum] at this
    refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun m _ => by ring))
lemma sys_restrict (k : ℤ) (S : Sys (k * h) ζ u) :
    Sys h (fun n => ζ (k ^ 2 * n)) (fun a => u (k • a)) where
  z0 := by simp [S.z0]
  zetaAdd a b := by rw [mul_add, S.zetaAdd]
  zeta_half := by rw [← S.zeta_half]; congr 1; ring
  even a := by rw [smul_neg, S.even]
  per a n := by
    have : k • (a + (2 * h) • n) = k • a + (2 * (k * h)) • n := by module
    rw [this, S.per, sp_smul_right]; congr 2; ring
  riemannRelation₂ := S.riemannRelation₂.imp fun s R a b c d y e => by
    have e' : k • a + k • b + k • c + k • d + (2 : ℤ) • (k • y) = 0 := by
      have := congrArg (fun t => k • t) e
      simp only [smul_zero] at this
      rw [← this]; module
    rw [R _ _ _ _ _ e']
    refine Finset.sum_congr rfl fun m _ => ?_
    have q : ∀ x : SymplecticIntVec g, k • x + k • y + (k * h) • hf m = k • (x + y + h • hf m) := fun x => by module
    rw [q, q, q, q, sp_smul_left]; congr 2; ring
lemma nz_restrict (k : ℤ) (H : NullNonzeroInEachClass (k * h) u) : NullNonzeroInEachClass h (fun a => u (k • a)) := fun a => by
  obtain ⟨m, hm⟩ := H (k • a)
  refine ⟨m, ?_⟩
  have : k • (a + h • m) = k • a + (k * h) • m := by module
  simpa only [this] using hm
end ring

lemma fin_range {α : Type} (f : SymplecticIntVec g → α) {N : ℤ} (hN : N ≠ 0) (hf : ∀ a n, f (a + N • n) = f a) :
    (Set.range f).Finite := by
  refine ((Set.finite_Icc (0 : SymplecticIntVec g) fun _ => |N|).image f).subset ?_
  rintro _ ⟨a, rfl⟩
  refine ⟨fun i => a i % N, ⟨fun i => Int.emod_nonneg _ hN, fun i => (Int.emod_lt_abs _ hN).le⟩, ?_⟩
  rw [← hf _ fun i => a i / N]
  congr 1; ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Int.emod_add_mul_ediv _ _
lemma ex_max {α : Type} [LinearOrder α] (f : SymplecticIntVec g → α) {N : ℤ} (hN : N ≠ 0)
    (hf : ∀ a n, f (a + N • n) = f a) : ∃ a, ∀ b, f b ≤ f a := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.exists_max_image _ id (fin_range f hN hf) (Set.range_nonempty f)
  exact ⟨a, fun b => ha _ ⟨b, rfl⟩⟩
lemma ex_min {α : Type} [LinearOrder α] (f : SymplecticIntVec g → α) {N : ℤ} (hN : N ≠ 0)
    (hf : ∀ a n, f (a + N • n) = f a) : ∃ a, ∀ b, f a ≤ f b := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.exists_min_image _ id (fin_range f hN hf) (Set.range_nonempty f)
  exact ⟨a, fun b => ha _ ⟨b, rfl⟩⟩

lemma nakayama_exists_odd_nsmul_eq_zero {Q ι : Type} [AddCommGroup Q] (p : ι → Q) (hf : (Set.range p).Finite)
    (h : ∀ a, ∃ b c, p a = (2 : ℤ) • (p b + p c)) : ∃ D : ℕ, Odd D ∧ ∀ a, D • p a = 0 := by
  obtain ⟨r, hr, h0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {(2 : ℤ)}) (Submodule.span ℤ (Set.range p)) (Submodule.fg_span hf) (by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      obtain ⟨b, c, e⟩ := h a
      rw [e]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _)
        (add_mem (Submodule.subset_span ⟨b, rfl⟩) (Submodule.subset_span ⟨c, rfl⟩)))
  rw [Ideal.mem_span_singleton] at hr
  refine ⟨r.natAbs, ?_, fun a => ?_⟩
  · rw [Int.natAbs_odd]; obtain ⟨k, hk⟩ := hr; exact ⟨k, by omega⟩
  · have := h0 _ (Submodule.subset_span ⟨a, rfl⟩)
    rw [← natCast_zsmul]
    rcases Int.natAbs_eq r with e | e
    · rw [← e]; exact this
    · rw [← neg_eq_zero, ← neg_smul, ← e]; exact this

section trop
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

structure Trop (h : ℤ) (φ ψ : SymplecticIntVec g → Γ) : Prop where
  even : ∀ a, φ (-a) = φ a
  riemannInequality₃ : ∀ a b c d y : SymplecticIntVec g, a + b + c + d + (2 : ℤ) • y = 0 → ∃ m : SymplecticIntVec g, φ a * φ b * φ c * φ d ≤
    φ (a + y + h • m) * φ (b + y + h • m) * φ (c + y + h • m) * φ (d + y + h • m)
  le : ∀ a m, φ (a + h • m) ≤ ψ a
  ex : ∀ a, ∃ m, φ (a + h • m) = ψ a
variable {h l : ℤ} {φ ψ : SymplecticIntVec g → Γ}

lemma Trop.le1 (T : Trop h φ ψ) (a b m : SymplecticIntVec g) (e : b = a + h • m) : φ b ≤ ψ a := e ▸ T.le a m
lemma Trop.le2 (T : Trop h φ ψ) (a b m : SymplecticIntVec g) (e : b = -(a + h • m)) : φ b ≤ ψ a := by
  rw [e, T.even]; exact T.le a m
lemma Trop.per (T : Trop h φ ψ) (a n : SymplecticIntVec g) : ψ (a + h • n) = ψ a := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := T.ex (a + h • n)
    rw [← hm]; exact T.le1 _ _ (n + m) (by module)
  · obtain ⟨m, hm⟩ := T.ex a
    rw [← hm]; exact T.le1 _ _ (m - n) (by module)

lemma Trop.trop_exists_mul_le_sq (T : Trop (2 * l) φ ψ) (X Y : SymplecticIntVec g) :
    ∃ s : SymplecticIntVec g, ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 ≤ (ψ (X + l • s) * ψ (Y + l • s)) ^ 2 := by
  obtain ⟨m1, h1⟩ := T.ex (X + Y)
  obtain ⟨m2, h2⟩ := T.ex (X - Y)
  obtain ⟨m3, h3⟩ := T.ex 0
  obtain ⟨s, hs⟩ : ∃ s, s = m1 + m2 + (2 : ℤ) • m3 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := T.riemannInequality₃ (X + Y + (2 * l) • m1) (X - Y + (2 * l) • m2) (0 + (2 * l) • m3)
    (0 + (2 * l) • m3) (-X - l • s) (by rw [hs]; module)
  rw [h1, h2, h3] at hm
  refine ⟨s, hm.trans ?_⟩
  have e1 := T.le1 (Y + l • s) (X + Y + (2 * l) • m1 + (-X - l • s) + (2 * l) • m) (m1 + m - s) (by module)
  have e2 := T.le2 (Y + l • s) (X - Y + (2 * l) • m2 + (-X - l • s) + (2 * l) • m) (-m2 - m) (by module)
  have e3 := T.le2 (X + l • s) (0 + (2 * l) • m3 + (-X - l • s) + (2 * l) • m) (-m3 - m) (by module)
  calc _ ≤ ψ (Y + l • s) * ψ (Y + l • s) * ψ (X + l • s) * ψ (X + l • s) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e2) e3) e3
    _ = _ := by rw [sq]; ac_rfl
lemma Trop.thetaValuation_ge (T : Trop (2 * l) φ ψ) (X Y s : SymplecticIntVec g) :
    (ψ (X + l • s) * ψ (Y + l • s)) ^ 2 ≤ ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 := by
  obtain ⟨n1, h1⟩ := T.ex (X + l • s)
  obtain ⟨n2, h2⟩ := T.ex (Y + l • s)
  obtain ⟨p, hp⟩ : ∃ p, p = X + l • s + (2 * l) • n1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Y + l • s + (2 * l) • n2 := ⟨_, rfl⟩
  rw [← hp] at h1; rw [← hq] at h2
  obtain ⟨m, hm⟩ := T.riemannInequality₃ p p q (-q) (-p) (by module)
  rw [T.even, h1, h2] at hm
  have e1 := T.le1 0 (p + -p + (2 * l) • m) m (by module)
  have e2 := T.le2 (X - Y) (q + -p + (2 * l) • m) (n1 - n2 - m) (by rw [hp, hq]; module)
  have e3 := T.le2 (X + Y) (-q + -p + (2 * l) • m) (s + n1 + n2 - m) (by rw [hp, hq]; module)
  calc _ = ψ (X + l • s) * ψ (X + l • s) * ψ (Y + l • s) * ψ (Y + l • s) := by rw [sq]; ac_rfl
    _ ≤ _ := hm
    _ ≤ ψ 0 * ψ 0 * ψ (X - Y) * ψ (X + Y) := mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e1) e2) e3
    _ = _ := by ac_rfl
lemma Trop.tq (T : Trop (2 * l) φ ψ) (X Y : SymplecticIntVec g) :
    ∃ s : SymplecticIntVec g, ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 = (ψ (X + l • s) * ψ (Y + l • s)) ^ 2 := by
  obtain ⟨s, hs⟩ := T.trop_exists_mul_le_sq X Y
  exact ⟨s, le_antisymm hs (T.thetaValuation_ge X Y s)⟩

lemma Trop.odd (T : Trop (2 * l) φ ψ) (hl : Odd l) (h0 : ∀ a, ψ a ≠ 0) (H : Subgroup Γˣ)
    (hc : ∀ c, Units.mk0 _ (h0 (l • c)) ∈ H) : ∃ D : ℕ, Odd D ∧ ∀ a, Units.mk0 _ (h0 a) ^ D ∈ H := by
  obtain ⟨k, hk⟩ := hl
  let p : SymplecticIntVec g → Γˣ ⧸ H := fun a => QuotientGroup.mk (Units.mk0 _ (h0 a))
  have p1 : ∀ c, p (l • c) = 1 := fun c => (QuotientGroup.eq_one_iff _).2 (hc c)
  have p0 : p 0 = 1 := by simpa using p1 0
  obtain ⟨D, hD, hp⟩ := nakayama_exists_odd_nsmul_eq_zero (fun a => Additive.ofMul (p a))
    (fin_range _ (N := 2 * l) (by omega) fun a n => by simp only [p, T.per]) fun a => by
      obtain ⟨s, hs⟩ := T.tq ((-k) • a + l • a) ((-k) • a)
      have e1 : (-k) • a + l • a + (-k) • a = a := by rw [hk]; module
      have e2 : (-k) • a + l • a - (-k) • a = l • a := by module
      rw [e1, e2] at hs
      refine ⟨(-k) • a + l • a + l • s, (-k) • a + l • s, ?_⟩
      have : p a * p (l • a) * p 0 * p 0 = (p ((-k) • a + l • a + l • s) * p ((-k) • a + l • s)) ^ 2 := by
        simp only [p, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow]
        congr 1; ext; simpa using hs
      rw [p1, p0, mul_one, mul_one, mul_one] at this
      rw [this, ofMul_pow, ofMul_mul, two_smul, two_smul]
  refine ⟨D, hD, fun a => ?_⟩
  have := hp a
  rw [← ofMul_pow, ofMul_eq_zero] at this
  exact (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_pow]; exact this)

lemma Trop.span (T : Trop (2 * l) φ ψ) (hl : Odd l) (h0 : ∀ a, ψ a ≠ 0) {t : Γ} (ht : t ≠ 0) (e : ℕ)
    (hc : ∀ c, ∃ n : ℤ, ψ (l • c) ^ e = t ^ n) :
    ∃ D : ℕ, Odd D ∧ ∀ a, ∃ k : ℤ, ψ a ^ (D * e) = t ^ k := by
  obtain ⟨D, hD, hp⟩ := T.odd hl h0 ((Subgroup.zpowers (Units.mk0 t ht)).comap (powMonoidHom e)) fun c => by
    obtain ⟨n, hn⟩ := hc c
    exact ⟨n, by ext; simpa using hn.symm⟩
  refine ⟨D, hD, fun a => ?_⟩
  obtain ⟨k, hk⟩ := hp a
  refine ⟨k, ?_⟩
  have := congrArg Units.val hk
  rw [pow_mul]; simpa using this.symm

lemma Trop.good (T : Trop (2 * l) φ ψ) (hl : l ≠ 0) (h0 : ∀ a, ψ a ≠ 0) (hc : ∀ c, ψ (l • c) = 1)
    (a : SymplecticIntVec g) : ψ a = 1 := by
  have z : ψ 0 = 1 := by simpa using hc 0
  have up : ∀ a, ψ a ≤ 1 := by
    obtain ⟨b, hb⟩ := ex_max ψ (N := 2 * l) (by omega) T.per
    have := T.thetaValuation_ge b b 0
    rw [smul_zero, add_zero, sub_self, z, mul_one, mul_one, mul_one] at this
    have h3 : ψ b ^ 3 * ψ b ≤ 1 * ψ b := by
      rw [one_mul]; refine le_trans (le_of_eq ?_) (this.trans (hb _)); rw [← sq, ← pow_mul, ← pow_succ]
    have h4 := le_of_mul_le_mul_right h3 (zero_lt_iff.2 (h0 b))
    exact fun a => (hb a).trans ((pow_le_one_iff_of_nonneg zero_le' (by norm_num)).1 h4)
  have key : ∀ a, ∃ s, ∀ s', ψ (a + l • s') ≤ ψ (a + l • s) := fun a =>
    ex_max (fun s => ψ (a + l • s)) (N := 2) (by norm_num) fun s n => by
      have : a + l • (s + (2 : ℤ) • n) = a + l • s + (2 * l) • n := by module
      rw [this, T.per]
  choose s hs using key
  obtain ⟨b, hb⟩ := ex_min (fun a => ψ (a + l • s a)) hl fun a n => by
    apply le_antisymm
    · refine le_trans (le_of_eq ?_) (hs a (n + s (a + l • n))); congr 1; module
    · refine le_trans (le_of_eq ?_) (hs (a + l • n) (s a - n)); congr 1; module
  have hb1 : 1 ≤ ψ (b + l • s b) := by
    obtain ⟨r, hr⟩ := T.trop_exists_mul_le_sq (b + l • s (b + b)) b
    have e1 : b + l • s (b + b) + b = b + b + l • s (b + b) := by module
    have e2 : b + l • s (b + b) - b = l • s (b + b) := by module
    have e3 : b + l • s (b + b) + l • r = b + l • (s (b + b) + r) := by module
    rw [e1, e2, e3, hc, z, mul_one, mul_one, mul_one] at hr
    have h3 : 1 * ψ (b + l • s b) ≤ ψ (b + l • s b) ^ 3 * ψ (b + l • s b) := by
      rw [one_mul]
      refine ((hb _).trans hr).trans (le_trans (pow_le_pow_left₀ zero_le' (mul_le_mul' (hs _ _) (hs _ _)) 2)
        (le_of_eq ?_))
      rw [← sq, ← pow_mul, ← pow_succ]
    have h4 := le_of_mul_le_mul_right h3 (zero_lt_iff.2 (h0 _))
    exact (one_le_pow_iff_of_nonneg zero_le' (by norm_num)).1 h4
  have h1 : ψ (a + l • s a) = 1 := le_antisymm (up _) (hb1.trans (hb a))
  have := T.thetaValuation_ge (a + l • s a) (l • s a) 0
  rw [smul_zero, add_zero, add_zero, h1, hc, z, add_sub_cancel_right] at this
  refine le_antisymm (up a) ?_
  simp only [mul_one, one_pow] at this
  exact this.trans (mul_le_of_le_one_left' (up _))
end trop

end SiegelZilberPink.ThetaNullArithmetic
