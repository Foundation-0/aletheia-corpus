module

public import AbcConjecture.Foundations.Heights.FinitePlaces.Ultralimit
import AbcConjecture.Foundations.Preliminaries.Filtrations.AntitoneFamilies

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.FinitePlaces
open Setup (supp)

def logWeight₂ (m : ℕ) (ℓ : Nat.Primes) : ℝ := Real.log ℓ / Real.log m

theorem primeWeight_nonneg₂ (m : ℕ) (ℓ : Nat.Primes) : 0 ≤ logWeight₂ m ℓ :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

theorem val_pos {m : ℕ} (ℓ : supp m) : (0 : ℝ) < m.factorization ℓ.1 := by
  have mem : (ℓ.1 : ℕ) ∈ m.factorization.support := Finset.mem_subtype.1 ℓ.2
  exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 mem)

theorem primeWeight_pos {m : ℕ} (ℓ : supp m) : 0 < logWeight₂ m ℓ.1 := by
  have le : (ℓ.1 : ℕ) ≤ m := Nat.le_of_mem_primeFactors (Finset.mem_subtype.1 ℓ.2)
  have one : 1 < (ℓ.1 : ℕ) := ℓ.1.2.one_lt
  exact div_pos (Real.log_pos (by exact_mod_cast one)) (Real.log_pos (by exact_mod_cast one.trans_le le))

theorem sum_weight_mul_factorization_eq_one {m : ℕ} (hm : 2 ≤ m) : ∑ ℓ : supp m, logWeight₂ m ℓ.1 * m.factorization ℓ.1 = 1 := by
  have pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p / Real.log m * m.factorization p)
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine (Finset.sum_coe_sort (supp m) fun ℓ => logWeight₂ m ℓ * m.factorization ℓ).trans (e.trans ?_)
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_eq_one_iff_eq pos.ne', Real.log_nat_eq_sum_factorization]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

def scale {m : ℕ} (ℓ : supp m) : {c : ℝ // 0 < c} :=
  ⟨√(logWeight₂ m ℓ.1 / m.factorization ℓ.1), Real.sqrt_pos.2 (div_pos (primeWeight_pos ℓ) (val_pos ℓ))⟩

variable (A : Arith)
abbrev VolZero (ℓ : Nat.Primes) : Type := {n ∈ (A.pl ℓ).B | (A.pl ℓ).vol n = 0}
instance (ℓ : Nat.Primes) : Hadamard (VolZero A ℓ) := (A.pl ℓ).cconv_vol.hadamard
def PrimeProd (m : ℕ) : Type := PiLp 2 fun ℓ : supp m => Scaled (scale ℓ) (VolZero A ℓ.1)
instance (m : ℕ) : MetricSpace (PrimeProd A m) :=
  inferInstanceAs (MetricSpace (PiLp 2 fun ℓ : supp m => Scaled (scale ℓ) (VolZero A ℓ.1)))
instance (m : ℕ) : Hadamard (PrimeProd A m) :=
  inferInstanceAs (Hadamard (PiLp 2 fun ℓ : supp m => Scaled (scale ℓ) (VolZero A ℓ.1)))

namespace PrimeProd
variable {A} {m : ℕ}
def coord (p : PrimeProd A m) (ℓ : supp m) : A.X ℓ.1 := (show VolZero A ℓ.1 from WithLp.ofLp p ℓ).1
theorem vol_coord (p : PrimeProd A m) (ℓ : supp m) : (A.pl ℓ.1).vol (p.coord ℓ) = 0 :=
  (show VolZero A ℓ.1 from WithLp.ofLp p ℓ).2.2
theorem mem_volZero {ℓ : Nat.Primes} {n : A.X ℓ} (h : (A.pl ℓ).vol n = 0) :
    n ∈ {n ∈ (A.pl ℓ).B | (A.pl ℓ).vol n = 0} := ⟨A.B_univ ℓ ▸ Set.mem_univ n, h⟩
def mk (n : ∀ ℓ : supp m, A.X ℓ.1) (h : ∀ ℓ, (A.pl ℓ.1).vol (n ℓ) = 0) : PrimeProd A m :=
  WithLp.toLp 2 fun ℓ => (⟨n ℓ, mem_volZero (h ℓ)⟩ : VolZero A ℓ.1)
@[simp] theorem coord_mk (n : ∀ ℓ : supp m, A.X ℓ.1) (h) (ℓ : supp m) : (mk n h).coord ℓ = n ℓ := rfl
theorem ext {p q : PrimeProd A m} (h : ∀ ℓ, p.coord ℓ = q.coord ℓ) : p = q := PiLp.ext fun ℓ => Subtype.ext (h ℓ)

theorem dist_sq (p q : PrimeProd A m) :
    dist p q ^ 2 = ∑ ℓ : supp m, logWeight₂ m ℓ.1 / m.factorization ℓ.1 * dist (p.coord ℓ) (q.coord ℓ) ^ 2 := by
  have e : dist p q = _ := PiLp.dist_eq_sum (p := 2) (by norm_num) p q
  rw [e, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Real.rpow_two, ← Real.sq_sqrt (div_pos (primeWeight_pos ℓ) (val_pos ℓ)).le, ← mul_pow]
  rfl

theorem coord_geo (p q : PrimeProd A m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ℓ : supp m) :
    (Hadamard.geo p q t).coord ℓ = Hadamard.geo (p.coord ℓ) (q.coord ℓ) t :=
  (congrArg Subtype.val ((Hadamard.geo_pi p q ht ℓ).trans 
    (Hadamard.geo_scaled (scale ℓ) (X := VolZero A ℓ.1) _ _ ht))).trans
    ((A.pl ℓ.1).cconv_vol.coe_geo _ _ ht)

theorem sum_dist_le (hm : 2 ≤ m) (p q : PrimeProd A m) :
    ∑ ℓ : supp m, logWeight₂ m ℓ.1 * dist (p.coord ℓ) (q.coord ℓ) ≤ dist p q := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [dist_sq, ← one_mul (∑ ℓ : supp m, logWeight₂ m ℓ.1 / m.factorization ℓ.1 * _), ← sum_weight_mul_factorization_eq_one hm]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ℓ _ => (mul_pos (primeWeight_pos ℓ) (val_pos ℓ)).le)
    (fun ℓ _ => mul_nonneg (div_pos (primeWeight_pos ℓ) (val_pos ℓ)).le (sq_nonneg _)) fun ℓ _ => le_of_eq ?_
  field_simp [(val_pos ℓ).ne']

def mv (g : GG) (p : PrimeProd A m) : PrimeProd A m :=
  mk (fun ℓ => g • p.coord ℓ) fun ℓ => (A.vol_smul ℓ.1 g _).1.trans (p.vol_coord ℓ)
theorem mv_one (p : PrimeProd A m) : mv 1 p = p := ext fun ℓ => one_smul _ (p.coord ℓ)
theorem mv_mul (g h : GG) (p : PrimeProd A m) : mv (g * h) p = mv g (mv h p) := ext fun ℓ => mul_smul g h (p.coord ℓ)
instance : MulAction GG (PrimeProd A m) where
  smul := mv
  one_smul := mv_one
  mul_smul := mv_mul
@[simp] theorem coord_smul (g : GG) (p : PrimeProd A m) (ℓ : supp m) : (g • p).coord ℓ = g • p.coord ℓ := rfl
theorem isometry_smul (g : GG) : Isometry fun p : PrimeProd A m => g • p := Isometry.of_dist_eq fun p q => by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq, dist_sq]
  simp only [coord_smul, dist_smul]
instance : IsIsometricSMul GG (PrimeProd A m) := ⟨isometry_smul⟩
def base : PrimeProd A m := mk (fun _ => Chain.o) fun ℓ => (A.pl ℓ.1).vol_o
theorem smul_base (g : GG) : g • (base : PrimeProd A m) = base := ext fun ℓ => (A.vol_smul ℓ.1 g Chain.o).2
def nu (y : A.M.F) : PrimeProd A m :=
  mk (fun ℓ => (A.pl ℓ.1).nu ((m.factorization ℓ.1 : ℝ≥0) • y)) fun ℓ => ((A.pl ℓ.1).nu_ray_laws _ 0).2.1
def b (y : A.M.F) (p : PrimeProd A m) : ℝ := ∑ ℓ : supp m, logWeight₂ m ℓ.1 * (A.pl ℓ.1).b y (p.coord ℓ)

variable (hm : 2 ≤ m)

private theorem b_smul_at (ℓ : Nat.Primes) (t : ℝ≥0) (y : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).b (t • y) n = t * (A.pl ℓ).b y n := by
  rw [← (A.pl ℓ).b_smul t 0, Fil.addConst_zero]

include hm in
private theorem sum_sq_val (a : ℝ) :
    ∑ ℓ : supp m, logWeight₂ m ℓ.1 / m.factorization ℓ.1 * (m.factorization ℓ.1 * a) ^ 2 = a ^ 2 := by
  rw [← one_mul (a ^ 2), ← sum_weight_mul_factorization_eq_one hm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  field_simp [(val_pos ℓ).ne']

include hm in
private theorem dist_nu_le (y y' : A.M.F) : dist (nu y : PrimeProd A m) (nu y') ≤ dist y y' := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [dist_sq, ← sum_sq_val hm]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ?_ 2)
    (div_pos (primeWeight_pos ℓ) (val_pos ℓ)).le
  exact (((A.pl ℓ.1).nu_ray_laws _ _).1.trans (Fil.dist_centered_le₂ (A.pl ℓ.1).mass_one _ _)).trans_eq (HCone.dist_smul _ y y')

include hm in
private theorem dist_nu_base (y : A.M.F) : dist (nu y : PrimeProd A m) base = HCone.nrm y.ctr := by
  rw [← sq_eq_sq₀ dist_nonneg (HCone.nrm_nonneg _), dist_sq, ← sum_sq_val hm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [nu, base, coord_mk, Place.dist_nu_o, Fil.centering_smul, HCone.nrm_smul, NNReal.coe_natCast]

include hm in
private theorem b_lip (y y' : A.M.F) (p q : PrimeProd A m) :
    (b y p - b y' p) - (b y q - b y' q) ≤ dist y y' * dist p q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_dist_le hm p q) dist_nonneg)
  simp only [b, ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum, mul_left_comm (dist y y')]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (primeWeight_nonneg₂ _ _)
  exact (le_of_abs_le (((A.pl ℓ.1).nu_ray_laws y y').2.2.2.2 _ _ (p.vol_coord ℓ) (q.vol_coord ℓ))).trans
    (mul_le_mul_of_nonneg_right (Fil.dist_centered_le₂ (A.pl ℓ.1).mass_one _ _) dist_nonneg)

include hm in
private theorem inner_le_busemann (y z : A.M.F) : HCone.ip y.ctr z.ctr ≤ b y (nu z : PrimeProd A m) := by
  rw [← one_mul (HCone.ip _ _), ← sum_weight_mul_factorization_eq_one hm, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have at_ℓ := ((A.pl ℓ.1).busemann_nu_bounds y ((m.factorization ℓ.1 : ℝ≥0) • z)).1
  rw [Fil.centering_smul, HCone.coneInner_smul_right, NNReal.coe_natCast] at at_ℓ
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left at_ℓ (primeWeight_nonneg₂ _ _)

include hm in
private theorem dist_nu_sq (y : A.M.F) (p : PrimeProd A m) :
    dist p (nu y) ^ 2 ≤ dist p base ^ 2 + HCone.nrm y ^ 2 - 2 * b y p := by
  rw [dist_sq, dist_sq, ← sum_sq_val hm (HCone.nrm y), b, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have at_ℓ := ((A.pl ℓ.1).busemann_nu_bounds ((m.factorization ℓ.1 : ℝ≥0) • y) 0).2 _ (p.vol_coord ℓ)
  have ctr := pow_le_pow_left₀ (HCone.nrm_nonneg _)
    (Fil.norm_centered_le (A.pl ℓ.1).mass_one ((m.factorization ℓ.1 : ℝ≥0) • y)) 2
  rw [b_smul_at, NNReal.coe_natCast] at at_ℓ
  rw [HCone.nrm_smul, NNReal.coe_natCast] at ctr
  refine (mul_le_mul_of_nonneg_left (at_ℓ.trans (sub_le_sub_right (add_le_add_right ctr _) _))
    (div_pos (primeWeight_pos ℓ) (val_pos ℓ)).le).trans_eq ?_
  simp only [base, coord_mk]
  field_simp [(val_pos ℓ).ne']

private theorem nu_smul (g : GG) (y : A.M.F) : (nu (g • y) : PrimeProd A m) = g • nu y := ext fun ℓ => by
  refine Eq.trans ?_ (A.nu_smul ℓ.1 g ((m.factorization ℓ.1 : ℝ≥0) • y) 0 Chain.o).1
  rw [LeveledPartitionPartyModel.mv_smul]
  rfl

private theorem b_concave (y : A.M.F) : Hadamard.GConcave (b y : PrimeProd A m → ℝ) := fun p q t ht => by
  simp only [b, Finset.mul_sum, ← Finset.sum_add_distrib, coord_geo _ _ ht, mul_left_comm _ (logWeight₂ m _), ← mul_add]
  exact Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ((A.pl ℓ.1).b_concave y _ _ t ht) (primeWeight_nonneg₂ _ _)

private theorem b_base (y : A.M.F) : b y (base : PrimeProd A m) = 0 :=
  Finset.sum_eq_zero fun ℓ _ => mul_eq_zero_of_right _ ((A.pl ℓ.1).b_o y)

private theorem b_smul (t : ℝ≥0) (y : A.M.F) (p : PrimeProd A m) : b (t • y) p = t * b y p := by
  simp only [b, b_smul_at, Finset.mul_sum, mul_left_comm]

private theorem b_mv (g : GG) (y : A.M.F) (p : PrimeProd A m) : b (g • y) (g • p) = b y p :=
  Finset.sum_congr rfl fun ℓ _ => congrArg _ (A.nu_smul ℓ.1 g 0 y _).2
end PrimeProd

def stage (m : ℕ) : Stage A :=
  { P := PrimeProd A m, o := .base, smul_o := PrimeProd.smul_base, ν := PrimeProd.nu, b := PrimeProd.b }

theorem stage_laws {m : ℕ} (hm : 2 ≤ m) : (stage A m).Laws where
  ν_g := PrimeProd.nu_smul
  ν_lip := PrimeProd.dist_nu_le hm
  ν_nrm := PrimeProd.dist_nu_base hm
  b_concave := PrimeProd.b_concave
  b_base := PrimeProd.b_base (A := A) (m := m)
  b_smul := PrimeProd.b_smul
  b_g := PrimeProd.b_mv
  b_lip := PrimeProd.b_lip hm
  inner_le_busemann := PrimeProd.inner_le_busemann hm
  dist_ν_sq := PrimeProd.dist_nu_sq hm

end AbcFoundations.Heights.FinitePlaces
