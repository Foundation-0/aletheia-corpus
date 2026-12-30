module

public import AbcConjecture.Foundations.Preliminaries.HarderNarasimhan.OperatorMatrices

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AbcFoundations
namespace HarderNarasimhan
namespace FrobeniusContact
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {q : ℕ}

def residueComponent (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  (basisMonomials K).constr K fun i => if i % q = r then X ^ (i / q) else 0
def xPowMulExpand (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K (X ^ r) ∘ₗ (expand K q).toLinearMap

theorem xPowMulExpand_apply (r : ℕ) (f : K[X]) : xPowMulExpand K q r f = X ^ r * expand K q f := rfl

theorem residueComponent_X_pow (r i : ℕ) : residueComponent K q r (X ^ i) = if i % q = r then X ^ (i / q) else 0 := by
  have := (basisMonomials K).constr_basis K (fun i => if i % q = r then (X : K[X]) ^ (i / q) else 0) i
  simpa only [residueComponent, coe_basisMonomials, monomial_one_right_eq_X_pow] using this

theorem lin_ext {S T : K[X] →ₗ[K] K[X]} (h : ∀ i, S (X ^ i) = T (X ^ i)) : S = T :=
  (basisMonomials K).ext fun i => by simpa only [coe_basisMonomials, monomial_one_right_eq_X_pow] using h i

theorem eq_mul_add_iff {r : ℕ} (hr : r < q) (i j : ℕ) : i = q * j + r ↔ i % q = r ∧ j = i / q := by
  constructor
  · rintro rfl
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact (Nat.div_add_mod i q).symm

theorem coeff_residueComponent {r : ℕ} (hr : r < q) (f : K[X]) (j : ℕ) : (residueComponent K q r f).coeff j = f.coeff (q * j + r) := by
  have : lcoeff K j ∘ₗ residueComponent K q r = lcoeff K (q * j + r) := (basisMonomials K).ext fun i => by
    simp only [coe_basisMonomials, monomial_one_right_eq_X_pow, LinearMap.comp_apply, lcoeff_apply, residueComponent_X_pow,
      coeff_X_pow, eq_comm (a := q * j + r), eq_mul_add_iff hr]
    split_ifs with h <;> simp_all [coeff_X_pow]
  exact LinearMap.congr_fun this f

theorem pick_eq {r : ℕ} (hr : r < q) (e : ℕ) : pick K q r e = opMat (residueComponent K q r) e _ := by
  ext j i
  simp [pick, opMat, coeff_residueComponent hr, coeff_X_pow, eq_comm]

theorem lt_idx_iff {r : ℕ} (hr : r < q) (e j : ℕ) : j < (e + q - 1 - r) / q ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, mul_comm j q]
  omega

theorem degree_residueComponent_lt {r : ℕ} (hr : r < q) {f : K[X]} {e e' : ℕ} (hf : f.degree < e) (h : ∀ j, q * j + r < e → j < e') :
    (residueComponent K q r f).degree < e' :=
  (degree_lt_iff_coeff_zero _ _).2 fun j hj => by
    rw [coeff_residueComponent hr]
    exact (degree_lt_iff_coeff_zero _ _).1 hf _ (not_lt.1 fun h' => (h j h').not_ge hj)

theorem residueComponent_expand_mul (hq : 0 < q) (r : ℕ) (a f : K[X]) : residueComponent K q r (expand K q a * f) = a * residueComponent K q r f := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]
  | monomial n c =>
    have : residueComponent K q r ∘ₗ LinearMap.mulLeft K (X ^ (q * n)) = LinearMap.mulLeft K (X ^ n) ∘ₗ residueComponent K q r :=
      lin_ext fun i => by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← pow_add, residueComponent_X_pow, Nat.mul_add_mod,
          Nat.mul_add_div hq, mul_ite, mul_zero]
    have := LinearMap.congr_fun this f
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at this
    rw [← C_mul_X_pow_eq_monomial, map_mul (expand K q), map_pow (expand K q), expand_C, expand_X,
      ← pow_mul, mul_assoc, mul_assoc, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, this]

theorem sum_xPowMulExpand_pickL (hq : 0 < q) : ∑ r : Fin q, xPowMulExpand K q r ∘ₗ residueComponent K q r = LinearMap.id :=
  lin_ext fun i => by
    rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨i % q, Nat.mod_lt i hq⟩ (fun r _ h => ?_) (by simp)]
    · simp [residueComponent_X_pow, xPowMulExpand_apply, ← pow_mul, ← pow_add, Nat.mod_add_div]
    · rw [LinearMap.comp_apply, residueComponent_X_pow, ite_eq_right fun h' => h (Fin.ext h'.symm), map_zero]

theorem mem_pull {a : Fam M} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (a.pull q e).1 ↔ ∀ r : Fin q, act M.W (pick K q r e) x ∈ (a _).1 := by
  refine ⟨fun h r => (iInf_le (fun r : Fin q => (a _).comap (pick K q r e)) r :) h, fun h => ?_⟩
  rw [Fam.pull, ← Finset.inf_univ_eq_iInf]
  exact (PP.Sub.coe_finsetInf _ _).ge (Submodule.mem_finsetInf.2 fun r _ => h r)

theorem opMat_eq_sum_pick (hq : 0 < q) (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    opMat T e e' = ∑ r : Fin q, opMat (T ∘ₗ xPowMulExpand K q r) ((e + q - 1 - r) / q) e' * pick K q r e := by
  have : T = ∑ r : Fin q, (T ∘ₗ xPowMulExpand K q r) ∘ₗ residueComponent K q r := LinearMap.ext fun f => by
    conv_lhs => rw [← LinearMap.id_apply (R := K) f, ← sum_xPowMulExpand_pickL hq, LinearMap.sum_apply, map_sum]
    rw [LinearMap.sum_apply]; rfl
  conv_lhs => rw [this, opMat_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [pick_eq r.2, opMat_mul _ _ _ fun i hi => degree_residueComponent_lt r.2 (low_X_pow hi) fun j => (lt_idx_iff r.2 e j).2]

theorem pull_map_le (hq : 0 < q) {a : Fam M} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} {B : M.Sub (Fin e')}
    (h : ∀ r < q, (a ((e + q - 1 - r) / q)).map (opMat (T ∘ₗ xPowMulExpand K q r) _ e') ≤ B) :
    (a.pull q e).map (opMat T e e') ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [opMat_eq_sum_pick hq, act_sum]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [act_mul]
  exact h r r.2 ⟨_, mem_pull.1 hx r, rfl⟩

theorem le_pull {a : Fam M} {e : ℕ} {B : M.Sub (Fin e)}
    (h : ∀ r < q, B.map (opMat (residueComponent K q r) e _) ≤ a ((e + q - 1 - r) / q)) : B ≤ a.pull q e :=
  le_iInf fun r => by rw [pick_eq r.2]; exact PP.Sub.map_le_iff.1 (h r r.2)

theorem pull_mono {a b : Fam M} {e : ℕ} (h : ∀ r < q, a ((e + q - 1 - r) / q) ≤ b _) : a.pull q e ≤ b.pull q e :=
  iInf_mono fun r => PP.Sub.comap_mono _ (h r r.2)

theorem pull_map_mulBy (hq : 0 < q) {a : Fam M} (h : a.Mul) {u : K[X]} {e e' : ℕ} (he : e + u.natDegree ≤ e') :
    (a.pull q e).map (mulBy u e e') ≤ a.pull q e' := by
  refine le_pull fun r hr => ?_
  rw [mulBy_eq, map_opMat_map _ _ _ fun i hi => low_mul le_rfl (low_X_pow hi) he]
  refine pull_map_le hq _ fun s hs => ?_
  have op : (residueComponent K q r ∘ₗ LinearMap.mulLeft K u) ∘ₗ xPowMulExpand K q s =
      LinearMap.mulLeft K (residueComponent K q r (u * X ^ s)) := LinearMap.ext fun f => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, xPowMulExpand_apply]
    rw [← mul_assoc, mul_comm, residueComponent_expand_mul hq, mul_comm]
  rw [op, ← mulBy_eq]
  rcases eq_or_ne (residueComponent K q r (u * X ^ s)) 0 with h0 | h0
  · rintro _ ⟨x, -, rfl⟩
    rw [h0, show mulBy (0 : K[X]) _ _ = 0 by ext; simp [mulBy], act_zero]
    exact zero_mem _
  obtain ⟨n, hn⟩ : ∃ n, n = (e + q - 1 - s) / q := ⟨_, rfl⟩
  rcases n with _ | n
  · rw [← hn]
    rintro _ ⟨x, -, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _
  refine map_mulBy h ?_
  have h₁ : q * n + s < e := (lt_idx_iff hs e n).1 (by omega)
  have h₂ : q * (residueComponent K q r (u * X ^ s)).natDegree + r ≤ u.natDegree + s := by
    have := leadingCoeff_ne_zero.2 h0
    rw [leadingCoeff, coeff_residueComponent hr] at this
    exact (le_natDegree_of_ne_zero this).trans (natDegree_mul_le.trans (by simp))
  have := (lt_idx_iff hr e' (n + (residueComponent K q r (u * X ^ s)).natDegree)).2 (by rw [mul_add]; omega)
  omega

def FrobPow (K : Type) [Field K] (q : ℕ) : Prop :=
  0 < q ∧ ∀ α β : K, (C α * X + C β) ^ q = expand K q (C (α ^ q) * X + C (β ^ q))

theorem sat_pull (hq : FrobPow K q) {a : Fam M} (h : a.Sat) (hm : a.Mul) : (a.pull q).Sat := by
  intro α β e hne
  rw [mulLin_eq]
  refine le_antisymm (le_pull fun r hr => ?_)
    (PP.Sub.map_le_iff.1 (pull_map_mulBy hq.1 hm (Nat.add_le_add_left natDegree_linear_le e)))
  have hne' : (α ^ q, β ^ q) ≠ 0 := fun h0 => hne (by
    rw [Prod.ext_iff] at h0 ⊢
    exact ⟨pow_eq_zero_iff hq.1.ne' |>.1 h0.1, pow_eq_zero_iff hq.1.ne' |>.1 h0.2⟩)
  have idx : (e + q - 1 - r) / q + 1 = (e + q + q - 1 - r) / q := by
    rw [show e + q + q - 1 - r = e + q - 1 - r + q by omega, Nat.add_div_right _ hq.1]
  have lin : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le
  rw [← h _ _ _ hne', ← PP.Sub.map_le_iff, mulLin_eq, mulBy_eq (C (α ^ q) * X + C (β ^ q)), idx,
    map_opMat_map _ _ _ fun i hi => degree_residueComponent_lt hr (low_X_pow hi) fun j => (lt_idx_iff hr e j).2]
  have op : LinearMap.mulLeft K (C (α ^ q) * X + C (β ^ q)) ∘ₗ residueComponent K q r =
      residueComponent K q r ∘ₗ LinearMap.mulLeft K ((C α * X + C β) ^ (q - 1) * (C α * X + C β)) := LinearMap.ext fun f => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← pow_succ, Nat.sub_add_cancel hq.1, hq.2, residueComponent_expand_mul hq.1]
  have deg : ((C α * X + C β) ^ (q - 1)).natDegree ≤ q - 1 := by simpa using natDegree_pow_le_of_le (q - 1) lin
  have deg' := natDegree_mul_le (p := (C α * X + C β) ^ (q - 1)) (q := C α * X + C β)
  rw [op, ← map_opMat_map _ _ _ fun i hi => low_mul le_rfl (low_X_pow hi) (show _ ≤ e + q by omega), ← mulBy_eq,
    ← map_mulBy_map _ _ (e' := e + 1) _ (by omega), ← pick_eq hr, PP.Sub.map_le_iff]
  refine le_trans ?_ (iInf_le (fun r : Fin q => (a _).comap (pick K q r (e + q))) ⟨r, hr⟩)
  exact (PP.Sub.map_mono _ (PP.Sub.map_le_iff.2 le_rfl)).trans (pull_map_mulBy hq.1 hm (by omega))

theorem pull_map_evRow (hq : 0 < q) {a : Fam M} (p : K × K) (e : ℕ) {S : M.Sub Unit}
    (h : ∀ n, (a n).map (evRow (p.1 ^ q, p.2 ^ q) n) ≤ S) : (a.pull q e).map (evRow p e) ≤ S := by
  have : evRow p e = ∑ r : Fin q, (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - q * ((e + q - 1 - r) / q - 1))) •
      (evRow (p.1 ^ q, p.2 ^ q) ((e + q - 1 - r) / q) * pick K q r e) := by
    ext _ i
    have hr := Nat.mod_lt i hq
    have hi := (Nat.div_add_mod i q).symm
    have hj := (lt_idx_iff hr e (i / q)).2 (hi ▸ i.2)
    rw [Matrix.sum_apply, Finset.sum_eq_single ⟨i % q, hr⟩ (fun r _ h => ?_) (by simp), Matrix.smul_apply,
      Matrix.mul_apply, Finset.sum_eq_single ⟨i / q, hj⟩ (fun j _ h => ?_) (by simp)]
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hj
      have := (lt_idx_iff hr e (i / q + n)).1 (by omega)
      simp only [evRow, pick, ← hi, ite_true, mul_one, smul_eq_mul, ← pow_mul, hn]
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
      rw [mul_add] at this
      congr 2
      · omega
      · rw [show (i : ℕ) / q + n + 1 - 1 - i / q = n by omega, Nat.add_sub_cancel, mul_add]; omega
    · rw [pick, ite_eq_right fun h' => h (Fin.ext ((eq_mul_add_iff hr _ _).1 h').2), mul_zero]
    · rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_zero fun j _ => ?_, smul_zero]
      rw [pick, ite_eq_right fun h' => h (Fin.ext ((eq_mul_add_iff r.2 _ _).1 h').1.symm), mul_zero]
  rintro _ ⟨x, hx, rfl⟩
  rw [this, act_sum]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [act_smul, act_mul]
  exact Submodule.smul_mem _ _ (h _ ⟨_, mem_pull.1 hx r, rfl⟩)

theorem flag_pull (hq : 0 < q) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    (hl : rowLinearForm g' 0 ^ q = expand K q (rowLinearForm g 0)) {A : ℕ → M.Sub Unit} (hA : Monotone A) (e : ℕ) :
    flag g' (fun j => A (j / q)) e = Fam.pull q (flag g A) e := by
  refine le_antisymm (le_pull fun r hr => ?_) ?_
  · refine flag_map_le_flag g' hg _ (· / q) (fun i s h => hA h) fun i hi => ?_
    have hi' := Nat.div_add_mod i q
    refine ⟨residueComponent K q r (rowLinearForm g' 0 ^ (i % q) * rowLinearForm g' 1 ^ (e - 1 - i)),
      degree_residueComponent_lt hr (low_mul (natDegree_linearPoly_pow_le g' 0 _) (low_snd g' hi) le_rfl) fun j hj => ?_, ?_⟩
    · have := (lt_idx_iff hr e (j + i / q)).2 (by rw [mul_add]; omega)
      omega
    · rw [← residueComponent_expand_mul hq, map_pow, ← hl, ← pow_mul, ← mul_assoc, ← pow_add, hi', bas]
  · rw [← PP.Sub.map_one (Fam.pull q (flag g A) e), ← opMat_id]
    refine pull_map_le hq _ fun r hr => ?_
    refine flag_map_le_flag g hg' _ (q * ·) (fun i s h => hA ((Nat.le_div_iff_mul_le hq).2 (by rwa [mul_comm])))
      fun i hi => ⟨X ^ r * expand K q (rowLinearForm g 1 ^ ((e + q - 1 - r) / q - 1 - i)), low_of_lt ?_, ?_⟩
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hi
      have h₁ := (lt_idx_iff hr e (i + n)).1 (by omega)
      have h₂ := Nat.mul_le_mul_right q (natDegree_linearPoly_pow_le g 1 n)
      rw [show (e + q - 1 - r) / q - 1 - i = n by omega]
      refine natDegree_mul_le.trans_lt ?_
      rw [natDegree_X_pow, natDegree_expand, mul_add] at *
      rw [mul_comm n q] at h₂
      omega
    · rw [LinearMap.id_comp, xPowMulExpand_apply, bas, map_mul, map_pow, ← hl, pow_mul]
      ring

end FrobeniusContact
end HarderNarasimhan
end AbcFoundations
