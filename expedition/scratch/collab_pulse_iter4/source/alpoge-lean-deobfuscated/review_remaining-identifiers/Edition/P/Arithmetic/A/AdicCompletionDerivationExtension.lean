/- Reading edition
Shows that any integer derivation maps each ideal power into the previous power, inducing
a compatible family on quotients that extends the derivation to the adic completion.
-/

module
public import P.Arithmetic.L.LocalAndAffineFrameStatements

public section

noncomputable section

namespace ArithmeticCore.Complete2

namespace ExtendDerivationAdicCompletion

variable {R : Type} [CommRing R] (I : Ideal R) (d : Derivation ℤ R R)

theorem mem_pow_smul_top_iff (n : ℕ) (a : R) :
    a ∈ (I ^ n • ⊤ : Submodule R R) ↔ a ∈ I ^ n := by
  rw [smul_eq_mul, Ideal.mul_top]

theorem deriv_mem_pow_of_mem_pow_succ (n : ℕ) : ∀ a ∈ I ^ (n + 1), d a ∈ I ^ n := by
  induction n with
  | zero => intro a _; simp
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine add_mem (Ideal.mul_mem_right _ _ hx) ?_
      rw [pow_succ, mul_comm y]
      exact Ideal.mul_mem_mul (ih x hx) hy
    · intro x y hx hy
      rw [map_add]
      exact add_mem hx hy

theorem mk_deriv_eq_of_mk_eq {n : ℕ} {a b : R}
    (h : (Submodule.Quotient.mk a : R ⧸ (I ^ (n + 1) • ⊤ : Submodule R R)) = Submodule.Quotient.mk b) :
    (Submodule.Quotient.mk (d a) : R ⧸ (I ^ n • ⊤ : Submodule R R)) = Submodule.Quotient.mk (d b) := by
  rw [Submodule.Quotient.eq, mem_pow_smul_top_iff] at h ⊢
  rw [← map_sub]
  exact deriv_mem_pow_of_mem_pow_succ I d n _ h

def quotientRep {n : ℕ} (q : R ⧸ (I ^ n • ⊤ : Submodule R R)) : R :=
  (Submodule.Quotient.mk_surjective _ q).choose

theorem mk_quotientRep {n : ℕ} (q : R ⧸ (I ^ n • ⊤ : Submodule R R)) :
    Submodule.Quotient.mk (quotientRep I q) = q :=
  (Submodule.Quotient.mk_surjective _ q).choose_spec

def derivationAtLevel (x : AdicCompletion I R) (n : ℕ) : R ⧸ (I ^ n • ⊤ : Submodule R R) :=
  Submodule.Quotient.mk (d (quotientRep I (x.val (n + 1))))

theorem derivationAtLevel_apply_mk (x : AdicCompletion I R) (n : ℕ) (a : R) (ha : Submodule.Quotient.mk a = x.val (n + 1)) :
    derivationAtLevel I d x n = Submodule.Quotient.mk (d a) :=
  mk_deriv_eq_of_mk_eq I d ((mk_quotientRep I _).trans ha.symm)

theorem transitionMap_extendLevel (x : AdicCompletion I R) {m n : ℕ} (hmn : m ≤ n) :
    AdicCompletion.transitionMap I R hmn (derivationAtLevel I d x n) = derivationAtLevel I d x m := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  rw [derivationAtLevel_apply_mk I d x n a ha, derivationAtLevel_apply_mk I d x m a ?_]
  · rfl
  · rw [← x.2 (Nat.succ_le_succ hmn), ← ha]
    rfl

def extend2 (x : AdicCompletion I R) : AdicCompletion I R :=
  ⟨derivationAtLevel I d x, fun hmn => transitionMap_extendLevel I d x hmn⟩

theorem val_eq_mk_of_val_succ_eq (x : AdicCompletion I R) (n : ℕ) (a : R)
    (ha : Submodule.Quotient.mk a = x.val (n + 1)) : x.val n = Submodule.Quotient.mk a := by
  rw [← x.2 (Nat.le_succ n), ← ha]
  rfl

theorem extend_add (x y : AdicCompletion I R) : extend2 I d (x + y) = extend2 I d x + extend2 I d y := by
  refine AdicCompletion.ext fun n => ?_
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.val (n + 1))
  show derivationAtLevel I d (x + y) n = derivationAtLevel I d x n + derivationAtLevel I d y n
  rw [derivationAtLevel_apply_mk I d (x + y) n (a + b) ?_, derivationAtLevel_apply_mk I d x n a ha,
      derivationAtLevel_apply_mk I d y n b hb, map_add,
    Submodule.Quotient.mk_add]
  rw [Submodule.Quotient.mk_add, ha, hb]
  rfl

theorem extend_leibniz (x y : AdicCompletion I R) :
    extend2 I d (x * y) = x • extend2 I d y + y • extend2 I d x := by
  refine AdicCompletion.ext fun n => ?_
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.val (n + 1))
  show derivationAtLevel I d (x * y) n = x.val n * derivationAtLevel I d y n + y.val n *
      derivationAtLevel I d x n
  rw [derivationAtLevel_apply_mk I d (x * y) n (a * b) ?_, derivationAtLevel_apply_mk I d x n a ha,
      derivationAtLevel_apply_mk I d y n b hb,
    val_eq_mk_of_val_succ_eq I x n a ha, val_eq_mk_of_val_succ_eq I y n b hb, Derivation.leibniz]
  · rfl
  · rw [AdicCompletion.val_mul, ← ha, ← hb]
    rfl

def adicCompletionDerivation : Derivation ℤ (AdicCompletion I R) (AdicCompletion I R) :=
  Derivation.mk' (AddMonoidHom.mk' (extend2 I d) (extend_add I d)).toIntLinearMap (extend_leibniz I d)

theorem extend_algebraMap2 (a : R) :
    adicCompletionDerivation I d (algebraMap R _ a) = algebraMap R _ (d a) := by
  refine AdicCompletion.ext fun n => ?_
  show derivationAtLevel I d (algebraMap R _ a) n = _
  rw [derivationAtLevel_apply_mk I d _ n a rfl]
  rfl

end ExtendDerivationAdicCompletion

theorem extend_derivation_adic_completion : ExtendDerivationAdicCompletion := by
  intro R _ I d
  exact ⟨ExtendDerivationAdicCompletion.adicCompletionDerivation I d, ExtendDerivationAdicCompletion.extend_algebraMap2 I d⟩

end ArithmeticCore.Complete2
