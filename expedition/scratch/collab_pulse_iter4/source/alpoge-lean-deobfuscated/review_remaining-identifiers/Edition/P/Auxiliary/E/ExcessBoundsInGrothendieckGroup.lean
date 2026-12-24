/- Reading edition
Defines entropy cost and excess bound predicates on the Grothendieck group of basis change
classes, proves closure under addition and natural multiples, and shows any excess bound
for zero is nonpositive.
-/

module

public import P.Auxiliary.T.TransferCertificatesAndPolynomialAction

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.GeneratedSubmoduleCone
open ArithmeticModel

variable {A : ArithmeticModel}

def HasEntropyCost (u : EquivariantBasisChanges A) (h : ℝ) : Prop :=
  ∃ (μ : Type) (_ : Fintype μ) (U : μ → A.M.Sub Unit) (hU : ∀ j, U j ∈ A.basicSubs),
    weightLevelSet (LocalModels.productSub U) (generated_sigma_tensor2 fun j => generated_of_mem (hU j)) = u ∧
      ∑ j, Real.binEntropy (FiniteRankModel.size2 (U j)) = h

theorem HasEntropyCost.topPath : HasEntropyCost (0 : EquivariantBasisChanges A) 0 :=
  ⟨Empty, inferInstance, Empty.elim, (·.elim), empty_class_eq_zero _, by simp⟩

theorem HasEntropyCost.of_mem_basicSubs {U : A.M.Sub Unit} (hU : U ∈ A.basicSubs) :
    HasEntropyCost (weightLevelSet U (generated_of_mem hU)) (Real.binEntropy (FiniteRankModel.size2 U)) :=
  ⟨Unit, inferInstance, fun _ => U, fun _ => hU,
    class_eq_of_eventually_eq (SubmoduleModel.Sub.ext fun _ => by rw [LocalModels.mem_sigmaTensor_iff, Unique.forall_iff]) _ _, by simp⟩

theorem HasEntropyCost.add {u u' : EquivariantBasisChanges A} {h h' : ℝ} (hu : HasEntropyCost u h) (hu' : HasEntropyCost u' h') :
    HasEntropyCost (u + u') (h + h') := by
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  obtain ⟨μ', _, U', hU', rfl, rfl⟩ := hu'
  exact ⟨μ ⊕ μ', inferInstance, Sum.elim U U', Sum.forall.2 ⟨hU, hU'⟩,
    class_eq_of_eventually_eq (GeneratedSubmoduleCone.sigmaTensor_sum_elim U U') _ _, Fintype.sum_sum_type _⟩

theorem HasEntropyCost.shift_nsmul {u : EquivariantBasisChanges A} {h : ℝ} (hu : HasEntropyCost u h) (n : ℕ) : HasEntropyCost (n • u) (n * h) := by
  induction n with
  | zero => simpa using HasEntropyCost.topPath
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hu

theorem PolynomialAction.le_entropy_of_balance {a b u t : EquivariantBasisChanges A} {v h : ℝ} (hab2 : PolynomialAction a b v) (hu : HasEntropyCost u h)
    (e : b + u = a + t) : v ≤ h := by
  obtain ⟨p, rfl, rfl, hPAux⟩ := hab2
  obtain ⟨μ, _, U, hU, rfl, rfl⟩ := hu
  induction t using EquivariantBasisChanges.indicator2 with | _ θ T hT
  obtain ⟨f, hf⟩ := weightLevelSet_eq_iff.1 e
  have hc := (⟨p.S, p.word, p.g, p.inj, Real.log p.R, fun k i hk => by
    refine Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 hk)) ?_
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast p.bound k i, U, hU, T, f, hf⟩ : SubmoduleIterationData A _ _ _ _ _).iteration_gain_nonpos
  simp only [SubmoduleIterationData.gain] at hc
  simp only [TransferCertificate.val] at hPAux
  linarith

theorem nsmul_add_eq_of_add_eq {M : Type*} [AddCommMonoid M] {x y c : M} (e : x + c = y + c)
    (n : ℕ) : n • x + c = n • y + c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, add_right_comm, ih, add_assoc, add_comm c x, e, ← add_assoc]

theorem PolynomialAction.le_of_polynomialAction {a b u t c : EquivariantBasisChanges A} {v h : ℝ} (hab2 : PolynomialAction a b v) (hu : HasEntropyCost u h)
    (e : b + u + c = a + t + c) : v ≤ h := by
  obtain ⟨w, hw⟩ := PolynomialAction.refl2 c
  have key (n : ℕ) : n * v + w ≤ n * h := by
    refine ((hab2.shift_nsmul n).add hw).le_entropy_of_balance (hu.shift_nsmul n) (t := n • t) ?_
    have := nsmul_add_eq_of_add_eq e n
    rw [nsmul_add, nsmul_add] at this
    convert this using 1 <;> abel
  by_contra hlt
  push_neg at hlt
  obtain ⟨n, hn⟩ := exists_nat_gt (-w / (v - h))
  rw [div_lt_iff₀ (sub_pos.2 hlt), mul_sub] at hn
  linarith [key n]

abbrev BasisChangeGrothendieckGroup (A : ArithmeticModel) : Type 1 := Algebra.GrothendieckAddGroup (EquivariantBasisChanges A)
abbrev inducedMap : EquivariantBasisChanges A →+ BasisChangeGrothendieckGroup A := Algebra.GrothendieckAddGroup.of

theorem of_eq_iff_exists_add_eq {a b : EquivariantBasisChanges A} : inducedMap a = inducedMap b ↔ ∃ c, a + c = b + c :=
  (AddLocalization.addMonoidOf ⊤).eq_iff_exists.trans
    ⟨fun ⟨c, h⟩ => ⟨c, by rwa [add_comm, add_comm b]⟩,
      fun ⟨c, h⟩ => ⟨⟨c, AddSubmonoid.mem_top c⟩, by rwa [add_comm, add_comm _ b]⟩⟩

def HasExcessBound (x : BasisChangeGrothendieckGroup A) (γ : ℝ) : Prop :=
  ∃ a b u t v h, PolynomialAction a b v ∧ HasEntropyCost u h ∧ x = inducedMap b + inducedMap u - (inducedMap a + inducedMap t) ∧ γ ≤ v - h

theorem HasExcessBound.topPath : HasExcessBound (0 : BasisChangeGrothendieckGroup A) 0 :=
  ⟨0, 0, 0, 0, 0, 0, PolynomialAction.topPath, HasEntropyCost.topPath, by simp, by simp⟩

theorem HasExcessBound.add {x y : BasisChangeGrothendieckGroup A} {γ δ : ℝ} (hx : HasExcessBound x γ) (hy : HasExcessBound y δ) :
    HasExcessBound (x + y) (γ + δ) := by
  obtain ⟨a, b, u, t, v, h, hab2, hu, rfl, hγ⟩ := hx
  obtain ⟨a', b', u', t', v', h', hCond, hu', rfl, hδ⟩ := hy
  exact ⟨a + a', b + b', u + u', t + t', v + v', h + h', hab2.add hCond, hu.add hu',
    by simp only [map_add]; abel, by linarith⟩

theorem HasExcessBound.shift_nsmul {x : BasisChangeGrothendieckGroup A} {γ : ℝ} (hx : HasExcessBound x γ) (n : ℕ) : HasExcessBound (n • x) (n * γ) := by
  induction n with
  | zero => simpa using HasExcessBound.topPath
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add hx

theorem HasExcessBound.map25 {a b : EquivariantBasisChanges A} {v : ℝ} (h : PolynomialAction a b v) : HasExcessBound (inducedMap b - inducedMap a) v :=
  ⟨a, b, 0, 0, v, 0, h, HasEntropyCost.topPath, by simp, by simp⟩

theorem HasExcessBound.remove_basic_tensor {u : EquivariantBasisChanges A} {h : ℝ} (hu : HasEntropyCost u h) : HasExcessBound (inducedMap u) (-h) :=
  ⟨0, 0, u, 0, 0, h, PolynomialAction.topPath, hu, by simp, by simp⟩

theorem HasExcessBound.neg2 (t : EquivariantBasisChanges A) : HasExcessBound (-inducedMap t) 0 :=
  ⟨0, 0, 0, t, 0, 0, PolynomialAction.topPath, HasEntropyCost.topPath, by simp, by simp⟩

theorem HasExcessBound.nonpos_of_zero {γ : ℝ} (h : HasExcessBound (0 : BasisChangeGrothendieckGroup A) γ) : γ ≤ 0 := by
  obtain ⟨a, b, u, t, v, h', hab2, hu, e, hγ⟩ := h
  rw [eq_comm, sub_eq_zero, ← map_add, ← map_add, of_eq_iff_exists_add_eq] at e
  obtain ⟨c, hc⟩ := e
  linarith [hab2.le_of_polynomialAction hu hc]

end AuxiliaryTheory.GeneratedSubmoduleCone
