module

public import AbcConjecture.Foundations.WittJets.LengthDimension.PsiMap
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.EndomorphismImages

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary.MirrorLengths
open FiniteLengthSystem PP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem blockDegree_eq_sum₂ (p : ℕ) (ω : ι → ℝ) (a : WittPolynomials.Mon dep) :
    WittPolynomials.generatorDegree₂ p ω a = ∑ β : WittPolynomials.Var dep, ω β.1.1 * (a β / (p : ℝ) ^ β.1.2) := by
  rw [WittPolynomials.generatorDegree₂, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [nsmul_eq_mul]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem restrictSupport_le {K : Type} [Field K] {s : Set (WittPolynomials.Mon dep)} {U : Submodule K (WittPolynomials.O K dep)}
    (h : ∀ a ∈ s, MvPolynomial.monomial a 1 ∈ U) : MvPolynomial.restrictSupport K s ≤ U := fun φ hφ => by
  rw [φ.as_sum]
  refine U.sum_mem fun a ha => ?_
  have := U.smul_mem (φ.coeff a) (h a (hφ ha))
  rwa [MvPolynomial.smul_monomial, smul_eq_mul, mul_one] at this

theorem chi_above (T : Finset ι) (β : WittPolynomials.Var dep) : (chi (above dep T) β : ℝ) = WittPolynomials.towerIndicator T β.1.1 := by
  by_cases h : β.1.1 ∈ T <;> simp [chi, above, WittPolynomials.towerIndicator, h]

theorem sum_chi {B : Type} [Fintype B] [DecidableEq B] (T : Finset B) (f : B → ℝ) :
    ∑ β, (chi T β : ℝ) * f β = ∑ β ∈ T, f β := by
  rw [← Finset.sum_subset (Finset.subset_univ T) fun β _ h => by simp [chi, h]]
  exact Finset.sum_congr rfl fun β h => by simp [chi, h]

variable (S : BlockActionData dep)

def into (t : WittPolynomials.Var dep → ℕ) (L : S.m.N.Sub Unit) : Submodule (PrimeFieldClosure₂ S.p) (WittPolynomials.O (PrimeFieldClosure₂ S.p) dep) where
  carrier := {φ | (S.cell t).mapEnd (S.h.ϱ φ) ≤ L}
  add_mem' {φ ψ} hφ hψ := by
    rw [Set.mem_ofPred_eq, map_add]
    exact (Sub.mapEnd_add_le _ _ _).trans (sup_le hφ hψ)
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero, Sub.mapEnd_zero]
    exact bot_le
  smul_mem' c φ hφ := by
    rw [Set.mem_ofPred_eq, map_smul]
    exact (Sub.mapEnd_smul_le _ _ _).trans hφ

theorem p_pos : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem one_le_pow (k : ℕ) : (1 : ℝ) ≤ (S.p : ℝ) ^ k := one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)
theorem degree_dr_nonneg (d : WittPolynomials.Var dep → ℕ) (β : WittPolynomials.Var dep) : 0 ≤ S.dr d β := by
  have := p_pos S
  unfold BlockActionData.dr AutomorphicFormDictionary.dr
  positivity
theorem auxOperator_add_eq (d w : WittPolynomials.Var dep → ℕ) (β : WittPolynomials.Var dep) :
    S.dr (d + w) β = S.dr d β + w β / (S.p : ℝ) ^ (S.dd + β.1.2) := by
  simp only [BlockActionData.dr, AutomorphicFormDictionary.dr, Pi.add_apply, Nat.cast_add, add_div]
theorem card_mul_Δ_le : Fintype.card (WittPolynomials.Var dep) * S.P.Δ ≤ S.P.N / 100 := by
  have := S.ok.ε_le
  have := S.ok.ε_pos
  have := S.N_pos
  rw [S.ok.Δ_eq]
  nlinarith

variable {S} {t : WittPolynomials.Var dep → ℕ} {C₀ : ℝ}
theorem degree_bounds_on_generatorCell_add (h : S.Gen t C₀) {s : WittPolynomials.Mon dep} {d : WittPolynomials.Var dep → ℕ} (hd : d ∈ S.cs (t + s)) (β : WittPolynomials.Var dep) :
    2 * S.P.Δ + s β / (S.p : ℝ) ^ β.1.2 ≤ S.dr d β ∧ S.dr d β ≤ 3 * S.P.Δ + 1 + s β / (S.p : ℝ) ^ β.1.2 := by
  have hd := S.mem_cs.1 hd β
  have one : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_one_of_le₀ (one_le_pow S _) (pow_pos (p_pos S) _).le
  simp only [Pi.add_apply, Nat.cast_add, add_div] at hd
  constructor <;> linarith [h.low β, h.high β, hd.1, hd.2]

theorem far_le_into (h : S.Gen t C₀) : WittPolynomials.blockDegreeGE S.p dep (PrimeFieldClosure₂ S.p) 1 S.P.N ≤ into S t (S.m.lift (S.X.O S.P)) := by
  refine restrictSupport_le fun a (ha : S.P.N ≤ _) => ?_
  refine (S.map_ϱ a t).trans (le_trans (S.m.a.G.sub_mono ?_) S.far_le_O)
  rintro d ⟨s, hs, hd⟩ -
  have low := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (degree_bounds_on_generatorCell_add h hd β).1
  rw [← hs, blockDegree_eq_sum₂] at ha
  simp only [Pi.one_apply, one_mul] at ha
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at low
  have : (Fintype.card (WittPolynomials.Var dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (WittPolynomials.Var dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.Δ_ge]) (Nat.cast_nonneg _)
  show _ ≤ _
  linarith

theorem col_le_circ_of_mem {Z : S.Ω.Sub Unit} {v : BoundedDegreeExponent S.p dep S.P.N → PrimeFieldClosure₂ S.p}
    (hv : ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ into S t (S.m.lift Z)) : (S.cell t).col v ≤ S.circ t Z := by
  intro x hx
  obtain ⟨g, hg, rfl⟩ := Sub.mem_col.1 hx
  refine ⟨Sub.mem_pow.2 fun a => (S.cell t).1.smul_mem (v a) hg, hv ⟨_, hg, funext fun _ => ?_⟩⟩
  simp [actEnd_apply, BlockActionData.Ψ]

theorem lift_le_letter (Y : S.Ω.Sub Unit) : S.m.lift Y ≤ S.m.lift (S.X.M S.P ⊓ Y ⊔ S.X.O S.P) := by
  rw [← S.m.lift_trace Y, inf_comm]
  exact S.m.mono (sup_le_sup_left S.K0_le_O _)

theorem err_le {f : S.m.N.toPP.defEnd} (hf : f ∈ WittPolynomials.piece S.p (PrimeFieldClosure₂ S.p) (dep := WittPolynomials.blockOrder dep) S.m.a.T
    fun w => (S.p : ℝ) ≤ ∑ β, (w β : ℝ) / (S.p : ℝ) ^ (S.dd + β.1.2)) (U : S.m.N.Sub Unit) :
    U.mapEnd f ≤ S.m.lift (S.X.O S.P) := by
  refine (Sub.mapEnd_mono f (le_top.trans S.m.a.G.sub_univ.ge)).trans ((S.map_piece hf _).trans ?_)
  refine le_trans (S.m.a.G.sub_mono ?_) S.far_le_O
  rintro _ ⟨d, -, w, hw, rfl⟩ -
  have : (Fintype.card (WittPolynomials.Var dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (WittPolynomials.Var dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.Δ_ge]) (Nat.cast_nonneg _)
  have nonneg : 0 ≤ ∑ β, S.dr d β := Finset.sum_nonneg fun β _ => degree_dr_nonneg S d β
  show _ ≤ _
  simp only [auxOperator_add_eq, Finset.sum_add_distrib]
  linarith [card_mul_Δ_le S, S.cut, S.ok.R_ge, S.Δ_ge, S.N_pos]

theorem main_le (h : S.Gen t C₀) (z : WittPolynomials.Var dep → ℤ) (T : Finset ι) {θ : ℝ} {a : WittPolynomials.Mon dep}
    (ha : WittPolynomials.generatorDegree₂ S.p (WittPolynomials.towerIndicator T) a ≤ θ - 3 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ) {J : S.m.N.toPP.defEnd}
    (hJ : J ∈ WittPolynomials.piece S.p (PrimeFieldClosure₂ S.p) (dep := WittPolynomials.blockOrder dep) S.m.a.T fun w => ∀ β, w β ≤ 2 * S.p ^ (S.dd + β.1.2)) :
    (S.cell t).mapEnd
        (WittPolynomials.val (dep := WittPolynomials.blockOrder dep) S.m.a.T (WittPolynomials.auxiliaryPoint S.p (PrimeFieldClosure₂ S.p) z) * J * S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.lift (S.X.Y z (chi (above dep T)) 0 ((above dep T).card * S.P.A - θ)) := by
  rw [Sub.mapEnd_mul, Sub.mapEnd_mul]
  refine (Sub.mapEnd_mono _ ((Sub.mapEnd_mono J (S.map_ϱ a t)).trans (S.map_piece hJ _))).trans ?_
  refine S.m.a.G.mapEnd_sub_le ?_
  rintro _ ⟨d, ⟨s, hs, hd⟩, w, hw, rfl⟩
  refine S.m.move z _ _ _ ?_
  have each : ∀ β ∈ above dep T, S.P.A - (2 * S.P.Δ + 6) - s β / (S.p : ℝ) ^ β.1.2 ≤
      S.P.A + S.P.Δ - 3 - S.dr (d + w) β := fun β _ => by
    have two : w β / (S.p : ℝ) ^ (S.dd + β.1.2) ≤ 2 :=
      (div_le_iff₀ (pow_pos (p_pos S) _)).2 (by exact_mod_cast hw β)
    linarith [auxOperator_add_eq S d w β, (degree_bounds_on_generatorCell_add h hd β).2]
  refine le_trans ?_ (Finset.sum_le_sum each)
  rw [← hs, blockDegree_eq_sum₂] at ha
  simp only [← chi_above, sum_chi] at ha
  have card : ((above dep T).card : ℝ) * (2 * S.P.Δ + 6) ≤ Fintype.card (WittPolynomials.Var dep) * (3 * S.P.Δ) :=
    mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _)) (by linarith [S.Δ_ge]) (by linarith [S.Δ_ge])
      (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

theorem map_mulLeft_le_into_letterT (h : S.Gen t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (WittPolynomials.blockDegreeLE S.p dep (PrimeFieldClosure₂ S.p) (WittPolynomials.towerIndicator T) (θ - 3 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ)).map
      (LinearMap.mulLeft (PrimeFieldClosure₂ S.p) (S.h.e z)) ≤ into S t (S.m.lift (S.letterT z T θ)) := by
  refine Submodule.map_le_iff_le_comap.2 (restrictSupport_le fun a ha => ?_)
  obtain ⟨J, hJ, err⟩ := S.h.lift.point z
  have main := (main_le h (fun β => z β.1.1) T ha hJ).trans (lift_le_letter _)
  have small := (err_le err ((S.cell t).mapEnd (S.h.ϱ (MvPolynomial.monomial a 1)))).trans
    (S.m.mono (le_sup_right : _ ≤ S.letterT z T θ))
  rw [← Sub.mapEnd_mul] at small
  have total := (Sub.mapEnd_add_le _ _ _).trans (sup_le main small)
  rw [← add_mul, add_sub_cancel, ← map_mul] at total
  exact total

theorem measurableSet_level {B : Type} [Fintype B] (s t : B → ℝ≥0) (c : ℝ) :
    MeasurableSet {ω : Lv B | c ≤ lin s t ω} := measurableSet_le measurable_const (measurable_lin s t)

theorem farC_le_into_lift (h : S.Gen t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    WittPolynomials.blockDegreeGE S.p dep (PrimeFieldClosure₂ S.p) (fun l => ω l) γ ≤ into S t (S.m.lift (S.letterC ω γ)) := by
  refine restrictSupport_le fun a (ha : γ ≤ _) => ?_
  refine (S.map_ϱ a t).trans (S.m.a.G.sub_le ?_)
  rintro d ⟨s, hs, hd⟩
  refine (S.m.box₁ d).trans (le_trans (S.m.mono ?_) (lift_le_letter _))
  have meas : MeasurableSet {x : Lv (WittPolynomials.Var dep) | ∀ β, |S.P.y x β - S.dr d β| ≤ 2} := by
    have := S.P.measurable_y (B := WittPolynomials.Var dep)
    rw [Set.ofPred_forall]
    exact .iInter fun β => measurableSet_le (by fun_prop) measurable_const
  rw [S.X.Y_zero]
  refine S.X.C.cell_mono (S.P.measurableSet_subquotientRegion.inter meas) (measurableSet_level _ _ _)
    (LE.le.eventuallySubset ?_)
  rintro x ⟨⟨box, -⟩, near⟩
  rw [← hs, blockDegree_eq_sum₂] at ha
  refine ha.trans (Finset.sum_le_sum fun β _ => ?_)
  have v : S.P.A ≤ (x β).1 + (x β).2 := (box β).1
  have y : -2 ≤ S.P.A + S.P.Δ - (x β).1 - S.dr d β := (abs_le.1 (near β)).1
  rw [Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left (by linarith [(degree_bounds_on_generatorCell_add h hd β).1, S.Δ_ge]) (ω _).2

end AbcFoundations.WittJets.AutomorphicFormDictionary.MirrorLengths
