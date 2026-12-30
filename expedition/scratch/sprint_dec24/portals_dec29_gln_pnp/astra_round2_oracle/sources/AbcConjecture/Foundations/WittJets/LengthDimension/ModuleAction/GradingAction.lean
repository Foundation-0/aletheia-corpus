module

public import AbcConjecture.Foundations.WittJets.LengthDimension.ConjugateTranslation
public import AbcConjecture.Foundations.WittJets.LengthDimension.ModuleAction.RescaledLength
public import AbcConjecture.Foundations.WittJets.LengthDimension.ModuleAction.Pieces

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary.ModuleAction
open FiniteLengthSystem PP

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)} {c : ℕ}

section Values
variable {s : B → ℕ}

theorem evx_sub_eq_sub (ξ : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) (x x' : BoxMonomials p j s → M.toPP.W) : evalBoxPolynomial ξ (x - x') = evalBoxPolynomial ξ x - evalBoxPolynomial ξ x' := by
  simp only [evalBoxPolynomial, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem eq_of_forall_evx_eq {x x' : BoxMonomials p j s → M.toPP.W} (h : ∀ ξ : WittPolynomials.Pt p B (PrimeFieldClosure₂ p), evalBoxPolynomial ξ x = evalBoxPolynomial ξ x') : x = x' :=
  sub_eq_zero.1 (eq_zero_of_evx_eq_zero fun ξ => by rw [evx_sub_eq_sub, h, sub_self])

theorem evx_comp_defEnd (ξ : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) (f : M.toPP.defEnd) (x : BoxMonomials p j s → M.toPP.W) :
    evalBoxPolynomial ξ (fun I => f.1 (x I)) = f.1 (evalBoxPolynomial ξ x) := by
  simp only [evalBoxPolynomial, map_sum, map_smul]

theorem evx_mem_of_forall_mem {S : M.Sub Unit} {x : BoxMonomials p j s → M.toPP.W} (h : ∀ I, (fun _ : Unit => x I) ∈ S.1)
    (ξ : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) : (fun _ : Unit => evalBoxPolynomial ξ x) ∈ S.1 := by
  have sum := S.1.sum_mem (t := Finset.univ) fun I _ =>
    S.1.smul_mem (WittPolynomials.ev (PrimeFieldClosure₂ p) (blockDepth₂ j) ξ (MvPolynomial.monomial I.1 1)) (h I)
  exact Set.mem_of_eq_of_mem (funext fun _ => by simp only [evalBoxPolynomial, Finset.sum_apply, Pi.smul_apply]) sum

theorem coeff_mem_sub {ι : Type} (G : Grd M ι) {H : Set ι} {x : BoxMonomials p j s → M.toPP.W}
    (h : ∀ ξ : WittPolynomials.Pt p B (PrimeFieldClosure₂ p), (fun _ : Unit => evalBoxPolynomial ξ x) ∈ (G.sub H).1) (I : BoxMonomials p j s) :
    (fun _ : Unit => x I) ∈ (G.sub H).1 :=
  (mem_sub G).2 (congrFun (eq_of_forall_evx_eq fun ξ => (evx_comp_defEnd ξ (G.pr H) x).trans ((mem_sub G).1 (h ξ))) I)
end Values

section Degree
variable (w : Window M j c) {s : B → ℕ}

theorem actEnd_degreeProj_apply (d : B → ℕ) (x : BoxMonomials p j s → M.toPP.W) (I : BoxMonomials p j s) : actEnd (w.dg s d) x I =
    (w.G.pr {h | ∀ β, h β * p ^ j β + s β = d β + WittPolynomials.tw p I.1 β}).1 (x I) := by
  classical
  rw [actEnd_apply, Finset.sum_eq_single I (fun I' _ hI => ?_) fun h => absurd (Finset.mem_univ I) h]
  · rw [Window.dg, Matrix.diagonal_apply_eq]
  · rw [Window.dg, Matrix.diagonal_apply_ne _ hI.symm]
    rfl

def degOf (I : BoxMonomials p j s) (h : B → ℕ) : B → ℕ := fun β => h β * p ^ j β + s β - WittPolynomials.tw p I.1 β

theorem actEnd_dg_apply_eq_proj_fiber (d : B → ℕ) (x : BoxMonomials p j s → M.toPP.W) (I : BoxMonomials p j s) :
    actEnd (w.dg s d) x I = (w.G.pr {h | degOf I h = d}).1 (x I) := by
  have same : {h : B → ℕ | ∀ β, h β * p ^ j β + s β = d β + WittPolynomials.tw p I.1 β} = {h | degOf I h = d} := by
    ext h
    simp only [Set.mem_ofPred_eq, degOf, funext_iff]
    exact forall_congr' fun β => by have := I.2 β; omega
  rw [actEnd_degreeProj_apply, same]

omit [Fintype B] [Fact p.Prime] in
theorem le_degOf (I : BoxMonomials p j s) (h : B → ℕ) (β : B) :
    h β * p ^ j β ≤ degOf I h β ∧ degOf I h β ≤ h β * p ^ j β + s β := by
  have := I.2 β
  simp only [degOf]
  omega

variable {A : M.Sub (BoxMonomials p j s)} {r : ℝ} (Z : Sheet A r)

theorem exists_grd (hA : ∀ d, A.mapMat (w.dg s d) ≤ A) :
    ∃ G : Grd Z.N (B → ℕ), ∀ d y, Z.rep ((G.π d).1 y) = actEnd (w.dg s d) (Z.rep y) := by
  classical
  choose g hg using fun d => Z.op (w.dg s d) (hA d)
  let D : Finset (B → ℕ) := Finset.image₂ degOf (Finset.univ : Finset (BoxMonomials p j s)) w.G.π.support
  have off : ∀ d, g d ≠ 0 → d ∈ D := fun d => Not.imp_symm fun hd => Z.end_ext fun y => funext fun I => by
    have zero : w.G.pr {h | degOf I h = d} = 0 := proj_eq_zero_of_notMem w.G fun h hh (e : degOf I h = d) =>
      hd (e ▸ Finset.mem_image₂_of_mem (Finset.mem_univ I) hh)
    rw [hg, actEnd_dg_apply_eq_proj_fiber, zero]
    exact (congrFun Z.rep.map_zero I).symm
  have mul : ∀ d d' y I, Z.rep ((g d * g d').1 y) I =
      (w.G.pr ({h | degOf I h = d} ∩ {h | degOf I h = d'})).1 (Z.rep y I) := fun d d' y I => by
    rw [← proj_proj_eq_proj_inter, ← actEnd_dg_apply_eq_proj_fiber, ← actEnd_dg_apply_eq_proj_fiber, ← hg, ← hg]
    rfl
  refine ⟨⟨Finsupp.onFinset D g off, fun d => Z.end_ext fun y => funext fun I => ?_,
    fun d d' hd => Z.end_ext fun y => funext fun I => ?_, Z.end_ext fun y => funext fun I => ?_⟩, hg⟩
  · rw [Finsupp.onFinset_apply, mul, Set.inter_self, hg, actEnd_dg_apply_eq_proj_fiber]
  · have empty : {h | degOf I h = d} ∩ {h | degOf I h = d'} = ∅ :=
      Set.eq_empty_of_forall_notMem fun h hh => hd (hh.1.symm.trans hh.2)
    rw [Finsupp.onFinset_apply, Finsupp.onFinset_apply, mul, empty, proj_empty₂]
    exact (congrFun Z.rep.map_zero I).symm
  · have total := sum_proj_fiber_eq_one w.G (degOf I) (D := D) fun h hh => Finset.mem_image₂_of_mem (Finset.mem_univ I) hh
    rw [Finsupp.onFinset_sum _ fun _ => rfl, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum,
      Finset.sum_apply]
    simp only [hg, actEnd_dg_apply_eq_proj_fiber]
    rw [← LinearMap.sum_apply, ← AddSubmonoidClass.coe_finsetSum, total]
    rfl
end Degree

variable {w : Window M j c} {s : B → ℕ} (C : Conj w s) {r : ℝ} (Z : Sheet C.𝕄 r)

structure IsInduced (a : GAct Z.N j) : Prop where
  grd : ∀ d y, Z.rep ((a.G.π d).1 y) = actEnd (w.dg _ d) (Z.rep y)
  val : ∀ (ξ ε : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) y,
    evalBoxPolynomial ξ (Z.rep ((pv a.T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evalBoxPolynomial (ξ + ε) (Z.rep y))

theorem exists_coeff : ∃ T : WittPolynomials.Mon (blockDepth₂ j) →₀ Z.N.toPP.defEnd,
    (∀ J y, Z.rep ((T J).1 y) = actEnd (C.τ J) (Z.rep y)) ∧ ∀ (ξ ε : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) y,
      evalBoxPolynomial ξ (Z.rep ((pv T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evalBoxPolynomial (ξ + ε) (Z.rep y)) := by
  choose g hg using fun J => Z.op (C.τ J) (C.stab J)
  have off : ∀ J, g J ≠ 0 → J ∈ C.τ.support := fun J => Not.imp_symm fun hJ => Z.end_ext fun y => by
    rw [hg, Finsupp.notMem_support_iff.1 hJ]
    exact funext fun I => by simp [actEnd_apply]
  refine ⟨Finsupp.onFinset _ g off, hg, fun ξ ε y => ?_⟩
  rw [← C.val _ (Z.rep_mem y), pv, WittPolynomials.val, Finsupp.onFinset_sum _ fun _ => smul_zero _,
    AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum, Finsupp.sum]
  refine congrArg _ (Finset.sum_congr rfl fun J _ => ?_)
  rw [← hg, ← map_smul]
  rfl

theorem exists_induced : ∃ a : GAct Z.N j, IsInduced C Z a := by
  obtain ⟨G, hG⟩ := exists_grd w Z C.graded
  obtain ⟨T, hT, val⟩ := exists_coeff C Z
  refine ⟨⟨G, T, ⟨Z.end_ext fun y => (hT 0 y).trans (C.zero _ (Z.rep_mem y)), fun ε ε' => ?_⟩, fun J d => ?_⟩,
    hG, val⟩
  · refine Z.end_ext fun y => eq_of_forall_evx_eq fun ξ => (val ξ _ y).trans (Eq.symm ?_)
    have cocycle : (w.U ξ)⁻¹ * w.U (ξ + ε) * ((w.U (ξ + ε))⁻¹ * w.U (ξ + ε + ε')) =
        (w.U ξ)⁻¹ * w.U (ξ + ε + ε') := by group
    refine (val ξ ε ((pv T ε').1 y)).trans ?_
    rw [val, ← add_assoc, ← cocycle]
    rfl
  · refine Z.end_ext fun y => ((hT J _).trans ?_).trans (hG _ _).symm
    rw [hG, hT]
    exact C.hom _ (Z.rep_mem y) J d

end AbcFoundations.WittJets.AutomorphicFormDictionary.ModuleAction
