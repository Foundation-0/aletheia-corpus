module

public import AbcConjecture.Foundations.WittJets.LengthDimension.VolumesLatticePoints
import AbcConjecture.Foundations.WittJets.LengthDimension.TranslationCoefficients.Coefficients

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary
open FiniteLengthSystem PP

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)} {c : ℕ}

def BoxMonomials (p : ℕ) (j s : B → ℕ) : Type := {I : WittPolynomials.Mon (blockDepth₂ j) // ∀ β, WittPolynomials.tw p I β ≤ s β}
instance (j s : B → ℕ) : Fintype (BoxMonomials p j s) := (finite_tw p (Fact.out : p.Prime).pos j s).fintype
def evalBoxPolynomial {s : B → ℕ} (ξ : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) (x : BoxMonomials p j s → M.toPP.W) : M.toPP.W :=
  ∑ I, WittPolynomials.ev (PrimeFieldClosure₂ p) (blockDepth₂ j) ξ (MvPolynomial.monomial I.1 1) • x I
theorem eq_zero_of_val {V : Type} [AddCommGroup V] [Module (PrimeFieldClosure₂ p) V] (x : WittPolynomials.Mon (blockDepth₂ j) →₀ V)
    (h : ∀ ξ : WittPolynomials.Pt p B (PrimeFieldClosure₂ p), (x.sum fun I v => WittPolynomials.ev (PrimeFieldClosure₂ p) (blockDepth₂ j) ξ (MvPolynomial.monomial I 1) • v) = 0) :
    x = 0 := TranslationCoeffs.eq_of_vectorEval_eq (p := p) fun ξ => (h ξ).trans (map_zero _).symm
theorem coeff_mem_span {V : Type} [AddCommGroup V] [Module (PrimeFieldClosure₂ p) V] (x : WittPolynomials.Mon (blockDepth₂ j) →₀ V) (J : WittPolynomials.Mon (blockDepth₂ j)) :
    x J ∈ Submodule.span (PrimeFieldClosure₂ p) (Set.range fun ξ : WittPolynomials.Pt p B (PrimeFieldClosure₂ p) =>
      x.sum fun I v => WittPolynomials.ev (PrimeFieldClosure₂ p) (blockDepth₂ j) ξ (MvPolynomial.monomial I 1) • v) :=
  TranslationCoeffs.coeff_mem (p := p) LinearMap.id (fun ξ => Submodule.subset_span (Set.mem_range_self ξ)) J
private def ext {s : B → ℕ} (x : BoxMonomials p j s → M.toPP.W) : WittPolynomials.Mon (blockDepth₂ j) →₀ M.toPP.W := ∑ I, Finsupp.single I.1 (x I)
private theorem vl_ext_eq_evx {s : B → ℕ} (ξ : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) (x : BoxMonomials p j s → M.toPP.W) : TranslationCoeffs.vl ξ (ext x) = evalBoxPolynomial ξ x := by
  simp only [ext, evalBoxPolynomial, map_sum, TranslationCoeffs.vectorPolyValue_single]
private theorem ext_apply {s : B → ℕ} (x : BoxMonomials p j s → M.toPP.W) (I : BoxMonomials p j s) : ext x I.1 = x I := by
  rw [ext, Finsupp.finsetSum_apply, Finset.sum_eq_single I, Finsupp.single_eq_same]
  · exact fun I' _ hI' => Finsupp.single_eq_of_ne fun e => hI' (Subtype.ext e.symm)
  · exact fun h => absurd (Finset.mem_univ I) h
private theorem ext_apply_of_not {s : B → ℕ} (x : BoxMonomials p j s → M.toPP.W) {I : WittPolynomials.Mon (blockDepth₂ j)}
    (hI : ¬ ∀ β, WittPolynomials.tw p I β ≤ s β) : ext x I = 0 := by
  rw [ext, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun I' _ => Finsupp.single_eq_of_ne fun e => hI (e ▸ I'.2)
theorem eq_zero_of_evx_eq_zero {s : B → ℕ} {x : BoxMonomials p j s → M.toPP.W} (h : ∀ ξ : WittPolynomials.Pt p B (PrimeFieldClosure₂ p), evalBoxPolynomial ξ x = 0) : x = 0 := by
  have h0 : ext x = 0 := eq_zero_of_val _ fun ξ => (vl_ext_eq_evx ξ x).trans (h ξ)
  funext I
  rw [← ext_apply x I, h0]
  rfl
open Classical in
def Window.dg (w : Window M j c) (s d : B → ℕ) : Matrix (BoxMonomials p j s) (BoxMonomials p j s) M.toPP.defEnd :=
  Matrix.diagonal fun I => w.G.pr {h | ∀ β, h β * p ^ j β + s β = d β + WittPolynomials.tw p I.1 β}

structure Conj (w : Window M j c) (s : B → ℕ) where
  𝕄 : M.Sub (BoxMonomials p j fun β => s β + c * p ^ j β)
  τ : WittPolynomials.Mon (blockDepth₂ j) →₀ Matrix (BoxMonomials p j fun β => s β + c * p ^ j β) (BoxMonomials p j fun β => s β + c * p ^ j β) M.toPP.defEnd
  base : ∀ x, (∀ I, ¬ (∀ β, WittPolynomials.tw p I.1 β ≤ s β) → x I = 0) → x ∈ 𝕄.1
  stab : ∀ J, 𝕄.mapMat (τ J) ≤ 𝕄
  zero : ∀ x ∈ 𝕄.1, actEnd (τ 0) x = x
  val : ∀ x ∈ 𝕄.1, ∀ ξ ε : WittPolynomials.Pt p B (PrimeFieldClosure₂ p),
    evalBoxPolynomial ξ (τ.sum fun J t => WittPolynomials.ev (PrimeFieldClosure₂ p) (blockDepth₂ j) ε (MvPolynomial.monomial J 1) • actEnd t x) =
      ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evalBoxPolynomial (ξ + ε) x)
  graded : ∀ d, 𝕄.mapMat (w.dg _ d) ≤ 𝕄
  hom : ∀ x ∈ 𝕄.1, ∀ J d, actEnd (τ J) (actEnd (w.dg _ d) x) = actEnd (w.dg _ (d + WittPolynomials.tw p J)) (actEnd (τ J) x)

section Proof
open TranslationCoeffs
variable (w : Window M j c) {b : B → ℕ}

private theorem act_diagonal {_ : DecidableEq (BoxMonomials p j b)} (f : BoxMonomials p j b → M.toPP.defEnd) (x : BoxMonomials p j b → M.toPP.W)
    (I : BoxMonomials p j b) : actEnd (Matrix.diagonal f) x I = (f I).1 (x I) := by
  rw [actEnd_apply, Finset.sum_eq_single I (fun I' _ h => by simp [Matrix.diagonal_apply_ne' _ h]) (by simp),
    Matrix.diagonal_apply_eq]
private theorem actEnd_dg_apply (d : B → ℕ) (x : BoxMonomials p j b → M.toPP.W) (I : BoxMonomials p j b) : actEnd (w.dg b d) x I =
    (w.G.pr {h | ∀ β, h β * p ^ j β + b β = d β + WittPolynomials.tw p I.1 β}).1 (x I) := by
  rw [Window.dg, act_diagonal]

private def ap (x : BoxMonomials p j b → M.toPP.W) :
    Matrix (BoxMonomials p j b) (BoxMonomials p j b) M.toPP.defEnd →ₗ[PrimeFieldClosure₂ p] (BoxMonomials p j b → M.toPP.W) where
  toFun t := actEnd t x
  map_add' t t' := by
    funext I
    simp [actEnd_apply, Finset.sum_add_distrib]
  map_smul' r t := by
    funext I
    simp [actEnd_apply, Finset.smul_sum]

variable (b) in
open Classical in
private def tau : WittPolynomials.Mon (blockDepth₂ j) →₀ Matrix (BoxMonomials p j b) (BoxMonomials p j b) M.toPP.defEnd :=
  Finsupp.onFinset (Finset.univ.biUnion fun I : BoxMonomials p j b => (col w I.1).support)
    (fun J => Matrix.of fun I' I => col w I.1 J I'.1) fun J h => by
      by_contra hJ
      refine h (Matrix.ext fun I' I => ?_)
      have : col w I.1 J = 0 := by
        by_contra hne
        exact hJ (Finset.mem_biUnion.2 ⟨I, Finset.mem_univ I, Finsupp.mem_support_iff.2 hne⟩)
      rw [Matrix.of_apply, this]
      rfl
private theorem tau_apply (J : WittPolynomials.Mon (blockDepth₂ j)) (I' I : BoxMonomials p j b) : tau w b J I' I = col w I.1 J I'.1 := rfl

private def tt (ε : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) : Module.End (PrimeFieldClosure₂ p) (BoxMonomials p j b → M.toPP.W) := actEnd (vl ε (tau w b))

private theorem tt_eq_sum (ε : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) (x : BoxMonomials p j b → M.toPP.W) : tt w ε x =
    (tau w b).sum fun J t => WittPolynomials.ev (PrimeFieldClosure₂ p) (blockDepth₂ j) ε (MvPolynomial.monomial J 1) • actEnd t x := by
  change ap x (vl ε (tau w b)) = _
  rw [vectorEval_apply, map_finsuppSum]
  simp only [map_smul]
  rfl

private def atv (v : M.toPP.W) : M.toPP.defEnd →ₗ[PrimeFieldClosure₂ p] M.toPP.W :=
  LinearMap.applyₗ v ∘ₗ M.toPP.defEnd.val.toLinearMap

private def full (ε : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) (y : BoxMonomials p j b → M.toPP.W) : WittPolynomials.Mon (blockDepth₂ j) →₀ M.toPP.W :=
  ∑ I, Finsupp.mapRange (atv (y I)) (map_zero _) (vl ε (col w I.1))

private theorem full_apply (ε : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) (y : BoxMonomials p j b → M.toPP.W) (I' : WittPolynomials.Mon (blockDepth₂ j)) :
    full w ε y I' = ∑ I, (vl ε (col w I.1) I').1 (y I) := by
  rw [full, Finsupp.finsetSum_apply]
  rfl

private theorem value_full_eq_inv_mul_translate (ξ ε : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) (y : BoxMonomials p j b → M.toPP.W) :
    vl ξ (full w ε y) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evalBoxPolynomial (ξ + ε) y) := by
  simp only [full, evalBoxPolynomial, map_sum, ← map_vectorEval, value_value_column, map_smul]
  rfl

private theorem tt_apply (ε : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) (y : BoxMonomials p j b → M.toPP.W) (I' : BoxMonomials p j b) :
    tt w ε y I' = full w ε y I'.1 := by
  rw [full_apply, tt, actEnd_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  have e : Matrix.entryLinearMap (PrimeFieldClosure₂ p) M.toPP.defEnd I' I (vl ε (tau w b)) =
      Finsupp.lapply (R := PrimeFieldClosure₂ p) I'.1 (vl ε (col w I.1)) := by
    rw [map_vectorEval, map_vectorEval]
    exact congrArg (vl ε) (Finsupp.ext fun J => tau_apply w J I' I)
  exact congrArg (fun a : M.toPP.defEnd => a.1 (y I)) e

private theorem tt_eq {ε : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)} {y z : BoxMonomials p j b → M.toPP.W}
    (h : ∀ ξ, evalBoxPolynomial ξ z = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evalBoxPolynomial (ξ + ε) y)) : tt w ε y = z := by
  have e : full w ε y = ext z := eq_of_vectorEval_eq (p := p) fun ξ => by rw [value_full_eq_inv_mul_translate, vl_ext_eq_evx, h]
  funext I'
  rw [tt_apply, e, ext_apply]

private theorem tt_zero (y : BoxMonomials p j b → M.toPP.W) : tt w 0 y = y :=
  tt_eq w fun ξ => by rw [add_zero, inv_mul_cancel]; rfl

private theorem act_tau_zero (y : BoxMonomials p j b → M.toPP.W) : actEnd (tau w b 0) y = y := by
  rw [← vectorEval_zero (p := p) (K := PrimeFieldClosure₂ p) (tau w b)]
  exact tt_zero w y

private theorem evalXi_add (ξ : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) (x y : BoxMonomials p j b → M.toPP.W) : evalBoxPolynomial ξ (x + y) = evalBoxPolynomial ξ x + evalBoxPolynomial ξ y := by
  simp only [evalBoxPolynomial, Pi.add_apply, smul_add, Finset.sum_add_distrib]
private theorem evalXi_smul (ξ : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) (r : PrimeFieldClosure₂ p) (x : BoxMonomials p j b → M.toPP.W) :
    evalBoxPolynomial ξ (r • x) = r • evalBoxPolynomial ξ x := by
  simp only [evalBoxPolynomial, Pi.smul_apply, Finset.smul_sum, smul_comm r]

variable (b) in
private def boxFittingPolynomials : Submodule (PrimeFieldClosure₂ p) (BoxMonomials p j b → M.toPP.W) where
  carrier := {y | ∀ ξ ε, evalBoxPolynomial ξ (tt w ε y) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (evalBoxPolynomial (ξ + ε) y)}
  add_mem' hx hy ξ ε := by rw [map_add, evalXi_add, evalXi_add, map_add, hx, hy]
  zero_mem' ξ ε := by simp [evalBoxPolynomial]
  smul_mem' r x hx ξ ε := by rw [map_smul, evalXi_smul, evalXi_smul, map_smul, hx]

private theorem tt_tt {y : BoxMonomials p j b → M.toPP.W} (hy : y ∈ boxFittingPolynomials w b) (ε ε' : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) :
    tt w ε' (tt w ε y) = tt w (ε' + ε) y := by
  refine tt_eq w fun ξ => ?_
  rw [hy, hy, add_assoc, ← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul, mul_assoc,
    mul_inv_cancel_left]

private theorem conjTranslation_mem_fit {y : BoxMonomials p j b → M.toPP.W} (hy : y ∈ boxFittingPolynomials w b) (ε : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) :
    tt w ε y ∈ boxFittingPolynomials w b := fun ξ ε' => by
  rw [tt_tt w hy, hy, hy, add_assoc, ← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul, mul_assoc,
    mul_inv_cancel_left]

private theorem tau_mem {N : Submodule (PrimeFieldClosure₂ p) (BoxMonomials p j b → M.toPP.W)} {y : BoxMonomials p j b → M.toPP.W}
    (h : ∀ ε, tt w ε y ∈ N) (J : WittPolynomials.Mon (blockDepth₂ j)) : actEnd (tau w b J) y ∈ N := coeff_mem (p := p) (ap y) h J

private theorem tt_mem {N : Submodule (PrimeFieldClosure₂ p) (BoxMonomials p j b → M.toPP.W)} {y : BoxMonomials p j b → M.toPP.W}
    (h : ∀ J, actEnd (tau w b J) y ∈ N) (ε : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) : tt w ε y ∈ N := map_vectorEval_mem (ap y) h ε

private theorem mem_boxFittingPolynomials {s : B → ℕ} (hb : ∀ β, s β + c * p ^ j β ≤ b β) {y : BoxMonomials p j b → M.toPP.W}
    (hy : ∀ I, ¬ (∀ β, WittPolynomials.tw p I.1 β ≤ s β) → y I = 0) : y ∈ boxFittingPolynomials w b := fun ξ ε => by
  rw [← value_full_eq_inv_mul_translate, ← vl_ext_eq_evx]
  congr 1
  ext I'
  by_cases hI' : ∀ β, WittPolynomials.tw p I' β ≤ b β
  · exact (ext_apply _ ⟨I', hI'⟩).trans (tt_apply w ε y ⟨I', hI'⟩)
  rw [ext_apply_of_not _ hI', full_apply]
  refine (Finset.sum_eq_zero fun I _ => ?_).symm
  by_cases hI : ∀ β, WittPolynomials.tw p I.1 β ≤ s β
  · obtain ⟨β, hβ⟩ := not_forall.1 hI'
    have hlt : WittPolynomials.tw p I.1 β + c * p ^ j β < WittPolynomials.tw p I' β := by have := hI β; have := hb β; omega
    have h0 : vl ε (col w I.1) I' = 0 :=
      map_vectorEval_mem (N := ⊥) (Finsupp.lapply (R := PrimeFieldClosure₂ p) I') (fun J => col_eq_zero w hlt J) ε
    rw [h0]
    rfl
  · rw [hy I hI, map_zero]

open Classical in
private theorem degree_shift_tau (J : WittPolynomials.Mon (blockDepth₂ j)) (d : B → ℕ) (x : BoxMonomials p j b → M.toPP.W) :
    actEnd (w.dg b d) (actEnd (tau w b J) x) = actEnd (tau w b J) fun I =>
      (w.G.pr {h | ∀ β, h β * p ^ j β + WittPolynomials.tw p J β + b β = d β + WittPolynomials.tw p I.1 β}).1 (x I) := by
  funext I'
  rw [actEnd_dg_apply, actEnd_apply, actEnd_apply, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← MulMemClass.coe_mul, ← MulMemClass.coe_mul, tau_apply]
  refine congrArg (fun a : M.toPP.defEnd => a.1 (x I)) (mul_proj_eq_proj_mul w.G fun h' h hne => forall_congr' fun β => ?_).symm
  have := col_hom w hne β
  omega

open Classical in
private def small (M : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)) (s b : B → ℕ) : M.Sub (BoxMonomials p j b) :=
  Sub.mapMat (Matrix.diagonal fun I : BoxMonomials p j b => if ∀ β, WittPolynomials.tw p I.1 β ≤ s β then 1 else 0) ⊤

private theorem mem_small {s : B → ℕ} {x : BoxMonomials p j b → M.toPP.W} :
    x ∈ (small M s b).1 ↔ ∀ I, ¬ (∀ β, WittPolynomials.tw p I.1 β ≤ s β) → x I = 0 := by
  constructor
  · rintro ⟨y, -, rfl⟩ I hI
    rw [act_diagonal, ite_eq_right hI]
    rfl
  · refine fun h => ⟨x, trivial, funext fun I => ?_⟩
    rw [act_diagonal]
    split_ifs with hI
    · rfl
    · exact (h I hI).symm

variable (b) in
private def orbit (s : B → ℕ) : M.Sub (BoxMonomials p j b) :=
  (tau w b).support.sup fun J => (small M s b).mapMat (tau w b J)

private theorem tau_mem_orbit {s : B → ℕ} {x : BoxMonomials p j b → M.toPP.W} (hx : x ∈ (small M s b).1)
    (J : WittPolynomials.Mon (blockDepth₂ j)) : actEnd (tau w b J) x ∈ (orbit w b s).1 := by
  by_cases hJ : J ∈ (tau w b).support
  · exact Finset.le_sup (f := fun J => (small M s b).mapMat (tau w b J)) hJ ⟨x, hx, rfl⟩
  · change ap x (tau w b J) ∈ _
    rw [Finsupp.notMem_support_iff.1 hJ, map_zero]
    exact zero_mem _

private theorem orbit_le {s : B → ℕ} {N : Submodule (PrimeFieldClosure₂ p) (BoxMonomials p j b → M.toPP.W)}
    (h : ∀ x ∈ (small M s b).1, ∀ J, actEnd (tau w b J) x ∈ N) : (orbit w b s).1 ≤ N := by
  refine Finset.sup_induction (p := fun A : M.Sub (BoxMonomials p j b) => A.1 ≤ N) bot_le
    (fun _ hA _ hA' => sup_le hA hA') fun J _ => ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx J
end Proof

theorem exists_conj (w : Window M j c) (s : B → ℕ) : Nonempty (Conj w s) := by
  have hfit : ∀ x ∈ (small M s fun β => s β + c * p ^ j β).1, x ∈ boxFittingPolynomials w _ := fun x hx =>
    mem_boxFittingPolynomials w (fun _ => le_rfl) (mem_small.1 hx)
  refine ⟨⟨orbit w _ s, tau w _, fun x hx => ?_, fun J => ?_, fun x _ => act_tau_zero w x, fun x hx ξ ε => ?_,
    fun d => ?_, fun x _ J d => ?_⟩⟩
  · rw [← act_tau_zero w x]
    exact tau_mem_orbit w (mem_small.2 hx) 0
  · refine Submodule.map_le_iff_le_comap.2 (orbit_le w fun x hx => tau_mem w fun ε => ?_)
    refine tau_mem w (fun ε' => ?_) J
    rw [tt_tt w (hfit x hx)]
    exact tt_mem w (tau_mem_orbit w hx) _
  · rw [← tt_eq_sum]
    exact orbit_le w (fun x hx => tau_mem w (conjTranslation_mem_fit w (hfit x hx))) hx ξ ε
  · refine Submodule.map_le_iff_le_comap.2 (orbit_le w fun x hx J => ?_)
    rw [Submodule.mem_comap, degree_shift_tau]
    exact tau_mem_orbit w (mem_small.2 fun I hI => by rw [mem_small.1 hx I hI, map_zero]) J
  · rw [degree_shift_tau]
    congr 1
    funext I
    rw [actEnd_dg_apply]
    congr 3
    ext h
    refine forall_congr' fun β => ?_
    rw [Pi.add_apply]
    omega

end AbcFoundations.WittJets.AutomorphicFormDictionary
