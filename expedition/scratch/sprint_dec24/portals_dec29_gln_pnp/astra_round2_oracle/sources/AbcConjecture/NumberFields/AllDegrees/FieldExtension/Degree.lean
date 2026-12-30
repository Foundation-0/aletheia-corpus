import AbcConjecture.NumberFields.AllDegrees.ScalarExtension
import AbcConjecture.Foundations.Places.Volume.Elements
import AbcConjecture.Foundations.Places.DegreeExistence.InvariantDegree.Elements

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations NumberField Module UniformInequality

namespace DegreeOverProof

section TwistedKernelSorting
variable {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] {ι κ n : Type} [DecidableEq n]

theorem act_amplify [Fintype ι] [Fintype n] (t : Matrix κ ι ℤ) (y : ι × n → W) :
    act W (intCastMatrix₂ R (amplify n t)) y = fun p => act W (intCastMatrix₂ R t) (fun i => y (i, p.2)) p.1 := by
  funext p
  rw [act_apply, act_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun c _ hc => by simp [intCastMatrix₂, amplify, Ne.symm hc]) (by simp)]
  simp [intCastMatrix₂, amplify]

theorem amplify_selection (f : κ → ι) : amplify n (sel ℤ f) = sel ℤ (Prod.map f id : κ × n → ι × n) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [amplify, sel, Matrix.of_apply, Prod.map_apply, id, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : i = f k <;> simp [h₁, h₂, eq_comm]

theorem amplify_permMatrix (e : ι ≃ κ) : amplify n (bijectionMatrix ℤ e) = bijectionMatrix ℤ (e.prodCongr (Equiv.refl n)) := by
  funext ⟨k, a⟩ ⟨i, c⟩
  simp only [amplify, bijectionMatrix, Matrix.of_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
  by_cases h₁ : a = c <;> by_cases h₂ : e i = k <;> simp_all [eq_comm]
end TwistedKernelSorting

section Regular
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) {ι κ : Type}

theorem regular_castMatrix (t : Matrix κ ι ℤ) : regular b (intCastMatrix₂ 𝔽 t) = intCastMatrix₂ ℚ (amplify n t) := by
  funext k i
  have h : ((t k.1 i.1 : ℤ) : 𝔽) = algebraMap ℚ 𝔽 (t k.1 i.1) := by simp
  simp only [regular, intCastMatrix₂, Matrix.of_apply, Matrix.map_apply, amplify]
  rw [h, AlgHom.commutes, Matrix.algebraMap_matrix_apply]
  by_cases hk : k.2 = i.2 <;> simp [hk]

theorem castMatrix_selection (R : Type) [CommRing R] (f : κ → ι) : intCastMatrix₂ R (sel ℤ f) = sel R f := selectionMatrix_map₄ (Int.castRingHom R) f

theorem castMatrix_permMatrix (R : Type) [CommRing R] (e : ι ≃ κ) : intCastMatrix₂ R (bijectionMatrix ℤ e) = bijectionMatrix R e := by
  funext k i; simp [intCastMatrix₂, bijectionMatrix, apply_ite (Int.cast : ℤ → R)]

theorem regular_selection (f : κ → ι) : regular b (sel 𝔽 f) = sel ℚ (Prod.map f id : κ × n → ι × n) := by
  rw [← castMatrix_selection, regular_castMatrix, amplify_selection, castMatrix_selection]

theorem regular_permMatrix (e : ι ≃ κ) : regular b (bijectionMatrix 𝔽 e) = bijectionMatrix ℚ (e.prodCongr (Equiv.refl n)) := by
  rw [← castMatrix_permMatrix, regular_castMatrix, amplify_permMatrix, castMatrix_permMatrix]
end Regular

section Stable
variable {A : Arith} {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {N : FiniteLengthSystem.{0} 𝔽} (st : IsStablePart b A.M N) {ι κ : Type} [Fintype ι] [Fintype κ]
include st

theorem stableEmbed_map_castMatrix₂ (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (intCastMatrix₂ 𝔽 t)) = Arith.img (amplify n t) (st.e ι S) := by
  rw [st.map, regular_castMatrix]

theorem stableEmbed_map_permMatrix (e : ι ≃ κ) (S : N.Sub ι) :
    st.e κ (S.map (bijectionMatrix 𝔽 e)) = Arith.perm (e.prodCongr (Equiv.refl n)) (st.e ι S) := by
  rw [st.map, regular_permMatrix]

theorem e_oplus (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.oplus S') =
      Arith.perm (Equiv.sumProdDistrib ι κ n).symm (Arith.subDirectSum (st.e ι S) (st.e κ S')) := by
  have h : (S.oplus S' : N.Sub (ι ⊕ κ)) = S.comap (sel 𝔽 Sum.inl) ⊓ S'.comap (sel 𝔽 Sum.inr) :=
    PP.Sub.ext_mem fun x => by
      simp only [PP.Sub.mem_oplus, PP.Sub.mem_inf, PP.Sub.mem_comap, act_sel_apply_eq_comp]; rfl
  rw [h, map_inf, st.comap, st.comap, regular_selection, regular_selection]
  refine PP.Sub.ext_mem fun x => ?_
  simp only [PP.Sub.mem_inf, PP.Sub.mem_comap, act_sel_apply_eq_comp, IntegerMatrixVolume.mem_perm, PP.Sub.mem_oplus]
  rfl

theorem stableEmbed_comap_inclRight (S : N.Sub (ι ⊕ κ)) :
    st.e κ (S.comap (intCastMatrix₂ 𝔽 (inrMatrix ι κ))) = Arith.flat (Arith.perm (Equiv.sumProdDistrib ι κ n) (st.e (ι ⊕ κ) S)) := by
  rw [st.comap, regular_castMatrix]
  refine PP.Sub.ext_mem fun y => ?_
  simp only [PP.Sub.mem_comap, act_amplify, IntegerMatrixVolume.act_inclRight, IntegerMatrixVolume.mem_perm]
  refine Iff.of_eq (congrArg (fun z => z ∈ (st.e (ι ⊕ κ) S).1) ?_)
  funext p
  rcases p with ⟨i | k, c⟩ <;> rfl

theorem stableEmbed_map_projLeft (S : N.Sub (ι ⊕ κ)) :
    st.e ι (S.map (intCastMatrix₂ 𝔽 (fstProjMatrix ι κ))) = Arith.sharp (Arith.perm (Equiv.sumProdDistrib ι κ n) (st.e (ι ⊕ κ) S)) := by
  rw [st.map, regular_castMatrix]
  refine PP.Sub.ext_mem fun y => ?_
  rw [PP.Sub.mem_map, PP.Sub.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun q => x ((Equiv.sumProdDistrib ι κ n).symm q), IntegerMatrixVolume.mem_perm.2 (by simpa using hx), ?_⟩
    funext ⟨i, c⟩
    simp [act_amplify, IntegerMatrixVolume.act_projLeft]
  · rintro ⟨x, hx, rfl⟩
    rw [IntegerMatrixVolume.mem_perm] at hx
    refine ⟨_, hx, ?_⟩
    funext ⟨i, c⟩
    simp [act_amplify, IntegerMatrixVolume.act_projLeft]
end Stable

theorem torsion_projLeft_perm {A : Arith} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]
    (X : A.M.Sub ((ι ⊕ κ) × n)) :
    A.tau (fstProjMatrix (ι × n) (κ × n)) (Arith.perm (Equiv.sumProdDistrib ι κ n) X) = A.tau (amplify n (fstProjMatrix ι κ)) X := by
  have h : (amplify n (fstProjMatrix ι κ)).submatrix (Equiv.refl (ι × n)).symm (Equiv.sumProdDistrib ι κ n).symm =
      fstProjMatrix (ι × n) (κ × n) := by
    funext ⟨i, a⟩ q
    rcases q with ⟨i', c⟩ | ⟨k, c⟩
    · by_cases h₁ : a = c <;> by_cases h₂ : i' = i <;> simp_all [amplify, fstProjMatrix, eq_comm]
    · simp [amplify, fstProjMatrix]
  rw [← h]
  exact InvariantDegree.tau_perm _ _ _ _

section Numbers
variable {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]

theorem supNorm_amplify [Nonempty n] (g : Matrix κ ι ℤ) : supNorm (amplify n g) = supNorm g := by
  refine le_antisymm (Finset.sup_le fun p _ => ?_) (Finset.sup_le fun p _ => ?_)
  · simp only [amplify, Matrix.of_apply]
    split_ifs
    · exact Finset.le_sup (f := fun p : κ × ι => (g p.1 p.2).natAbs) (Finset.mem_univ (p.1.1, p.2.1))
    · simp
  · obtain ⟨c⟩ := ‹Nonempty n›
    refine Finset.le_sup_of_le (f := fun p : (κ × n) × (ι × n) => (amplify n g p.1 p.2).natAbs)
      (Finset.mem_univ ((p.1, c), (p.2, c))) ?_
    simp [amplify]

omit [Fintype κ] in
theorem mulVec_amplify (g : Matrix κ ι ℤ) (v : ι × n → ℤ) (k : κ) (a : n) :
    (amplify n g).mulVec v (k, a) = g.mulVec (fun i => v (i, a)) k := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, amplify, ite_mul]

omit [Fintype κ] in
theorem amplify_injective {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    Function.Injective (amplify n g).mulVec := by
  intro v w h
  funext ⟨i, a⟩
  have h' : g.mulVec (fun i => v (i, a)) = g.mulVec (fun i => w (i, a)) := funext fun k => by
    rw [← mulVec_amplify, ← mulVec_amplify, h]
  exact congrFun (hg h') i

theorem sumLogRowSupport_amplify (g : Matrix κ ι ℤ) : sumLogRowSupport (amplify n g) = Fintype.card n * sumLogRowSupport g := by
  classical
  have hc : ∀ k a, (Finset.univ.filter fun q : ι × n => amplify n g (k, a) q ≠ 0).card =
      (Finset.univ.filter fun i => g k i ≠ 0).card := by
    intro k a
    refine Finset.card_nbij' Prod.fst (fun i => (i, a)) ?_ ?_ ?_ ?_
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [amplify]
    · intro i h
      simp_all [amplify]
    · rintro ⟨i, c⟩ h
      by_cases hc : a = c <;> simp_all [amplify]
    · intro i _
      rfl
  unfold sumLogRowSupport
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end Numbers

section Built
variable {A : Arith} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : ArithOver A 𝔽} (built : IsBuiltOn (ω := ω) B) {ι κ : Type} [Fintype ι] [Fintype κ]
include built

theorem tau_amplify (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.tau (amplify (Fin (finrank ℚ 𝔽)) t) (built.st.e ι S) = finrank ℚ 𝔽 * B.tau t S := by
  simp only [Arith.tau, Arith.tauAt_eq, ← built.tau, ENNReal.toReal_mul, ENNReal.toReal_natCast, ArithOver.tau,
    ← tsum_mul_left]
  congr 1
  funext ℓ
  ring

theorem extendedTorsion_ne_top (d : Degree A) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) (hS : B.Word S) : B.extendedTorsion t S ≠ ∞ := by
  have h := d.summable (amplify (Fin (finrank ℚ 𝔽)) t) (built.st.e ι S) (built.word ι S hS)
  have hd : (finrank ℚ 𝔽 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  have e : A.eTotalTorsion (amplify (Fin (finrank ℚ 𝔽)) t) (built.st.e ι S) = finrank ℚ 𝔽 * B.extendedTorsion t S := by
    simp only [Arith.eTotalTorsion, ← built.tau, ArithOver.extendedTorsion, ← ENNReal.tsum_mul_left]
    congr 1
    funext ℓ
    ring
  intro htop
  rw [e, htop, ENNReal.mul_top hd] at h
  exact h rfl
end Built

section Integral
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {n : Type} [Fintype n] [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽))
  {ι κ : Type} [Fintype ι]

def regularInt (g : Matrix κ ι (𝓞 𝔽)) : Matrix (κ × n) (ι × n) ℤ :=
  Matrix.of fun k i => Algebra.leftMulMatrix ω (g k.1 i.1) k.2 i.2

omit [Fintype ι] [DecidableEq n] in
theorem repr_coe {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (z : 𝓞 𝔽) (a : n) :
    b.repr (z : 𝔽) a = ω.repr z a := by
  have h : (z : 𝔽) = ∑ j, (ω.repr z j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr z]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [h, b.repr_sum_self]

omit [Fintype ι] in
theorem regular_toField {b : Basis n ℚ 𝔽} (hb : ∀ j, b j = ω j) (g : Matrix κ ι (𝓞 𝔽)) :
    regular b (toField g) = intCastMatrix₂ ℚ (regularInt ω g) := by
  funext k i
  simp only [regular, toField, intCastMatrix₂, regularInt, Matrix.of_apply, Matrix.map_apply]
  rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb,
    show algebraMap (𝓞 𝔽) 𝔽 (g k.1 i.1) * ((ω i.2 : 𝓞 𝔽) : 𝔽) = ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽) by simp,
    repr_coe ω hb]

omit [NumberField 𝔽] in
theorem mulVec_regularInt (g : Matrix κ ι (𝓞 𝔽)) (v : ι × n → ℤ) (k : κ) (a : n) :
    (regularInt ω g).mulVec v (k, a) = ω.repr (g.mulVec (fun i => ∑ c, v (i, c) • ω c) k) a := by
  have hv : ∀ i, ⇑(ω.repr (∑ c, v (i, c) • ω c)) = fun c => v (i, c) := fun i => ω.repr_sum_self _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (Algebra.leftMulMatrix_mulVec_repr ω (g k i) (∑ c, v (i, c) • ω c)) a
  rw [hv] at h
  rw [← h]
  simp [Matrix.mulVec, dotProduct, regularInt]

omit [NumberField 𝔽] in
theorem regularInt_injective {g : Matrix κ ι (𝓞 𝔽)} (hg : Function.Injective g.mulVec) :
    Function.Injective (regularInt ω g).mulVec := by
  intro v w h
  have hu : (fun i => ∑ c, v (i, c) • ω c) = fun i => ∑ c, w (i, c) • ω c := by
    apply hg
    funext k
    apply ω.repr.injective
    ext a
    rw [← mulVec_regularInt, ← mulVec_regularInt, h]
  funext ⟨i, c⟩
  have := congrArg (fun x => ω.repr x c) (congrFun hu i)
  simpa only [ω.repr_sum_self] using this
end Integral

section Bounds

theorem sumLogRowSupport_le {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) :
    sumLogRowSupport g ≤ Fintype.card κ * Real.log (1 + Fintype.card ι) := by
  classical
  unfold sumLogRowSupport
  calc _ ≤ ∑ _k : κ, Real.log (1 + Fintype.card ι) := Finset.sum_le_sum fun k _ =>
        Real.log_le_log (by positivity) (by gcongr; exact_mod_cast Finset.card_le_univ _)
    _ = _ := by simp

theorem zero_le_logHouse₃ {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (x : 𝓞 𝔽) : 0 ≤ lh x :=
  Real.log_nonneg (le_max_left _ _)

theorem logRootDisc_nonneg' (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : 0 ≤ logRootDisc 𝔽 := by
  have h : (1 : ℝ) ≤ |(discr 𝔽 : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero 𝔽)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (good : IsGoodBasis 𝔽 ω)
  {ι κ : Type} [Fintype ι] [Fintype κ]
include good

omit [Fintype ι] [Fintype κ] in
theorem abs_regularInt_le (g : Matrix κ ι (𝓞 𝔽)) (k : κ × Fin (finrank ℚ 𝔽)) (i : ι × Fin (finrank ℚ 𝔽)) :
    |(regularInt ω g k i : ℝ)| ≤ basisLoss 𝔽 ^ 2 * Real.exp (logRootDisc 𝔽) * Real.exp (lh (g k.1 i.1)) := by
  simp only [regularInt, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul]
  refine (good.repr_le _ _).trans ?_
  have h1 : house ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽) ≤ house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) * house ((ω i.2 : 𝓞 𝔽) : 𝔽) := by
    push_cast
    exact house_mul_le _ _
  have h2 := good.house_le i.2
  have h3 : house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) ≤ Real.exp (lh (g k.1 i.1)) := by
    rw [lh, Real.exp_log (by positivity)]
    exact le_max_right _ _
  have hB : 0 ≤ basisLoss 𝔽 := (Real.exp_pos _).le
  calc basisLoss 𝔽 * house ((g k.1 i.1 * ω i.2 : 𝓞 𝔽) : 𝔽)
      ≤ basisLoss 𝔽 * (house ((g k.1 i.1 : 𝓞 𝔽) : 𝔽) * house ((ω i.2 : 𝓞 𝔽) : 𝔽)) :=
        mul_le_mul_of_nonneg_left h1 hB
    _ ≤ basisLoss 𝔽 * (Real.exp (lh (g k.1 i.1)) * (basisLoss 𝔽 * Real.exp (logRootDisc 𝔽))) := by
        gcongr
        exact house_nonneg _
    _ = _ := by ring

theorem log_supNorm_le [Nonempty ι] [Nonempty κ] (g : Matrix κ ι (𝓞 𝔽)) (c : ℝ) (hc : ∀ k i, lh (g k i) ≤ c) :
    Real.log (supNorm (regularInt ω g)) ≤ c + 8 * (1 + Real.log (finrank ℚ 𝔽)) ^ 2 + logRootDisc 𝔽 := by
  have hD : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hc0 : 0 ≤ c := (zero_le_logHouse₃ _).trans (hc (Classical.arbitrary κ) (Classical.arbitrary ι))
  have hb : 0 ≤ c + 8 * (1 + Real.log (finrank ℚ 𝔽)) ^ 2 + logRootDisc 𝔽 := by
    have := logRootDisc_nonneg' 𝔽
    positivity
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun p : (κ × Fin (finrank ℚ 𝔽)) × (ι × Fin (finrank ℚ 𝔽)) => (regularInt ω g p.1 p.2).natAbs)
  rw [supNorm, hp]
  rcases Nat.eq_zero_or_pos (regularInt ω g p.1 p.2).natAbs with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact hb
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hpos), Nat.cast_natAbs, Int.cast_abs]
  refine (abs_regularInt_le good g p.1 p.2).trans ?_
  rw [basisLoss, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [hc p.1.1 p.2.1])
end Bounds

section Main
variable {A : Arith} (d : Degree A) {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  {B : ArithOver A 𝔽} (good : IsGoodBasis 𝔽 ω) (built : IsBuiltOn (ω := ω) B)

theorem finrank_pos' : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽))

include built in
theorem e_map_toField {ι : Type} [Fintype ι] (g : Matrix ι ι (𝓞 𝔽)) (S : B.M.Sub ι) :
    built.st.e ι (S.map (toField g)) = Arith.img (regularInt ω g) (built.st.e ι S) := by
  rw [built.st.map, regular_toField ω built.b_eq]

include d good built in
theorem img_over_le {ι : Type} [Fintype ι] (g : Matrix ι ι (𝓞 𝔽)) (S : B.M.Sub ι) (c : ℝ) (hS : B.Word S)
    (hg : Function.Injective g.mulVec) (hc : ∀ k i, lh (g k i) ≤ c) :
    d.deg (built.st.e ι S) / finrank ℚ 𝔽 - Fintype.card ι * (c + fieldLoss 𝔽 + Real.log (1 + Fintype.card ι)) ≤
      d.deg (built.st.e ι (S.map (toField g))) / finrank ℚ 𝔽 := by
  have hD := finrank_pos' (𝔽 := 𝔽)
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h : (S.map (toField g) : B.M.Sub ι) = S := PP.Sub.ext_mem fun x => by
      rw [Subsingleton.elim x 0]
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    simp [h]
  set X := built.st.e ι S
  set D : ℝ := (finrank ℚ 𝔽 : ℝ)
  set m : ℝ := (Fintype.card ι : ℝ)
  set s : ℝ := (1 + Real.log (finrank ℚ 𝔽)) ^ 2
  have hX := built.word ι S hS
  have h := d.img (regularInt ω g) X hX (regularInt_injective ω hg)
  rw [← e_map_toField built] at h
  have htau := InvariantDegree.tau_nonneg (regularInt ω g) hX
  have hlg : FiniteLengthSystem.lg X ≤ m * D := by
    refine (FiniteLengthSystem.length_strictMono.monotone le_top).trans_eq ?_
    rw [FiniteLengthSystem.length_top_eq, A.mass, Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have hlog0 : 0 ≤ Real.log (supNorm (regularInt ω g)) := Real.log_natCast_nonneg _
  have hlog := log_supNorm_le good g c hc
  have hmg := sumLogRowSupport_le (regularInt ω g)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hmg
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (Module.finrank_pos (R := ℚ) (M := 𝔽))
  have hsplit : Real.log (1 + m * D) ≤ Real.log (1 + m) + Real.log D := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hs : Real.log D ≤ s := by nlinarith [sq_nonneg (Real.log D + 1 / 2)]
  have hprod : FiniteLengthSystem.lg X * Real.log (supNorm (regularInt ω g)) ≤
      m * D * (c + 8 * s + logRootDisc 𝔽) :=
    mul_le_mul hlg hlog hlog0 (by positivity)
  have hmD : 0 ≤ m * D := by positivity
  have hmg' : sumLogRowSupport (regularInt ω g) ≤ m * D * (Real.log (1 + m) + s) := by
    have h2 : Real.log (1 + m) + Real.log D ≤ Real.log (1 + m) + s := by linarith
    exact hmg.trans (mul_le_mul_of_nonneg_left (hsplit.trans h2) hmD)
  rw [div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
  unfold fieldLoss
  nlinarith

include d good built in
def degreeOver : DegreeOver d B where
  deg S := d.deg (built.st.e _ S) / finrank ℚ 𝔽
  summable t S hS := extendedTorsion_ne_top built d t S hS
  nonpos S hS := div_nonpos_of_nonpos_of_nonneg (d.nonpos _ (built.word _ S hS)) (Nat.cast_nonneg _)
  oplus S S' hS hS' := by
    rw [e_oplus built.st, d.reindex _ _ (Arith.word_osum_of_word (built.word _ S hS) (built.word _ S' hS')),
      d.oplus _ _ (built.word _ S hS) (built.word _ S' hS'), add_div]
  reindex e S hS := by
    rw [stableEmbed_map_permMatrix built.st, d.reindex _ _ (built.word _ S hS)]
  act g := fun S hS => by
    rw [built.act, d.act _ _ (built.word _ S hS)]
  img g S hS hg := by
    have hD := finrank_pos' (𝔽 := 𝔽)
    have : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
    have h := d.img (amplify (Fin (finrank ℚ 𝔽)) g) (built.st.e _ S) (built.word _ S hS) (amplify_injective hg)
    rw [← stableEmbed_map_castMatrix₂ built.st, supNorm_amplify, sumLogRowSupport_amplify, tau_amplify built, built.st.lg, Fintype.card_fin] at h
    rw [div_add' _ _ _ hD.ne', div_sub' hD.ne', div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
    linarith
  cut S hS := by
    have hD := finrank_pos' (𝔽 := 𝔽)
    have hX := built.word _ S hS
    have h := d.cut _ (Arith.word_map (bijectionMatrix ℚ (Equiv.sumProdDistrib _ _ (Fin (finrank ℚ 𝔽)))) hX)
    rw [d.reindex _ _ hX, torsion_projLeft_perm, tau_amplify built, ← stableEmbed_comap_inclRight built.st, ← stableEmbed_map_projLeft built.st] at h
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul] at h ⊢
    rw [← add_div, div_add' _ _ _ hD.ne', div_sub' hD.ne', div_le_div_iff_of_pos_right hD]
    linarith
  img_over g S c hS hg hc := img_over_le d good built g S c hS hg hc
  deg_ext U hU := by
    rw [built.e_ext, IntegerMatrixVolume.deg_pi d _ _ fun _ => hU]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [(finrank_pos' (𝔽 := 𝔽)).ne']
end Main

end DegreeOverProof

theorem degreeOverOf : DegreeOverOf := fun _A d _𝔽 _ _ _ω _B good built =>
  ⟨DegreeOverProof.degreeOver d good built⟩

end AbcNumberFields.DegreeFree
