/- Reading edition
Relates eigenspaces of rational matrices fixing a maximal torus to the adjoint action,
shows integral weights act on eigenvectors, proves nonarchimedean integrality bounds, and
assembles the main p-adic statement.
-/

import Mathlib
import P.PureShimura.F.FrobeniusWeightHypothesisStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hasTranslationInvariantSize
open Matrix Datum2
open Top (TriBits)
open Transfer4 (RulePiece)
open LatticeModel (isAdmissibleTorusPoint isFixedTorusConjugate)


theorem linearIndependent_complexify {n : ℕ} {ι : Type} (v : ι → Vec2 n ℚ) (hWitness : LinearIndependent ℚ v) :
    LinearIndependent ℂ (fun i => fun k => ((v i k : ℚ) : ℂ)) := by
  rw [linearIndependent_iff'] at hWitness ⊢
  intro s g hg i hi
  by_contra hNonzero
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ ℂ, φ (g i) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hNonzero ((Module.forall_dual_apply_eq_zero_iff ℚ (g i)).1 h)
  refine hφ (hWitness s (fun j => φ (g j)) ?_ i hi)
  funext k
  have hk := congrFun hg k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
  have h2 := congrArg φ hk
  rw [map_sum, map_zero] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (g j), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem sum_eigenspace_finrank_le {n : ℕ} (A : SquareMatrix n ℂ) (S : Finset ℂ) :
    ∑ b ∈ S, Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) b) ≤ n := by
  classical
  have hind : iSupIndep fun b : S => Module.End.eigenspace (Matrix.toLin' A) (b : ℂ) :=
    (Module.End.eigenspaces_iSupIndep (Matrix.toLin' A)).comp Subtype.val_injective
  have hinj := hind.dfinsupp_lsum_injective
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun] at hle
  have e : Module.finrank ℂ (Π₀ b : S, (Module.End.eigenspace (Matrix.toLin' A) (b : ℂ))) =
      ∑ b : S, Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) (b : ℂ)) :=
    Module.finrank_directSum ℂ fun b : S => (Module.End.eigenspace (Matrix.toLin' A) (b : ℂ))
  rw [e, Finset.sum_coe_sort S (fun b => Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) b))] at hle
  exact hle

theorem exists_eigenvector_of_root2 {n : ℕ} (δ : SquareMatrix n ℚ) {b : ℂ} (hb : b ∈ (minpoly ℚ δ).rootSet ℂ) :
    ∃ z : Vec2 n ℂ, z ≠ 0 ∧ δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = b • z := by
  have hMinpolyRoot : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).IsRoot b := by
    rw [Polynomial.mem_rootSet] at hb
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hb.2
  obtain ⟨q, hq⟩ := Matrix.minpoly_dvd_charpoly δ
  have hc : (δ.map (Rat.castHom ℂ)).charpoly.IsRoot b := by
    rw [Matrix.charpoly_map, hq, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul]
    rw [show algebraMap ℚ ℂ = Rat.castHom ℂ from rfl] at hMinpolyRoot
    rw [hMinpolyRoot.eq_zero, zero_mul]
  rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hc
  obtain ⟨z, hZNeZero5, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hc
  refine ⟨z, hZNeZero5, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at hz
  have hs : (Matrix.scalar (Fin n) b) *ᵥ z = b • z := by
    ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  rw [hs] at hz
  exact hz.symm

theorem root_of_eigenvector {n : ℕ} (δ : SquareMatrix n ℚ) {b : ℂ} {z : Vec2 n ℂ} (hZNeZero5 : z ≠ 0)
    (hz : δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = b • z) : b ∈ (minpoly ℚ δ).rootSet ℂ := by
  have hPowEigen : ∀ k : ℕ, (δ.map (Rat.cast : ℚ → ℂ)) ^ k *ᵥ z = b ^ k • z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hz, smul_smul, pow_succ]
  have hAevalEigen : ∀ P : Polynomial ℚ, (Polynomial.aeval (δ.map (Rat.cast : ℚ → ℂ)) P) *ᵥ z = (Polynomial.aeval b P) • z := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add, map_add, Matrix.add_mulVec, hP, hQ, add_smul]
    | monomial k r =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Matrix.mulVec_mulVec, hPowEigen, Matrix.mulVec_smul]
      rw [show (algebraMap ℚ (SquareMatrix n ℂ)) r = (r : ℂ) • (1 : SquareMatrix n ℂ) by
        rw [Algebra.algebraMap_eq_smul_one]; rw [← Rat.cast_smul_eq_qsmul ℂ]]
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
      simp [mul_comm]
  have hA : Polynomial.aeval (δ.map (Rat.cast : ℚ → ℂ)) (minpoly ℚ δ) = 0 := by
    have := minpoly.aeval ℚ δ
    have h2 := congrArg (Rat.castHom ℂ).mapMatrix this
    rw [map_zero] at h2
    rw [← h2]
    exact (Polynomial.aeval_algHom_apply (AlgHom.mapMatrix (Algebra.ofId ℚ ℂ)) δ (minpoly ℚ δ)).trans rfl
  have := hAevalEigen (minpoly ℚ δ)
  rw [hA, Matrix.zero_mulVec] at this
  have h0 : Polynomial.aeval b (minpoly ℚ δ) = 0 := by
    by_contra h
    exact hZNeZero5 (by simpa [h] using this.symm)
  exact (Polynomial.mem_rootSet).2 ⟨minpoly.ne_zero (Matrix.isIntegral δ), h0⟩

theorem complexMap_mulVec_cast {n : ℕ} (δ : SquareMatrix n ℚ) (v : Vec2 n ℚ) :
    δ.map (Rat.cast : ℚ → ℂ) *ᵥ (fun k => ((v k : ℚ) : ℂ)) = fun k => (((δ *ᵥ v) k : ℚ) : ℂ) := by
  ext k; simp [Matrix.mulVec, dotProduct]

theorem eigenspaces_simple_of_degree_bound {n : ℕ} (δ : SquareMatrix n ℚ) (𝔱 : RationalSubspace n) (h1 : ∀ a ∈ 𝔱, δ *ᵥ a = a) (hsep : (minpoly ℚ δ).Separable)
    (hNLe29 : n ≤ (minpoly ℚ δ).natDegree - 1 + Module.finrank ℚ 𝔱) :
    (∀ b : ℂ, b ≠ 1 → ∀ z z' : Vec2 n ℂ, z ≠ 0 → δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = b • z →
      δ.map (Rat.cast : ℚ → ℂ) *ᵥ z' = b • z' → ∃ c : ℂ, z' = c • z) ∧
    (∀ z : Vec2 n ℂ, δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = z →
      z ∈ Submodule.span ℂ ((fun a : Vec2 n ℚ => fun k => ((a k : ℚ) : ℂ)) '' (𝔱 : Set (Vec2 n ℚ)))) := by
  classical
  set A := δ.map (Rat.cast : ℚ → ℂ) with hA
  set E : ℂ → Submodule ℂ (Vec2 n ℂ) := fun b => Module.End.eigenspace (Matrix.toLin' A) b with hE
  have hEigenspaceIff : ∀ b z, z ∈ E b ↔ A *ᵥ z = b • z := fun b z => by
    simp [E, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  set R := ((minpoly ℚ δ).rootSet ℂ).toFinset with hRAux
  have hR : R.card = (minpoly ℚ δ).natDegree := by
    rw [Set.toFinset_card]; exact Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  have hpos : ∀ b ∈ R, 1 ≤ Module.finrank ℂ (E b) := fun b hb => by
    obtain ⟨z, hZNeZero5, hz⟩ := exists_eigenvector_of_root2 δ (Set.mem_toFinset.1 hb)
    exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨z, (hEigenspaceIff b z).2 hz⟩, by simpa using hZNeZero5⟩
  have hCardLeSumRank : ∀ s ⊆ R, s.card ≤ ∑ b ∈ s, Module.finrank ℂ (E b) := fun s hs => by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun b hb => hpos b (hs hb)
  set w := fun i : Fin (Module.finrank ℚ 𝔱) => fun k => ((((Module.finBasis ℚ 𝔱 i : 𝔱) : Vec2 n ℚ) k : ℚ) : ℂ) with hw
  have hwi : LinearIndependent ℂ w :=
    linearIndependent_complexify _ ((Module.finBasis ℚ 𝔱).linearIndependent.map' 𝔱.subtype (Submodule.ker_subtype 𝔱))
  set spanC := Submodule.span ℂ (Set.range w) with hSpanDef
  have hSp : Module.finrank ℂ spanC = Module.finrank ℚ 𝔱 := by rw [finrank_span_eq_card hwi, Fintype.card_fin]
  have hSpanLe5 : spanC ≤ E 1 := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, hEigenspaceIff, one_smul, hw]
    simp only
    rw [complexMap_mulVec_cast, h1 _ (Module.finBasis ℚ 𝔱 i).2])
  have hRankSumLe : Module.finrank ℂ (E 1) + ∑ b ∈ R.erase 1, Module.finrank ℂ (E b) ≤ n := by
    have := sum_eigenspace_finrank_le A (insert 1 (R.erase 1))
    rw [Finset.sum_insert (Finset.notMem_erase 1 R)] at this
    exact this
  have hcard : (minpoly ℚ δ).natDegree - 1 ≤ (R.erase 1).card := by
    have := Finset.pred_card_le_card_erase (s := R) (a := 1); omega
  have hEraseOne := hCardLeSumRank (R.erase 1) (Finset.erase_subset 1 R)
  have hFinrankLe5 : Module.finrank ℚ 𝔱 ≤ Module.finrank ℂ (E 1) := hSp ▸ Submodule.finrank_mono hSpanLe5
  constructor
  · intro b hb z z' hZNeZero5 hz hz'
    have hbMemErase : b ∈ R.erase 1 := Finset.mem_erase.2 ⟨hb, Set.mem_toFinset.2 (root_of_eigenvector δ hZNeZero5 hz)⟩
    have hRankLeOne : Module.finrank ℂ (E b) ≤ 1 := by
      by_contra hlt
      have h2 : 2 ≤ Module.finrank ℂ (E b) := by omega
      have h3 := hCardLeSumRank ((R.erase 1).erase b) ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      have h4 := Finset.add_sum_erase (R.erase 1) (fun c => Module.finrank ℂ (E c)) hbMemErase
      have h5 := Finset.card_erase_add_one hbMemErase
      omega
    have hRankEqOne : Module.finrank ℂ (E b) = 1 := le_antisymm hRankLeOne (hpos b (Finset.mem_of_mem_erase hbMemErase))
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨z, (hEigenspaceIff b z).2 hz⟩ : E b) (by simpa using hZNeZero5)).1 hRankEqOne
      ⟨z', (hEigenspaceIff b z').2 hz'⟩
    refine ⟨c, ?_⟩
    have := congrArg Subtype.val hc
    simpa using this.symm
  · intro z hz
    have hRankOneLe : Module.finrank ℂ (E 1) ≤ Module.finrank ℚ 𝔱 := by omega
    have heq : spanC = E 1 := Submodule.eq_of_le_of_finrank_le hSpanLe5 (by rw [hSp]; exact hRankOneLe)
    have hMemE4 : z ∈ E 1 := (hEigenspaceIff 1 z).2 (by rw [one_smul]; exact hz)
    rw [← heq] at hMemE4
    refine Submodule.span_mono ?_ hMemE4
    rintro _ ⟨i, rfl⟩
    exact ⟨_, (Module.finBasis ℚ 𝔱 i).2, rfl⟩

theorem ad_linear {n : ℕ} (L : LieLattice2 n) (R : Type) [CommRing R] (x y : Vec2 n R) (r : R) :
    ad L R (x + y) = ad L R x + ad L R y ∧ ad L R (r • x) = r • ad L R x := by
  constructor
  · simp only [ad, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · simp only [ad, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem ad_cast_mulVec3 {n : ℕ} (L : LieLattice2 n) (b a : Vec2 n ℚ) :
    ad L ℝ (countable_algebraicClosure_rat b) *ᵥ countable_algebraicClosure_rat a = countable_algebraicClosure_rat (ad L ℚ b *ᵥ a) := by
  ext i
  simp only [countable_algebraicClosure_rat, ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Finset.sum_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]

theorem ad_kills_torus_real {D : Datum2} {𝔱 : RationalSubspace D.n} {x : Vec2 D.n ℝ} (hm : isAdmissibleTorusPoint D 𝔱 x) {z : Vec2 D.n ℝ} (hz : z ∈ project2 𝔱) :
    ad D.L ℝ x *ᵥ z = 0 := by
  have hx := hm.1.2.2
  have base : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℝ (countable_algebraicClosure_rat b) *ᵥ countable_algebraicClosure_rat a = 0 := fun a ha b hb => by
    rw [ad_cast_mulVec3, (hm.2 a).1 ha b hb]; ext; simp [countable_algebraicClosure_rat]
  have hAdKill2 : ∀ a ∈ 𝔱, ∀ y ∈ project2 𝔱, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat a = 0 := fun a ha y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨b, hb, rfl⟩ := hy; exact base a ha b hb
    | zero => simp [ad]
    | add y y' _ _ h h' => rw [(ad_linear D.L ℝ y y' 1).1, Matrix.add_mulVec, h, h', add_zero]
    | smul r y _ h => rw [(ad_linear D.L ℝ y y r).2, Matrix.smul_mulVec, h, smul_zero]
  have hAdXKill : ∀ a ∈ 𝔱, ad D.L ℝ x *ᵥ countable_algebraicClosure_rat a = 0 := fun a ha => hAdKill2 a ha x hx
  clear hm
  induction hz using Submodule.span_induction with
  | mem y hy => obtain ⟨a, ha, rfl⟩ := hy; exact hAdXKill a ha
  | zero => simp
  | add y y' _ _ h h' => rw [Matrix.mulVec_add, h, h', add_zero]
  | smul r y _ h => rw [Matrix.mulVec_smul, h, smul_zero]

theorem sd_eq_zero_of_admissible {D : Datum2} {𝔱 : RationalSubspace D.n} {x : Vec2 D.n ℝ} (hm : isAdmissibleTorusPoint D 𝔱 x) : D.sd x = 0 := by
  have hx := hm.1
  have hle : D.partner x ≤ 𝔱 := sInf_le ⟨hx.2.1, hx.2.2⟩
  have hrs : project2 (D.partner x) ≤ project2 𝔱 := Submodule.span_mono (Set.image_mono hle)
  have hMemPeriod : x ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hx.1
  have hbot : project2 (D.partner x) ⊓ D.pp x = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨hMemE4, hz2⟩
    obtain ⟨w, rfl⟩ := hz2
    have h0 : ad D.L ℝ x *ᵥ (ad D.L ℝ x *ᵥ w) = 0 := ad_kills_torus_real hm (hrs hMemE4)
    have e : (ad D.L ℝ x).mulVecLin w = -((ad D.L ℝ x) *ᵥ (ad D.L ℝ x *ᵥ (ad D.L ℝ x *ᵥ w))) := by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_two, ← pow_succ, hMemPeriod.1,
        Matrix.neg_mulVec, neg_neg]
    rw [Submodule.mem_bot, e, h0, Matrix.mulVec_zero, neg_zero]
  unfold Datum2.sd Datum2.hFinMod
  rw [hbot, finrank_bot, Nat.zero_div]

theorem translate_fixes_of_fixes_torus {D : Datum2} {𝔱 : RationalSubspace D.n} {x : Vec2 D.n ℝ} (hm : isAdmissibleTorusPoint D 𝔱 x) {δ : SquareMatrix D.n ℚ} (hδ : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    normProduct.translateWitt δ x = x := by
  have hx := hm.1.2.2
  show δ.map (Rat.cast : ℚ → ℝ) *ᵥ x = x
  clear hm
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    have e : δ.map (Rat.cast : ℚ → ℝ) *ᵥ countable_algebraicClosure_rat a = countable_algebraicClosure_rat (δ *ᵥ a) := by ext i; simp [countable_algebraicClosure_rat, Matrix.mulVec, dotProduct]
    rw [e, hδ a ha]
  | zero => simp
  | add y y' _ _ h h' => rw [Matrix.mulVec_add, h, h']
  | smul r y _ h => rw [Matrix.mulVec_smul, h]


theorem nonarch_le_one_of_integral {ν : AbsoluteValue ℂ ℝ} (add7 : IsNonarchimedean ν) {b : ℂ} (hb : IsIntegral ℤ b) : ν b ≤ 1 := by
  by_contra h
  have h1 : 1 < ν b := not_le.1 h
  have hz : ∀ c : ℤ, ν c ≤ 1 := fun c => add7.apply_intCast_le_one (by simp) (map_one ν) (fun a => map_neg_eq_map ν a)
  obtain ⟨P, hm, hP⟩ := hb
  have hn : 0 < P.natDegree := by
    by_contra h0
    have hPDegZero : P.natDegree = 0 := by omega
    have hc := hm.coeff_natDegree
    rw [hPDegZero] at hc
    have hP1 : P = 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hPDegZero, hc, map_one]
    rw [hP1] at hP
    simp at hP
  have e : (P.aeval b) = 0 := by simpa [Polynomial.aeval_def] using hP
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at e
  have e2 : b ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, P.coeff i • b ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact e
  obtain ⟨i, hi, hle⟩ := add7.finset_image_add_of_nonempty (Finset.nonempty_range_iff.2 hn.ne')
    (g := fun i => P.coeff i • b ^ i)
  have hi' : i < P.natDegree := Finset.mem_range.1 hi
  have h3 : ν (P.coeff i • b ^ i) ≤ ν b ^ i := by
    rw [zsmul_eq_mul, map_mul, map_pow]
    calc ν (P.coeff i : ℂ) * ν b ^ i ≤ 1 * ν b ^ i := by gcongr; exact hz _
      _ = ν b ^ i := one_mul _
  have h4 : ν b ^ i < ν b ^ P.natDegree := pow_lt_pow_right₀ h1 hi'
  have h5 := congrArg ν e2
  rw [map_neg_eq_map, map_pow] at h5
  linarith

theorem valuation_nat_coprime_eq_one {p : ℕ} (v : RulePiece p) {m : ℕ} (hm : ¬ p ∣ m) : v.ν m = 1 := by
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd v.hp.1).2 hm
  have hg := Nat.gcd_eq_gcd_ab p m
  rw [hcop] at hg
  have e : (1 : ℂ) = (p : ℂ) * (Nat.gcdA p m : ℂ) + (m : ℂ) * (Nat.gcdB p m : ℂ) := by exact_mod_cast hg
  have hz : ∀ c : ℤ, v.ν c ≤ 1 := fun c =>
    v.add7.apply_intCast_le_one (by simp) (map_one v.ν) (fun a => map_neg_eq_map v.ν a)
  have hmVal : v.ν m ≤ 1 := by exact_mod_cast hz m
  have hp1 : v.ν p < 1 := by
    rw [v.hp.2]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.hp.1.one_lt)
  have h1 := v.add7 ((p : ℂ) * (Nat.gcdA p m : ℂ)) ((m : ℂ) * (Nat.gcdB p m : ℂ))
  rw [← e, map_one, map_mul, map_mul] at h1
  have ha := hz (Nat.gcdA p m)
  have hb := hz (Nat.gcdB p m)
  refine le_antisymm hmVal ?_
  rcases le_max_iff.1 h1 with h | h
  · exfalso
    have : v.ν p * v.ν (Nat.gcdA p m) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (v.ν.nonneg _) ha) hp1
    linarith
  · by_contra hlt
    have : v.ν m * v.ν (Nat.gcdB p m) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (v.ν.nonneg _) hb) (not_le.1 hlt)
    linarith

theorem exists_denominator_integral3 {z : ℂ} (hz : IsIntegral ℚ z) : ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : ℂ) * z) := by
  obtain ⟨y, hy0, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hz.isAlgebraic).exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, ?_⟩
  rw [zsmul_eq_mul] at hy
  rcases Int.natAbs_eq y with h | h
  · rw [h] at hy; simpa using hy
  · rw [h] at hy
    have := hy.neg
    simpa using this


open Transfer4 (queryKey)

theorem fixes_field_of_one {p : ℕ} {v : RulePiece p} {k : TriBits} (h : One v k) : ∀ a ∈ k, v.σ a = a := by
  intro a ha
  have hle : ∀ ε : ℝ, 0 < ε → v.ν (v.σ a - a) < ε := by
    intro ε hε
    obtain ⟨q, hq⟩ := h.2 a ha ε hε
    have e1 : v.σ a - a = v.σ (a - q) + -(a - q) := by rw [map_sub, map_ratCast]; ring
    rw [e1]
    calc v.ν (v.σ (a - q) + -(a - q)) ≤ max (v.ν (v.σ (a - q))) (v.ν (-(a - q))) := v.add7 _ _
      _ < ε := by rw [(v.fr _).1, map_neg_eq_map, max_self]; exact hq
  have h0 : v.ν (v.σ a - a) = 0 := by
    by_contra hNonzero
    exact lt_irrefl _ (hle _ (lt_of_le_of_ne (v.ν.nonneg _) (Ne.symm hNonzero)))
  exact sub_eq_zero.1 (v.ν.eq_zero.1 h0)

theorem den_mul_eq_one3 (r : ℚ) {d : ℕ} (h : r.den ∣ d) : ((d : ℚ) * r).den = 1 := by
  obtain ⟨t, rfl⟩ := h
  have e : ((r.den * t : ℕ) : ℚ) * r = ((t * r.num : ℤ) : ℚ) := by
    push_cast; rw [← Rat.mul_den_eq_num]; ring
  rw [e]; exact Rat.den_intCast _

theorem complexify_mulVec4 {n : ℕ} (A : SquareMatrix n ℝ) (v : Vec2 n ℝ) :
    A.map (fun r : ℝ => (r : ℂ)) *ᵥ permutationTags v = permutationTags (A *ᵥ v) := by
  ext i; simp [permutationTags, Matrix.mulVec, dotProduct]

theorem ad_complexify2 {n : ℕ} (L : LieLattice2 n) (x : Vec2 n ℝ) :
    ad L ℂ (permutationTags x) = (ad L ℝ x).map (fun r : ℝ => (r : ℂ)) := by
  ext i j; simp [ad, permutationTags, Matrix.sum_apply]

theorem ad_ratCast3 {n : ℕ} (L : LieLattice2 n) (a : Vec2 n ℚ) :
    ad L ℝ (countable_algebraicClosure_rat a) = (ad L ℚ a).map (Rat.cast : ℚ → ℝ) := by
  ext i j; simp [ad, countable_algebraicClosure_rat, Matrix.sum_apply]

theorem complexMap_eq_comp {n : ℕ} (δ : SquareMatrix n ℚ) :
    normProduct.ratMatrixToComplex δ = (δ.map (Rat.cast : ℚ → ℝ)).map (fun r : ℝ => (r : ℂ)) := by
  ext i j; simp [normProduct.ratMatrixToComplex]

theorem castInt_mulVec2 {n : ℕ} (B : SquareMatrix n ℤ) (v : Vec2 n ℤ) : queryKey B *ᵥ matrixCentralizer v = matrixCentralizer (B *ᵥ v) := by
  ext i; simp [queryKey, matrixCentralizer, Matrix.mulVec, dotProduct]

theorem commute_ad_of_equivariant {D : Datum2} {𝔱 : RationalSubspace D.n} {x : Vec2 D.n ℝ} (hm : isAdmissibleTorusPoint D 𝔱 x) {δ : SquareMatrix D.n ℚ}
    (hH : ∀ a, δ * ad D.L ℚ a = ad D.L ℚ (δ *ᵥ a) * δ) (hδ : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    δ.map (Rat.cast : ℚ → ℝ) * ad D.L ℝ x = ad D.L ℝ x * δ.map (Rat.cast : ℚ → ℝ) := by
  have hx := hm.1.2.2
  clear hm
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    have h2 := congrArg (Rat.castHom ℝ).mapMatrix (hH a)
    rw [map_mul, map_mul, hδ a ha] at h2
    rw [ad_ratCast3]; exact h2
  | zero => simp [ad]
  | add y y' _ _ h h' => rw [(ad_linear D.L ℝ y y' 1).1, Matrix.mul_add, Matrix.add_mul, h, h']
  | smul r y _ h => rw [(ad_linear D.L ℝ y y r).2, Matrix.mul_smul, Matrix.smul_mul, h]

theorem exists_integer_weights {D : Datum2} {𝔱 : RationalSubspace D.n} {x : Vec2 D.n ℝ} (hm : isAdmissibleTorusPoint D 𝔱 x) {δ₀ : SquareMatrix D.n ℚ} (hs : SeparatedByPoints D 𝔱 δ₀) :
    ∃ wt : ℂ → ℤ, ∀ z b, normProduct.ratMatrixToComplex δ₀ *ᵥ z = b • z → ad D.L ℂ (Complex.I • permutationTags x) *ᵥ z = (wt b : ℂ) • z := by
  classical
  obtain ⟨⟨hDetPos7, -, hfix⟩, -, hsep, hNLe29⟩ := hs
  have hL := eigenspaces_simple_of_degree_bound δ₀ 𝔱 hfix hsep hNLe29
  have hI : ∀ z, ad D.L ℂ (Complex.I • permutationTags x) *ᵥ z = Complex.I • (ad D.L ℂ (permutationTags x) *ᵥ z) := fun z => by
    rw [(ad_linear D.L ℂ (permutationTags x) (permutationTags x) Complex.I).2, Matrix.smul_mulVec]
  have hcomm : normProduct.ratMatrixToComplex δ₀ * ad D.L ℂ (permutationTags x) = ad D.L ℂ (permutationTags x) * normProduct.ratMatrixToComplex δ₀ := by
    have h2 := congrArg Complex.ofRealHom.mapMatrix (commute_ad_of_equivariant hm hDetPos7.1 hfix)
    rw [map_mul, map_mul] at h2
    rw [ad_complexify2, complexMap_eq_comp]; exact h2
  have hAdCube : ad D.L ℂ (permutationTags x) ^ 3 = -ad D.L ℂ (permutationTags x) := by
    have hMemPeriod : x ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hm.1.1
    have h2 := congrArg Complex.ofRealHom.mapMatrix hMemPeriod.1
    rw [map_pow, map_neg] at h2
    rw [ad_complexify2]; exact h2
  have h1 : ∀ z, normProduct.ratMatrixToComplex δ₀ *ᵥ z = z → ad D.L ℂ (permutationTags x) *ᵥ z = 0 := fun z hz => by
    have hLz := hL.2 z hz
    clear hz
    induction hLz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      show ad D.L ℂ (permutationTags x) *ᵥ (fun k => ((a k : ℚ) : ℂ)) = 0
      have e : (fun k => ((a k : ℚ) : ℂ)) = permutationTags (countable_algebraicClosure_rat a) := by ext; simp [permutationTags, countable_algebraicClosure_rat]
      rw [e, ad_complexify2, complexify_mulVec4, ad_kills_torus_real hm (Submodule.subset_span ⟨a, ha, rfl⟩)]
      ext; simp [permutationTags]
    | zero => simp
    | add y y' _ _ h h' => rw [Matrix.mulVec_add, h, h', add_zero]
    | smul r y _ h => rw [Matrix.mulVec_smul, h, smul_zero]
  have key : ∀ b : ℂ, b ≠ 1 → ∀ z : Vec2 D.n ℂ, z ≠ 0 → normProduct.ratMatrixToComplex δ₀ *ᵥ z = b • z →
      ∃ k : ℤ, Complex.I • (ad D.L ℂ (permutationTags x) *ᵥ z) = (k : ℂ) • z := by
    intro b hb z hZNeZero5 hz
    set A := ad D.L ℂ (permutationTags x) with hA
    have hAzEigen : normProduct.ratMatrixToComplex δ₀ *ᵥ (A *ᵥ z) = b • (A *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_smul]
    obtain ⟨l, hl⟩ := hL.1 b hb z (A *ᵥ z) hZNeZero5 hz hAzEigen
    have hCubeExpand : A ^ 3 *ᵥ z = A *ᵥ (A *ᵥ (A *ᵥ z)) := by
      simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h3 : A ^ 3 *ᵥ z = (l * l * l) • z := by
      rw [hCubeExpand, hl, Matrix.mulVec_smul, hl, smul_smul, Matrix.mulVec_smul, hl, smul_smul]
    have hCubeNeg : A ^ 3 *ᵥ z = (-l) • z := by rw [hAdCube, Matrix.neg_mulVec, hl, neg_smul]
    have hLCube : l * l * l = -l := smul_left_injective ℂ hZNeZero5 (h3.symm.trans hCubeNeg)
    have hk : ∃ k : ℤ, Complex.I * l = k := by
      have h4 : l * (l ^ 2 + 1) = 0 := by linear_combination hLCube
      rcases mul_eq_zero.1 h4 with h | h
      · exact ⟨0, by rw [h]; simp⟩
      · have h5 : (Complex.I * l - 1) * (Complex.I * l + 1) = 0 := by
          linear_combination (-1 : ℂ) * h + l ^ 2 * Complex.I_sq
        rcases mul_eq_zero.1 h5 with hNumLt | hNumLt
        · exact ⟨1, by push_cast; linear_combination hNumLt⟩
        · exact ⟨-1, by push_cast; linear_combination hNumLt⟩
    obtain ⟨k, hk⟩ := hk
    exact ⟨k, by rw [hl, smul_smul, hk]⟩
  have hEigenInt : ∀ b : ℂ, ∃ k : ℤ, ∀ z, normProduct.ratMatrixToComplex δ₀ *ᵥ z = b • z →
      Complex.I • (ad D.L ℂ (permutationTags x) *ᵥ z) = (k : ℂ) • z := by
    intro b
    by_cases hb : b = 1
    · refine ⟨0, fun z hz => ?_⟩
      rw [h1 z (by rw [hz, hb, one_smul]), smul_zero]; simp
    · by_cases hex : ∃ z₀ : Vec2 D.n ℂ, z₀ ≠ 0 ∧ normProduct.ratMatrixToComplex δ₀ *ᵥ z₀ = b • z₀
      · obtain ⟨z₀, hz₀, hzZeroSpec⟩ := hex
        obtain ⟨k, hk⟩ := key b hb z₀ hz₀ hzZeroSpec
        refine ⟨k, fun z hz => ?_⟩
        obtain ⟨c, hc⟩ := hL.1 b hb z₀ z hz₀ hzZeroSpec hz
        rw [hc, Matrix.mulVec_smul, smul_comm Complex.I c, hk, smul_comm c]
      · refine ⟨0, fun z hz => ?_⟩
        by_cases hZNeZero5 : z = 0
        · simp [hZNeZero5]
        · exact absurd ⟨z, hZNeZero5, hz⟩ hex
  choose wt hwt using hEigenInt
  exact ⟨wt, fun z b hz => by rw [hI]; exact hwt b z hz⟩

theorem projective_height_identity (D : Datum2) : normProduct.IsBoundedIsogeny D D 1 1 := by
  have h1 : (1 : SquareMatrix D.n ℚ).map (Rat.cast : ℚ → ℝ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
  refine ⟨one_pos, ⟨fun a => by simp, fun y hy => by rw [h1, Matrix.one_mulVec]; exact hy⟩, 1,
    ⟨fun a => by simp, fun y hy => by rw [h1, Matrix.one_mulVec]; exact hy⟩, Matrix.mul_one 1, Matrix.mul_one 1,
    fun i j => ⟨?_, ?_⟩⟩
  · rw [Nat.cast_one, one_mul, Matrix.one_apply]; split_ifs <;> simp
  · rw [Nat.cast_one, one_mul, Matrix.one_apply]; split_ifs <;> simp

theorem main_padic_assembly_holds : MainPadicAssembly := by
  intro hScaleAux hSeparable hScaleBound hFieldAux hFieldBound S hEnv D hRep
  classical
  obtain ⟨g, c, ζ, hζ, hE⟩ := hEnv D hRep
  obtain ⟨c₁, -, hF⟩ := hFieldBound D (S.C D) g hRep
  refine ⟨IntermediateField.adjoin ℚ {ζ}, IntermediateField.adjoin.finiteDimensional hζ.isIntegral,
    fun 𝔱 x δ₀ hm hs => ?_⟩
  obtain ⟨⟨hDetPos7, hDetAux, hfix⟩, -, -, -⟩ := id hs
  have hu : IsUnit δ₀.det := isUnit_iff_ne_zero.2 hDetAux
  have hX : x ∈ D.X := hm.1.1
  have hFixX : normProduct.translateWitt δ₀ x = x := translate_fixes_of_fixes_torus hm hfix
  have hInvAd : ∀ a, δ₀⁻¹ * ad D.L ℚ a = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := fun a => by
    have h := hDetPos7.1 (δ₀⁻¹ *ᵥ a)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] at h
    calc δ₀⁻¹ * ad D.L ℚ a = δ₀⁻¹ * (ad D.L ℚ a * δ₀) * δ₀⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = δ₀⁻¹ * (δ₀ * ad D.L ℚ (δ₀⁻¹ *ᵥ a)) * δ₀⁻¹ := by rw [h]
      _ = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := by
          rw [← Matrix.mul_assoc δ₀⁻¹ δ₀, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have hx1 : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := by
    have h : δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := hFixX
    have h2 := congrArg (Rat.castHom ℝ).mapMatrix (Matrix.nonsing_inv_mul δ₀ hu)
    rw [map_mul, map_one] at h2
    have h2' : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) * δ₀.map (Rat.cast : ℚ → ℝ) = 1 := h2
    calc δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x
        = δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ (δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x) := by rw [h]
      _ = x := by rw [Matrix.mulVec_mulVec, h2', Matrix.one_mulVec]
  have hHomInv : D.Hom D δ₀⁻¹ :=
    (hScaleBound D x hX δ₀⁻¹ hInvAd (Matrix.isUnit_nonsing_inv_det δ₀ hu).ne_zero hx1).1.2.2
  obtain ⟨d₀, hd₀, hDenDvd⟩ : ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ i j, (δ₀ i j).den ∣ d₀ ∧ (δ₀⁻¹ i j).den ∣ d₀ :=
    ⟨∏ i, ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den, Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      Nat.mul_pos (δ₀ i j).den_pos (δ₀⁻¹ i j).den_pos, fun i j =>
    ⟨(dvd_mul_right _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i))),
     (dvd_mul_left _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i)))⟩⟩
  have hClearDenom : ∀ y : ℂ, ∃ m : ℕ, 0 < m ∧ (IsIntegral ℚ y → IsIntegral ℤ ((m : ℂ) * y)) := fun y => by
    by_cases h : IsIntegral ℚ y
    · obtain ⟨m, hm0, hmi⟩ := exists_denominator_integral3 h; exact ⟨m, hm0, fun _ => hmi⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose hInvol hDenomPos3 hIntegralBound9 using hClearDenom
  obtain ⟨P, hP, hDiffDvd⟩ : ∃ P : ℕ, 0 < P ∧ ∀ b ∈ minpolyRootSet δ₀, ∀ b' ∈ minpolyRootSet δ₀, hInvol (b - b')⁻¹ ∣ P := by
    refine ⟨∏ b ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset,
      ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, hInvol (b - b')⁻¹,
      Finset.prod_pos fun b _ => Finset.prod_pos fun b' _ => hDenomPos3 _, fun b hb b' hb' => ?_⟩
    exact (Finset.dvd_prod_of_mem (fun b' => hInvol (b - b')⁻¹) ((Set.Finite.mem_toFinset _).2 hb')).trans
      (Finset.dvd_prod_of_mem (fun b => ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, hInvol (b - b')⁻¹)
        ((Set.Finite.mem_toFinset _).2 hb))
  refine ⟨(c + c₁ + 1).factorial * d₀ * P, Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) hd₀) hP,
    fun q w u hq hw hqCond => ?_⟩
  have hqp : q.Prime := w.hp.1
  have : Fact q.Prime := ⟨hqp⟩
  have hNotDvd : ∀ m, m ∣ (c + c₁ + 1).factorial * d₀ * P → ¬ q ∣ m := fun m hm' h => hq (h.trans hm')
  have hqGt : c + c₁ + 1 < q := by
    by_contra hle
    exact hNotDvd _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) ((Nat.Prime.dvd_factorial hqp).2 (by omega))
  have hOneRestr : One w (IntermediateField.adjoin ℚ {ζ}) := ⟨hw.1, fun a ha => hw.2 a
    ((le_sup_left : IntermediateField.adjoin ℚ {ζ} ≤
      IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (minpolyRootSet δ₀)) ha)⟩
  have hSigmaFixZeta : w.σ ζ = ζ := fixes_field_of_one hOneRestr ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  obtain ⟨e, rfl, hEProp⟩ := hE q w (by omega) hw.1 hSigmaFixZeta
  have hFInst := hF q e hEProp (by omega)
  have hWeight : weightedSimplex e x δ₀ := by
    obtain ⟨wt, hwt⟩ := exists_integer_weights hm hs
    refine ⟨e.cm x hX (sd_eq_zero_of_admissible hm), ⟨d₀, Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2
      (hNotDvd d₀ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))), hd₀, hDetPos7, δ₀⁻¹, hHomInv, Matrix.nonsing_inv_mul _ hu,
      Matrix.mul_nonsing_inv _ hu, fun i j => ⟨den_mul_eq_one3 _ (hDenDvd i j).1, den_mul_eq_one3 _ (hDenDvd j i).2⟩⟩, hFixX, wt, hwt,
      fun b hb => ⟨fun ε hε => hw.2 b ((le_sup_right : IntermediateField.adjoin ℚ (minpolyRootSet δ₀) ≤
        IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (minpolyRootSet δ₀))
          (IntermediateField.subset_adjoin ℚ (minpolyRootSet δ₀) hb)) ε hε, fun b' hb' hlt => ?_⟩⟩
    by_cases hEq33 : b = b'
    · rw [hEq33]
    · exfalso
      have hib : IsIntegral ℚ b := (show IsAlgebraic ℚ b from ⟨_, (Polynomial.mem_rootSet.1 hb).1, (Polynomial.mem_rootSet.1 hb).2⟩).isIntegral
      have hIntegral : IsIntegral ℚ b' := (show IsAlgebraic ℚ b' from ⟨_, (Polynomial.mem_rootSet.1 hb').1, (Polynomial.mem_rootSet.1 hb').2⟩).isIntegral
      have hint : IsIntegral ℚ (b - b')⁻¹ := (hib.sub hIntegral).isAlgebraic.inv.isIntegral
      have h1 := nonarch_le_one_of_integral e.v.add7 (hIntegralBound9 _ hint)
      have h2 := valuation_nat_coprime_eq_one e.v (hNotDvd _ ((hDiffDvd b hb b' hb').trans (dvd_mul_left _ _)))
      rw [map_mul, h2, one_mul, map_inv₀] at h1
      have hpos : 0 < e.v.ν (b - b') := e.v.ν.pos (sub_ne_zero.2 hEq33)
      have := (inv_le_one₀ hpos).1 h1
      linarith
  obtain ⟨α, ⟨j, hkPowLeTwoH⟩, hαx, hEqv, hAlphaProp⟩ := hFInst x δ₀ hWeight x u hqCond
  refine ⟨α, ⟨hkPowLeTwoH.2.1, ?_, ?_⟩, hEqv, fun z k a hZNeZero5 hSecondCond hza => ?_⟩
  · obtain ⟨-, -, β, -, hβα, -, -⟩ := hkPowLeTwoH
    intro h0
    have := congrArg Matrix.det hβα
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  · intro a ha
    obtain ⟨m, hm0, hDenDvd2⟩ : ∃ m : ℕ, 0 < m ∧ ∀ i, (a i).den ∣ m :=
      ⟨∏ i, (a i).den, Finset.prod_pos fun i _ => (a i).den_pos,
        fun i => Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : Vec2 D.n ℤ, matrixCentralizer a' = (m : ℚ) • a := by
      refine ⟨fun i => ((m : ℚ) * a i).num, ?_⟩
      funext i
      show ((((m : ℚ) * a i).num : ℤ) : ℚ) = ((m : ℚ) • a) i
      rw [Pi.smul_apply, smul_eq_mul]
      exact Rat.coe_int_num_of_den_eq_one (den_mul_eq_one3 _ (hDenDvd2 i))
    have hAdKill : ad D.L ℝ x *ᵥ countable_algebraicClosure_rat (matrixCentralizer a') = 0 := by
      rw [ha']; exact ad_kills_torus_real hm (Submodule.subset_span ⟨_, 𝔱.smul_mem _ ha, rfl⟩)
    have hT := hScaleAux D (S.C D) e.v.σ x u hqCond a' hAdKill
    suffices hs' : α *ᵥ matrixCentralizer a' = matrixCentralizer a' by
      rw [ha', Matrix.mulVec_smul] at hs'
      exact smul_right_injective _ (Nat.cast_ne_zero.2 hm0.ne') hs'
    funext i
    by_contra hNonzero
    have hr : (α *ᵥ matrixCentralizer a') i - matrixCentralizer a' i ≠ 0 := sub_ne_zero.2 hNonzero
    have hs0 : ((α *ᵥ matrixCentralizer a') i - matrixCentralizer a' i).num ≠ 0 := Rat.num_ne_zero.2 hr
    obtain ⟨r, hrDef⟩ : ∃ r : ℚ, r = (α *ᵥ matrixCentralizer a') i - matrixCentralizer a' i := ⟨_, rfl⟩
    rw [← hrDef] at hs0
    obtain ⟨M, hMDef⟩ : ∃ M : ℕ, M = q * r.num.natAbs + 1 := ⟨_, rfl⟩
    have hMPos : 0 < M := by rw [hMDef]; exact Nat.succ_pos _
    have hMq : M.Coprime q := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2 fun h =>
      hqp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_mul_right q _)).1 (hMDef ▸ h))))
    obtain ⟨qExp, A, hA⟩ := hEqv M hMPos hMq
    obtain ⟨K1, hK1⟩ := hT M i hMPos
    have e1 := congrFun (congrArg (· *ᵥ matrixCentralizer a') hA) i
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, castInt_mulVec2, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e1
    have hDiffEq : (((u M *ᵥ a') i : ℤ) : ℚ) - ((a' i : ℤ) : ℚ) = (M : ℚ) * K1 := by
      have := congrArg (Int.cast : ℤ → ℚ) hK1; push_cast [Pi.sub_apply] at this; exact this
    have hqr : (q : ℚ) ^ qExp * r = (M : ℚ) * ((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ qExp * K1) := by
      rw [hrDef]
      have h0 : matrixCentralizer a' i = ((a' i : ℤ) : ℚ) := rfl
      have h2 : matrixCentralizer (u M *ᵥ a') i = (((u M *ᵥ a') i : ℤ) : ℚ) := rfl
      have h3 : matrixCentralizer (A *ᵥ a') i = (((A *ᵥ a') i : ℤ) : ℚ) := rfl
      rw [h2, h3] at e1
      rw [h0]
      linear_combination e1 + (q : ℚ) ^ qExp * hDiffEq
    have hDataZ : ((q : ℤ) ^ qExp * r.num : ℤ) = (M : ℤ) * (((A *ᵥ a') i + (q : ℤ) ^ qExp * K1) * r.den) := by
      have h4 : ((q : ℚ) ^ qExp * r.num : ℚ) = (M : ℚ) * (((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ qExp * K1) * r.den) := by
        rw [← Rat.mul_den_eq_num, ← mul_assoc, hqr]; ring
      exact_mod_cast h4
    have hMDvdPow : M ∣ q ^ qExp * r.num.natAbs := by
      have := Int.natAbs_dvd_natAbs.2 (Dvd.intro _ hDataZ.symm)
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hMDvd : M ∣ r.num.natAbs := (hMq.pow_right qExp).dvd_of_dvd_mul_left hMDvdPow
    have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hs0) hMDvd
    have h5 : r.num.natAbs ≤ q * r.num.natAbs := Nat.le_mul_of_pos_left _ hqp.pos
    have hNumLt : r.num.natAbs < M := by rw [hMDef]; exact Nat.lt_succ_of_le h5
    exact absurd hle (not_le.2 hNumLt)
  · exact hAlphaProp 1 1 (Nat.coprime_one_left q) (projective_height_identity D)
      (by show (1 : SquareMatrix D.n ℚ).map (Rat.cast : ℚ → ℝ) *ᵥ x = x
          rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec])
      z k a hZNeZero5 hSecondCond (by rw [Matrix.one_mul]; exact hza)

end PureShimura2.hasTranslationInvariantSize
