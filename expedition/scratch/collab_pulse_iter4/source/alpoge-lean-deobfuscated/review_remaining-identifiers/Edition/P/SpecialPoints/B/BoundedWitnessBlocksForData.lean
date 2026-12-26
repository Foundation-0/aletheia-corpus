/- Reading edition
Defines size predicates for Lie lattices, data, coordinate heights and nested reduction
witnesses, proves existence of witnesses bounded by these predicates, and adds bound
propagation instances for casts, ceilings and natural number witnesses.
-/

import P.SpecialPoints.A.AckermannGrowthAndDefinableCoordinates
import P.SpecialPoints.E.EffectiveZilberPinkFormulations
import P.SpecialPoints.P.PolynomialGrowthBoundPropagation
import P.PureShimura.M.ModularFunctionBoundStatements
import P.PureShimura.E.EndomorphismCentralizerBounds

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace PureShimuraBounds2.WeightedTensor
open PureShimura2 Matrix
open PureShimura2.W (reindexRat realSquareMatrix)
open PureShimura2.SubdataAndModularForms (hMem8 complexRho Intertwining2 FixedLocusEmbedding GaussianFiltrationData DualityCondition CoordStepRel hasBoundedRepresentationData)
def rowSchedule {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def witnessPredicate {X : Prop} {P : ℕ → Prop} (_ : X → Siegel2.EventuallyOnPositiveMultiples P) := P
def liftPred {X : Prop} {P : ℕ → ℕ → Prop} (_ : X → Siegel2.EventuallyOnPositiveMultiples fun M => ∃ c, P M c) := P
instance instSizedLieLattice (n : ℕ) : HasSizeBound3 (LieLattice2 n) := ⟨fun L => (Condition n).conj2 (Condition L.c)⟩
instance instSizedDatum : HasSizeBound3 Datum2 := ⟨fun D => .of_dist_le2 fun R => ScaleAtLeast65536 R ∧ Small2 D.L R ∧ hasBoundedCoords ℝ R D.y₀⟩
def pointwiseTest {σ K : Type} [CommRing K] (x : σ → K) : KernelTestBounds := ⟨fun R => ∀ i, flagWeightsSatisfy R (x i), fun h l i =>
  let ⟨P, a, b, c, d⟩ := h i; ⟨P, a, b.trans l, fun j => (c j).trans (by exact_mod_cast l), d⟩⟩
def liePresentationBlock (D : Datum2) : KernelTestBounds := .of_dist_le2 fun R => ∃ J ∈ D.X, ∃ (E : _) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : Lie.RationalSlTwoFrame D.L J E A ⊤),
  Lie.IsSpecialPoint E ∧ P.IsGaloisCompatible2 ∧ Aᵀ = A ∧ 2 ≤ r ∧ E ≤ IntermediateField.adjoin ℚ {z ∈ E | flagWeightsSatisfy R z} ∧ ∀ i, (pointwiseTest (P.e i)).p R ∧ (pointwiseTest (P.f i)).p R
abbrev extendedDatumBound (D : Datum2) : KernelTestBounds := (Condition D).conj2 (liePresentationBlock D)
abbrev transport2 (D : Datum2) (y : Vec2 D.n ℝ) (t : Fin 2 → SquareMatrix D.n ℚ) : KernelTestBounds := (extendedDatumBound D).conj2 ((pointwiseTest y).conj2 (Condition t))
abbrev scaledOrbitSet {n : ℕ} (H : Datum2) (φ : Matrix (Fin n) (Fin H.n) ℚ) (c : Vec2 n ℝ) : KernelTestBounds := (Condition H).conj2 ((Condition φ).conj2 (pointwiseTest c))
section
variable {D : Datum2} {m k : ℕ} (ρ : Fin D.n → SquareMatrix m ℚ) (ψ a : SquareMatrix m ℚ)
def polyWitnessBlock (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : SquareMatrix m ℚ) : KernelTestBounds := .of_dist_le2 fun R => ∃ Ψ : SquareMatrix m (MvPolynomial (Fin m × Fin m) ℚ),
  (∀ i j, productCoeff R (Ψ i j)) ∧ rowSchedule (fun h : DualityCondition ρ ψ a 0 φ e => h.ext) Ψ
abbrev extendedMatrixBound (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : SquareMatrix m ℚ) : KernelTestBounds := (Condition e).conj2 (polyWitnessBlock ρ ψ a φ e)
variable (y : Vec2 D.n ℝ) (z : SquareMatrix m ℝ) (t : Fin 2 → SquareMatrix D.n ℚ) (e : Fin 2 → SquareMatrix m ℚ)
abbrev residualTerm2 : KernelTestBounds := (transport2 D y t).conj2 ((Condition m).conj2 ((Condition ρ).conj2 ((Condition ψ).conj2 ((Condition a).conj2 ((pointwiseTest fun p : _ × _ => z p.1 p.2).conj2 (Condition e))))))
def nestedReductionData (Q : KernelTestBounds → Prop) : Prop := GaussianFiltrationData ρ ψ a y z t e ∧ Q (residualTerm2 ρ ψ a y z t e) ∧ ∀ i, ∃ H φ c y' t', FixedLocusEmbedding D (t i) H φ c ∧ SubdataAndModularForms.CutOutInWeight2 H y' t' ∧
  Q ((transport2 H y' t').conj2 (scaledOrbitSet H φ c)) ∧ ∀ j, ∃ H' φ' c' e', FixedLocusEmbedding H (t' j) H' φ' c' ∧ e' * e i = e' ∧ (∀ b ∈ Intertwining2 ρ a φ, b * hMem8 e' = hMem8 e' * b) ∧
    DualityCondition ρ ψ a (reindexRat φ y' + c) (φ * φ') e' ∧ Q ((scaledOrbitSet H' φ' c').conj2 (extendedMatrixBound ρ ψ a (φ * φ') e'))
end
def reductionDataBlock (D : Datum2) (y : Vec2 D.n ℝ) (t : Fin 2 → SquareMatrix D.n ℚ) : KernelTestBounds := .of_dist_le2 fun R => ∃ m ρ ψ a z e, nestedReductionData (m := m) ρ ψ a y z t e (·.p R)
abbrev extendedPointMatrixBound (D : Datum2) (y : Vec2 D.n ℝ) (t : Fin 2 → SquareMatrix D.n ℚ) : KernelTestBounds := (transport2 D y t).conj2 (reductionDataBlock D y t)
def existsTest (D : Datum2) : KernelTestBounds := .of_dist_le2 fun R => ∃ y t, CoordStepRel D y t ∧ (extendedPointMatrixBound D y t).p R
def subdatumBlock {H : Datum2} (s : SquareMatrix H.n ℚ) : KernelTestBounds := .of_dist_le2 fun R => ∃ H' φ' c', FixedLocusEmbedding H s H' φ' c' ∧ (scaledOrbitSet H' φ' c').p R
instance instSizedStepWitness {D : Datum2} {t} : HasSizeBound3 (ModularFunctionBounds.AuxiliaryBounds D t) := ⟨fun W => .all fun i => ((transport2 (W.H i) (W.y i) (W.s i)).conj2 (scaledOrbitSet (W.H i) (W.φ i) (W.c i))).conj2
  (.all fun j => subdatumBlock (W.s i j))⟩
variable [Sc] {S T U : KernelTestBounds} {i j k : ℕ} {β : Type} {F : β → KernelTestBounds} {P Q : β → Prop}
theorem representativeOrZero {X : (KernelTestBounds → Prop) → Prop} (m : ∀ Q Q' : KernelTestBounds → Prop, (∀ T, Q T → Q' T) → X Q → X Q') (o : X fun _ => True) :
    X (FieldInequalityAt (.of_dist_le2 fun R => X (·.p R)) · 0) := by
  classical
  by_cases h : ∃ R, X (·.p R)
  · exact m _ _ (fun T t => ⟨fun R ⟨r, l, x⟩ => T.mono t ((Nat.find_min' h x).trans l)⟩) (Nat.find_spec h)
  · exact m _ _ (fun T _ => ⟨fun R ⟨r, _, x⟩ => (h ⟨r, x⟩).elim⟩) o
theorem exists_reduction_data_bounded {D y t} (h : CoordStepRel D y t) : ∃ m ρ ψ a z e, nestedReductionData (m := m) ρ ψ a y z t e (FieldInequalityAt (reductionDataBlock D y t) · 0) :=
  representativeOrZero (X := fun Q => ∃ m ρ ψ a z e, nestedReductionData (m := m) ρ ψ a y z t e Q) (fun _ _ q ⟨m, ρ, ψ, a, z, e, d, s, u⟩ => ⟨m, ρ, ψ, a, z, e, d, q _ s, fun i =>
    let ⟨H, φ, c, y', t', h1, h2, h3, v⟩ := u i; ⟨H, φ, c, y', t', h1, h2, q _ h3, fun j =>
      let ⟨H', φ', c', e', g1, g2, hComp10, hComp11, hSizeBound9⟩ := v j; ⟨H', φ', c', e', g1, g2, hComp10, hComp11, q _ hSizeBound9⟩⟩⟩)
  (let ⟨m, ρ, ψ, a, z, e, d⟩ := h; ⟨m, ρ, ψ, a, z, e, d, trivial, fun i => let ⟨H, φ, c, y', t', h1, h2, v⟩ := d.sub i
    ⟨H, φ, c, y', t', h1, h2, trivial, fun j => let ⟨H', φ', c', e', g1, g2, hComp10, hComp11⟩ := v j; ⟨H', φ', c', e', g1, g2, hComp10, hComp11, trivial⟩⟩⟩)
theorem exists_step_data_bounded {D} (h : hasBoundedRepresentationData D) : ∃ y t, CoordStepRel D y t ∧ FieldInequalityAt (existsTest D) (extendedPointMatrixBound D y t) 0 :=
  representativeOrZero (X := fun Q => ∃ y t, CoordStepRel D y t ∧ Q (extendedPointMatrixBound D y t)) (fun _ _ q ⟨y, t, a, b⟩ => ⟨y, t, a, q _ b⟩) (let ⟨y, t, a⟩ := h; ⟨y, t, a, trivial⟩)
theorem exists_subdatum_bounded {H : Datum2} {s} (h : ∃ H' φ' c', FixedLocusEmbedding H s H' φ' c') : ∃ H' φ' c', FixedLocusEmbedding H s H' φ' c' ∧ FieldInequalityAt (subdatumBlock s) (scaledOrbitSet H' φ' c') 0 :=
  representativeOrZero (X := fun Q => ∃ H' φ' c', FixedLocusEmbedding H s H' φ' c' ∧ Q (scaledOrbitSet H' φ' c')) (fun _ _ q ⟨x, y, t, a, b⟩ => ⟨x, y, t, a, q _ b⟩)
    (let ⟨x, y, t, a⟩ := h; ⟨x, y, t, a, trivial⟩)
theorem FieldInequalityAt.left2 (b : FieldInequalityAt S (T.conj2 U) i) : FieldInequalityAt S T i := ⟨fun R s => (b.le R s).1⟩
theorem FieldInequalityAt.r (b : FieldInequalityAt S (T.conj2 U) i) : FieldInequalityAt S U i := ⟨fun R s => (b.le R s).2⟩
instance (priority := 90) Control.of_comp3 {V : KernelTestBounds} [x : FieldInequalityAt V (T.conj2 U) i] {W : KernelTestBounds} [z : Support2 (T.conj2 U) W] [y : Control S V j] : Control S W (Nat.add i j) :=
  ⟨fun R s => W.mono (z.le _ (x.le _ (y.le R s))) (iterate_add_apply2 i j R).ge⟩
instance Control.instDatumLattice {D : Datum2} [Control S (Condition D) i] : Control S (Condition D.L) i := .mono12 (T := Condition D) fun _ ⟨_, l, h⟩ =>
  ⟨h.2.1.1.trans l, fun a b c => le_trans (Int.ofNat_le.1 (Int.natCast_natAbs _ ▸ h.2.1.2 a b c)) l⟩
instance Control.down2 {D : Datum2} [Control S (Condition D) i] : Control S (Condition D.n) i := .mono12 (T := Condition D.L) fun _ h => h.1
instance Control.padded_tensor_map_iff {n : ℕ} {L : LieLattice2 n} [Control S (Condition L) i] : Control S (Condition L.c) i := .mono12 (T := Condition L) fun _ h => h.2
theorem FieldInequalityAt.eq {α : Type} [HasSizeBound3 α] {a b : α} (h : a = b) : FieldInequalityAt (Condition b) (Condition a) 0 := ⟨fun _ e => h ▸ e⟩
instance (priority := 70) Control.lam {α γ : Type} [HasSizeBound3 γ] {f : α → γ} [x : ∀ z, Control S (Condition (f z)) i] : Control S (Condition (no_index f)) i := ⟨fun R s z => (x z).le R s⟩
instance Control.all {α : Type} {f : α → KernelTestBounds} [x : ∀ z, Control S (f z) i] : Control S (.all f) i := ⟨fun R s z => (x z).le R s⟩
instance Control.finVal {n : ℕ} {s : Fin n} [Control S (Condition n) i] : Control S (Condition s.1) i := .mono12 (T := Condition n) fun _ h => s.2.le.trans h
instance Control.cardOption {ι : Type} [Fintype ι] [x : Control S (Condition (Fintype.card ι + 1)) i] : Control S (Condition (Fintype.card (Option ι))) i :=
  .mono12 (x := x) fun _ h => (Fintype.card_option (α := ι)).trans_le h
instance Control.le_pow_succ {n a : ℕ} [Control S (Condition n) i] : Control S (eventuallyBlock fun c => n ≤ c + a) i := .mono12 (T := Condition n) fun _ h _ m => le_add_right (le_trans h m)
instance Control.intCast_map_mul {a b : ℤ} [x : Control S (Condition (a.natAbs * b.natAbs)) i] : Control S (Condition (a * b)) i := .mono12 (x := x) fun _ h => (Int.natAbs_mul a b).trans_le h
instance Control.ofNatInt {a : ℕ} [x : Control S (Condition a) i] : Control S (Condition (no_index (OfNat.ofNat a : ℤ))) i := x
theorem quadratic_bound (q : ℚ) : |q| ≤ q.num.natAbs := by
  rw [Rat.abs_def, Rat.divInt_eq_div]
  exact div_le_self (by positivity) (by exact_mod_cast q.den_pos)
instance Control.ratCeil {q : ℚ} [Control S (Condition q) i] : Control S (Condition ⌈q⌉₊) i := .mono12 (T := Condition q) fun _ h =>
  Nat.ceil_le.2 ((le_abs_self q).trans ((quadratic_bound q).trans (Nat.cast_le.2 h.1)))
instance Control.realMatrix {q : ℚ} [Control S (Condition q) i] : Control S (Condition (q : ℝ)) i := .mono12 (T := Condition q) fun R h =>
  show |(q : ℝ)| ≤ R by exact_mod_cast (quadratic_bound q).trans (Nat.cast_le.2 h.1)
instance Control.instRatMul {p q : ℚ} [Control S (Condition p) i] [Control S (Condition q) j] : Control S (Condition (p * q)) (Nat.add 1 (Nat.add i j)) := .combine_pow (T := Condition p) (U := Condition q) fun R h h' =>
  ⟨le_trans (by rw [Rat.mul_num]; exact (Int.natAbs_ediv_le_natAbs _ _).trans (Int.natAbs_mul _ _).le) ((Nat.mul_le_mul h.1 h'.1).trans (scale2 R).2.1),
    (Nat.le_of_dvd (Nat.mul_pos p.den_pos q.den_pos) (Rat.mul_den_dvd p q)).trans ((Nat.mul_le_mul h.2 h'.2).trans (scale2 R).2.1)⟩
theorem boundedStepPoints (c : ℕ → ℕ) (n : ℕ) : ExponentVector (Condition ((Finset.range (n + 1)).sup c)) 0 Condition (· ∈ upperBounds (c '' Set.Iic n)) :=
  ⟨(Finset.range (n + 1)).sup c, by rintro _ ⟨m, l, rfl⟩; exact Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l))⟩
theorem exists_uniform_bound_up_to {P : ℕ → ℕ → Prop} (h : ∀ m, ExponentVector (Condition m) k Condition (P m)) (n : ℕ) : ExponentVector (Condition n) k Condition fun c₀ => ∀ m ≤ n, ∃ c ≤ c₀, P m c := by
  choose c b hc using fun m => (h m).ex
  exact .intro ((Finset.range (n + 1)).sup c) (b := ⟨fun R s => Finset.sup_le fun m l => (b m).le R
    ((Nat.le_of_lt_succ (Finset.mem_range.1 l)).trans s)⟩) fun m l => ⟨c m, Finset.le_sup (Finset.mem_range.2 (by omega)), hc m⟩
theorem ExponentVector.exists_of_imp (f : ∀ c, P c → Q c) (h : ExponentVector S k F P) : ∃ c, Q c := h.to_combined_input.imp f
theorem ExponentVector.le {b : ℕ} {P : ℕ → Prop} (h : ∃ c ≤ b, P c) : ExponentVector (Condition b) 0 Condition P := let ⟨c, l, h⟩ := h; .intro c (b := .logDetDefect l) h
theorem large_iterate_two (R : ℕ) : ScaleAtLeast65536 (PortIndex 2 R) := (Control.of_nat2 (S := .top) (a := 65536)).le R trivial
theorem aLeM (j R : ℕ) : A j R ≤ PortIndex j R := Monotone.iterate_le_of_le (ack_mono_right 6) Sc.le j R
theorem ExponentVector.hundred_le_lam (o : ∃ c, P c) (h : ∀ R, ScaleAtLeast65536 R → S.p R → ∃ c, (F c).p (PortIndex j R) ∧ P c) : ExponentVector S (Nat.add j 2) F P :=
  .of_dist_le2 o fun R s => iterate_add_apply2 j 2 R ▸ h _ (large_iterate_two R) (S.mono s (le_ack_iterate2 2 R))
theorem ExponentVector.ofA (o : ∃ c, P c) (h : ∀ R, ScaleAtLeast65536 R → S.p R → ∃ c, (F c).p (A j R) ∧ P c) : ExponentVector S (Nat.add j 2) F P :=
  .hundred_le_lam o fun R b s => (h R b s).imp fun c x => ⟨(F c).mono x.1 (aLeM j R), x.2⟩
theorem encodedChartWitness.of_dist_le2 {f : ℕ → ℕ} (h : ∃ c, ∀ X, 2 ≤ X → f X ≤ X ^ c) : encodedChartWitness f := of_exists h
theorem exists_nat_ge_bounded (x : ℝ) : ExponentVector (Condition x) 0 Condition fun n : ℕ => x ≤ n := ⟨⌈x⌉₊, Nat.le_ceil x⟩
theorem exists_nat_gt_bounded (x : ℝ) : ExponentVector (Condition x) 9 Condition fun n : ℕ => x < n := ⟨⌈x⌉₊ + 1, (Nat.le_ceil x).trans_lt (by simp)⟩
theorem exists_two_pow_gt_bounded (x : ℝ) : ExponentVector (Condition x) 0 Condition fun n : ℕ => x < 2 ^ n := ⟨⌈x⌉₊, (Nat.le_ceil x).trans_lt (by exact_mod_cast Nat.lt_two_pow_self)⟩
def BoundedEventuallyOnPositiveMultiples (k : ℕ) (S : KernelTestBounds) (P : ℕ → Prop) : Prop := ExponentVector S k Condition fun M₀ : ℕ => 0 < M₀ ∧ ∀ M, 0 < M → M₀ ∣ M → P M
theorem BoundedEventuallyOnPositiveMultiples.conj2 {P Q : ℕ → Prop} (a : BoundedEventuallyOnPositiveMultiples i S P) (b : BoundedEventuallyOnPositiveMultiples j T Q) : BoundedEventuallyOnPositiveMultiples (Nat.add 1 (Nat.add i j)) (S.conj2 T) fun M => P M ∧ Q M := by
  obtain ⟨x, u, x0, a⟩ := a.ex
  obtain ⟨y, v, hRel, b⟩ := b.ex
  have : Control (S.conj2 T) (Condition x) i := ⟨fun R s => u.le R s.1⟩
  have : Control (S.conj2 T) (Condition y) j := ⟨fun R s => v.le R s.2⟩
  exact .intro (x * y) (b := ⟨(Control.mul (i := i) (j := j)).le⟩) ⟨Nat.mul_pos x0 hRel, fun M m d =>
    ⟨a M m ((Nat.dvd_mul_right x y).trans d), b M m ((Nat.dvd_mul_left y x).trans d)⟩⟩
def AdaptedPolynomialBasis : Prop := ∀ g, ExponentVector (Condition g) (affineLineGrading 1) Lower (rowSchedule fun h : Siegel2.AdaptedPolynomialBasis => h g)
def ThetaBaseExistence : Prop := ∀ g (c : ℝ), 0 < c → BoundedEventuallyOnPositiveMultiples (affineLineGrading 1) ((Condition g).conj2 (Lower c)) fun M => 4 ∣ M ∧ ∃ 𝒯, Siegel2.Base g M c 𝒯
def NormalizedThetaGaloisExistence : Prop := ∀ g, BoundedEventuallyOnPositiveMultiples (affineLineGrading 1) (Condition g) (witnessPredicate fun h : Siegel2.NormalizedThetaGaloisExistence => h g)
def FrobeniusGradingExists : Prop := ∀ g, BoundedEventuallyOnPositiveMultiples (affineLineGrading 1) (Condition g) (witnessPredicate fun h : Siegel2.FrobeniusGradingExists => h g)
def uniformHeightOrSubspace : Prop := ∀ g, BoundedEventuallyOnPositiveMultiples (affineLineGrading 1) (Condition g) fun M => ExponentVector ((Condition g).conj2 (Condition M)) (affineLineGrading 1) Condition (liftPred (fun h : Siegel2.ThetaAndLieBounds.uniformHeightOrSubspace => h g) M)
instance AdaptedPolynomialBasis.coe : Coe AdaptedPolynomialBasis Siegel2.AdaptedPolynomialBasis := ⟨fun h g => (h g).to_combined_input⟩
instance ThetaBaseExistence.coe : Coe ThetaBaseExistence Siegel2.ThetaBaseExistence := ⟨fun h g c p => (h g c p).to_combined_input⟩
instance FrobeniusGradingExists.coe : Coe FrobeniusGradingExists Siegel2.FrobeniusGradingExists := ⟨fun h g => (h g).to_combined_input⟩
end PureShimuraBounds2.WeightedTensor
