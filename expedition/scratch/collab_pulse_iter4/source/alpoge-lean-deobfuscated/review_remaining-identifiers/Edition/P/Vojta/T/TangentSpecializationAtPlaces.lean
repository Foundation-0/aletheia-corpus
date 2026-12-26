/- Reading edition
Shows place valuations respect ring operations, polynomial evaluation and determinants, so
tangent data and tangent log minors specialize correctly, then assembles the place
specialization step.
-/

module
public import P.Vojta.E.EffectiveFieldReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Field
open StatementData NumberField Height MvPolynomial Module
open Fintype (card)

section Bounds
variable {G : ℕ → ℕ}

private theorem self_le_apply2 (hG : Good G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem iterate_le_iterate_of_le13 (hG : Good G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' :=
  (hG.1.iterate i hb).trans (Function.monotone_iterate_of_id_le (self_le_apply2 hG) hij b')

private theorem iterate_le_lift {G' : ℕ → ℕ} (h : Lift G G') {k : ℕ} (hk : k ≤ 99) (b : ℕ) :
    G^[k] b ≤ G' b :=
  (iterate_le_iterate_of_le13 h.1 hk le_rfl).trans (h.2 b)

private theorem add_le_apply (hG : Good G) {x y m : ℕ} (hx : x ≤ m) (hy : y ≤ m) :
    x + y ≤ G m := by
  have : x + y ≤ (m + 2) ^ 2 := by nlinarith
  exact this.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 m))

private theorem sq_add_le_growth (hG : Good G) (g : ℕ) : g * g + g ≤ G g := by
  have : g * g + g ≤ (g + 2) ^ 2 := by nlinarith
  exact this.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g))

private theorem add_pow_le_growth (hG : Good G) {g a b : ℕ} (ha : a ≤ g) (hb : b ≤ g) :
    a + b ^ a ≤ G g := by
  have h1 : b ^ a ≤ (g + 2) ^ g :=
    (Nat.pow_le_pow_left (by omega) a).trans (Nat.pow_le_pow_right (by omega) ha)
  have h2 : a ≤ (g + 2) ^ g :=
    (ha.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by omega) g)
  calc a + b ^ a ≤ 2 * (g + 2) ^ g := by omega
    _ ≤ (g + 2) ^ 2 * (g + 2) ^ g := Nat.mul_le_mul_right _ (by nlinarith)
    _ = (g + 2) ^ (g + 2) := by ring
    _ ≤ G g := hG.2 g

end Bounds

section SelectionBounds

private theorem bounded_mono63 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem algOfSize_mono19 {τ K : Type} [CommRing K] {y : τ → K} {a : K} {g g' : ℕ} (h : g ≤ g')
    (ha : AlgOfSize2 g y a) : AlgOfSize2 g' y a :=
  let ⟨H, h0, hb, hz⟩ := ha
  ⟨H, h0, bounded_mono63 h hb, hz⟩

private theorem boundedFieldSetup_mono {g g' : ℕ} (h : g ≤ g') {X : DerivationFrame} {τ γ ι : Type} [Fintype τ]
    [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hs : Sized2 g X y c w) :
    Sized2 g' X y c w :=
  ⟨hs.indep, hs.base, hs.top, hs.card_le.trans h, fun j => algOfSize_mono19 h (hs.size.1 j),
    fun l => algOfSize_mono19 h (hs.size.2.1 l), fun i => algOfSize_mono19 h (hs.size.2.2 i)⟩

private theorem specialises_comp {τ κ K F : Type} [CommRing K] [CommRing F] {w : τ → K} {w' : τ → F}
    (h : Specialises2 w w') (f : κ → τ) : Specialises2 (w ∘ f) (w' ∘ f) := fun P hP => by
  rw [← aeval_rename] at hP ⊢
  exact h _ hP

private theorem ringHom_aeval {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : ι → R)
    (P : MvPolynomial ι ℤ) : f (aeval x P) = aeval (f ∘ x) P :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval (f := x) f.toIntAlgHom) P

private theorem det_aeval_jacobian_eq {σ ν R : Type} [Fintype ν] [DecidableEq ν] [CommRing R]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → R) :
    (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det =
      aeval x (Matrix.of fun i j => pderiv (.inr j) (ρ i)).det := by
  rw [AlgHom.map_det]
  rfl

end SelectionBounds

section Point
variable {K F : Type} [Field K] [Field F]

private lemma val_of_mem8 (z : RationalPoint2 K F) {a : K} (ha : a ∈ z.A) : z.val a = z.φ ⟨a, ha⟩ := by
  unfold RationalPoint2.val
  simp [ha]

private lemma val_zero2 (z : RationalPoint2 K F) : z.val 0 = 0 := by
  rw [val_of_mem8 z (zero_mem z.A)]
  exact map_zero z.φ

private lemma val_one2 (z : RationalPoint2 K F) : z.val 1 = 1 := by
  rw [val_of_mem8 z (one_mem z.A)]
  exact map_one z.φ

private lemma val_intCast2 (z : RationalPoint2 K F) (m : ℤ) : z.val (m : K) = m := by
  rw [val_of_mem8 z (intCast_mem z.A m)]
  have : (⟨(m : K), intCast_mem z.A m⟩ : z.A) = (m : z.A) := Subtype.ext (by simp)
  rw [this, map_intCast]

private lemma val_add12 (z : RationalPoint2 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  rw [val_of_mem8 z (add_mem ha hb), val_of_mem8 z ha, val_of_mem8 z hb, ← map_add]
  rfl

private lemma val_mul25 (z : RationalPoint2 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [val_of_mem8 z (mul_mem ha hb), val_of_mem8 z ha, val_of_mem8 z hb, ← map_mul]
  rfl

private lemma val_inv14 (z : RationalPoint2 K F) {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp [val_zero2]
  · refine eq_inv_of_mul_eq_one_right ?_
    rw [← val_mul25 z ha ha', mul_inv_cancel₀ h0, val_one2]

private lemma val_sum5 (z : RationalPoint2 K F) {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i, f i ∈ z.A) :
    (∑ i ∈ s, f i) ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [val_zero2, zero_mem]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem (hf a) ih.1, by rw [val_add12 z (hf a) ih.1, ih.2]⟩

private lemma aeval_mem_and_val_aeval20 (z : RationalPoint2 K F) {σ : Type} (w : σ → K) (hw : ∀ i, w i ∈ z.A)
    (P : MvPolynomial σ ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun i => z.val (w i)) P := by
  induction P using MvPolynomial.induction_on with
  | C m =>
    rw [aeval_C, aeval_C]
    simp only [algebraMap_int_eq, eq_intCast]
    exact ⟨intCast_mem z.A m, val_intCast2 z m⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [val_add12 z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hp.1 (hw i), by rw [val_mul25 z hp.1 (hw i), hp.2]⟩

private lemma det_mem_and_val_det6 (z : RationalPoint2 K F) {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K)
    (hM : ∀ i j, M i j ∈ z.A) : M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  let N : Matrix n n z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hd : M.det = (N.det : K) := by
    rw [← z.A.subtype_apply, RingHom.map_det]
    rfl
  refine ⟨hd ▸ N.det.2, ?_⟩
  rw [hd, val_of_mem8 z N.det.2, RingHom.map_det]
  congr 1
  ext i j
  simp [N, val_of_mem8 z (hM i j)]

end Point

private theorem one_add_log_discr_pos (F : Type) [Field F] [NumberField F] :
    0 < 1 + Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h1
  linarith

private theorem ht_nonneg {F : Type} [Field F] [NumberField F] (a : F) : 0 ≤ ht a :=
  div_nonneg (zero_le_logHeight₁ a) (Nat.cast_nonneg _)

section Tangent
variable {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]

private theorem tangent_map {K L : Type} [Field K] [Field L] (f : K →+* L)
    {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x : σ ⊕ ν → K} {v : σ → σ ⊕ ν → K} (h : IsTangentData ρ x v) :
    IsTangentData ρ (f ∘ x) fun s l => f (v s l) := by
  obtain ⟨h0, hOne, hAdd, hsum⟩ := h
  refine ⟨fun i => by rw [← ringHom_aeval, h0, map_zero], ?_, fun s t => ?_, fun s i => ?_⟩
  · rw [det_aeval_jacobian_eq, ← ringHom_aeval, ← det_aeval_jacobian_eq]
    exact (map_ne_zero f).2 hOne
  · beta_reduce
    rw [hAdd]
    split_ifs <;> simp
  · simp_rw [← ringHom_aeval, ← map_mul, ← map_sum, hsum, map_zero]

variable {K F : Type} [Field K] [Field F]

private theorem tangent_of_place_val (z : RationalPoint2 K F) {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {x' : σ ⊕ ν → K}
    {v' : σ → σ ⊕ ν → K} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} (hx : ∀ l, x' l ∈ z.A)
    (hWitness : ∀ s l, v' s l ∈ z.A) (hxv : ∀ l, z.val (x' l) = x l) (ht' : IsTangentData ρ x' v')
    (ht : IsTangentData ρ x v) :
    IsTangentData ρ x fun s l => z.val (v' s l) := by
  have hx' : (fun l => z.val (x' l)) = x := funext hxv
  refine ⟨ht.1, ht.2.1, fun s t => ?_, fun s i => ?_⟩
  · beta_reduce
    rw [ht'.2.2.1]
    split_ifs
    exacts [val_one2 z, val_zero2 z]
  · have hP : ∀ l, aeval x' (pderiv l (ρ i)) ∈ z.A ∧
        z.val (aeval x' (pderiv l (ρ i))) = aeval x (pderiv l (ρ i)) := fun l => by
      rw [← hx']
      exact aeval_mem_and_val_aeval20 z x' hx _
    have hs := val_sum5 z Finset.univ (fun l => v' s l * aeval x' (pderiv l (ρ i)))
      fun l => mul_mem (hWitness s l) (hP l).1
    rw [ht'.2.2.2 s i, val_zero2] at hs
    rw [hs.2]
    exact Finset.sum_congr rfl fun l _ => by rw [val_mul25 z (hWitness s l) (hP l).1, (hP l).2]

private theorem val_tangentMinor (z : RationalPoint2 K F) {ι : Type} {x' : ι → K} {v' : σ → ι → K} {x : ι → F}
    {v : σ → ι → F} (hx : ∀ l, x' l ∈ z.A) (hinv : ∀ l, (x' l)⁻¹ ∈ z.A) (hWitness : ∀ s l, v' s l ∈ z.A)
    (hxv : ∀ l, z.val (x' l) = x l) (hvEval : ∀ s l, z.val (v' s l) = v s l) (I : σ → ι) :
    z.val (tangentLogMinor x' v' I) = tangentLogMinor x v I := by
  have hM : ∀ s t, (Matrix.of fun s t => v' s (I t) / x' (I t)) s t ∈ z.A := fun s t => by
    simp only [Matrix.of_apply, div_eq_mul_inv]
    exact mul_mem (hWitness _ _) (hinv _)
  rw [tangentLogMinor, (det_mem_and_val_det6 z _ hM).2, tangentLogMinor]
  congr 1
  ext s t
  simp only [Matrix.map_apply, Matrix.of_apply, div_eq_mul_inv]
  rw [val_mul25 z (hWitness _ _) (hinv _), val_inv14 z (hx _) (hinv _), hxv, hvEval]

end Tangent

theorem place_specialization_step : FieldReductionOfFrameEstimates := by
  intro basis G G' hL hSizeLaws quot fib point small g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v
    c hWitness hat hNoPair hdisc hc
  classical
  have hG := hL.1
  obtain ⟨hSizeOps, hSizeAux, dependent, -, -, -, -, -, norm, -⟩ := hSizeLaws
  obtain ⟨X, c', x', T, hT, hFibreData, hspec, hEquations⟩ := fib g σ ν F ρ S x v c hcard hρ hS hWitness hat
  let E : IndependentParameterField := { K := X.K, τ := S.U ⊕ S.T, y := S.restrictedCoordinates c' (x' ∘ .inl), indep := hFibreData.indep }
  have hσ : card σ ≤ g := by
    have := Fintype.card_sum (α := σ) (β := ν)
    omega
  have hCoordSize : ∀ l, AlgOfSize2 (G g) E.y (x' l) := hFibreData.size.2.1
  have hFibreCardLe := hFibreData.card_le
  have hgLeG : g ≤ G g := self_le_apply2 hG g
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · left
    obtain ⟨H, hHNe7, hHDegree2, hHSpec19⟩ :=
      dependent E (G g) σ (x' ∘ .inl) ⟨by simp only [E]; omega, by omega, fun s => hCoordSize _⟩ hind
    exact ⟨H, hHNe7, bounded_mono63 (iterate_le_lift hL (k := 2) (by norm_num) g) hHDegree2,
      specialises_comp hspec (Sum.inr ∘ Sum.inl) H hHSpec19⟩
  let K₀ := gen x'
  let x'' : σ ⊕ ν → K₀ := fun l => ⟨x' l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  let ι : K₀ →+* X.K := algebraMap K₀ X.K
  have htop : gen x'' = ⊤ := K₀.lift_injective (by
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl)
  have hsx : Specialises2 x' x := specialises_comp hspec Sum.inr
  have hJacobianNe : (Matrix.of fun i j => aeval x'' (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    intro h0
    apply hWitness.2.1
    rw [det_aeval_jacobian_eq] at h0 ⊢
    refine hsx _ ?_
    have := congrArg ι h0
    rwa [ringHom_aeval, map_zero] at this
  obtain ⟨derivations, htan⟩ := basis σ ν K₀ ρ x'' htop
    (fun i => ι.injective (by rw [ringHom_aeval, map_zero]; exact hEquations i)) hJacobianNe
    (AlgebraicIndependent.of_comp K₀.val hind)
  have hMapCoords : ι ∘ x'' = x' := funext fun l => rfl
  let v' : σ → σ ⊕ ν → X.K := fun s l => ι (derivations s (x'' l))
  have hTangent : IsTangentData ρ x' v' := hMapCoords ▸ tangent_map ι htan
  obtain ⟨-, hQuotient, hQuotientBound⟩ := quot g σ ν X.K ρ x' v' hcard hρ hTangent
  have hVAlgSize : ∀ s l, AlgOfSize2 (G (G g)) E.y (v' s l) :=
    fun s l => (hSizeAux E (G g) (σ ⊕ ν)).1 x' _ hCoordSize (hQuotient s l)
  have hMinorAlgSize : ∀ I, AlgOfSize2 (G (G g)) E.y (tangentLogMinor x' v' I) :=
    fun I => (hSizeAux E (G g) (σ ⊕ ν)).1 x' _ hCoordSize (hQuotientBound I)
  have hInvSize : ∀ l, AlgOfSize2 (G (G g)) E.y (x' l)⁻¹ :=
    fun l => (hSizeOps E (G g) _ _ (hCoordSize l) (hCoordSize l)).2.2.2.1
  let B := {I : σ → σ ⊕ ν // tangentLogMinor x' v' I ≠ 0}
  let e := Fintype.equivFin σ
  let reindexedDerivations := derivations.reindex e
  let u : B → Fin (card σ) → K₀ := fun β i => x'' (β.1 (e.symm i))
  have hMapMinor : ∀ β : B, ι (logJacobianDet reindexedDerivations (u β)) = tangentLogMinor x' v' β.1 := by
    intro β
    rw [logJacobianDet, tangentLogMinor, RingHom.map_det, ← Matrix.det_submatrix_equiv_self e.symm]
    congr 1
    ext a i
    simp [reindexedDerivations, u, v', x'', ι, Basis.reindex_apply, map_div₀]
  have hB : card σ + card B ≤ G (G g) := by
    have h1 : card B ≤ card (σ ⊕ ν) ^ card σ :=
      (Fintype.card_subtype_le _).trans Fintype.card_fun.le
    have h2 := add_pow_le_growth hG hσ hcard
    have h3 := self_le_apply2 hG (G g)
    omega
  have hFG : (⊤ : IntermediateField ℚ K₀).FG := by
    rw [← htop]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range _)
  obtain ⟨𝒢, h𝒢, hSmallFamily⟩ := small (G (G g)) X (S.U ⊕ S.T) S.γ (σ ⊕ ν) E.y c' x'
    (boundedFieldSetup_mono (self_le_apply2 hG _) hFibreData) K₀ hFG ι (card σ) reindexedDerivations (fun i => x'' (.inl (T i)))
    (funext hT) B u hB
    (fun a i => algOfSize_mono19 (self_le_apply2 hG _) (hCoordSize _))
    fun a => ⟨fun h0 => a.2 (by rw [← hMapMinor, h0, map_zero]), by rw [hMapMinor]; exact hMinorAlgSize _⟩
  let 𝒢' : Finset X.K := 𝒢 ∪ Finset.univ.image (fun p : σ × (σ ⊕ ν) => v' p.1 p.2) ∪
    Finset.univ.image fun l => (x' l)⁻¹
  have h1 : G g ≤ G (G g) := self_le_apply2 hG _
  have h2 : G (G g) ≤ G (G (G g)) := self_le_apply2 hG _
  have h3 : G (G (G g)) ≤ G (G (G (G g))) := self_le_apply2 hG _
  have hFamilySize : IsAdmissible8 (G (G (G (G g)))) E.y 𝒢' := by
    refine ⟨?_, fun f hf => ?_⟩
    · have hCardUnion2 := Finset.card_union_le (𝒢 ∪ Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
        (Finset.univ.image fun l => (x' l)⁻¹)
      have hCardUnionLe := Finset.card_union_le 𝒢 (Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
      have hSumBound41 := Finset.card_image_le (s := (Finset.univ : Finset (σ × (σ ⊕ ν))))
        (f := fun p => v' p.1 p.2)
      have hCardImage2 := Finset.card_image_le (s := (Finset.univ : Finset (σ ⊕ ν))) (f := fun l => (x' l)⁻¹)
      simp only [Finset.card_univ, Fintype.card_prod] at hSumBound41 hCardImage2
      have hCardProductLe := Nat.mul_le_mul hσ hcard
      have hGrowthBound := sq_add_le_growth hG g
      have hFamilyCardLe : 𝒢'.card ≤ G (G (G g)) + G (G (G g)) := by linarith [h𝒢.1]
      exact hFamilyCardLe.trans (add_le_apply hG le_rfl le_rfl)
    · simp only [𝒢', Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
      rcases hf with (hf | ⟨p, rfl⟩) | ⟨l, rfl⟩
      · exact algOfSize_mono19 h3 (h𝒢.2 f hf)
      · exact algOfSize_mono19 (h2.trans h3) (hVAlgSize _ _)
      · exact algOfSize_mono19 (h2.trans h3) (hInvSize _)
  have hCombinedSize : E.StructuralData (G (G (G (G g)))) (Sum.elim c' x') := by
    refine ⟨by simp only [E]; omega, by simp only [Fintype.card_sum] at hFibreCardLe ⊢; omega, ?_⟩
    rintro (j | l)
    · exact algOfSize_mono19 (h1.trans (h2.trans h3)) (hFibreData.size.1 j)
    · exact algOfSize_mono19 (h1.trans (h2.trans h3)) (hCoordSize l)
  obtain ⟨h, hPointData, hPointBound, hSpecialization⟩ := point E _ (S.γ ⊕ (σ ⊕ ν)) (Sum.elim c' x') 𝒢' hCombinedSize hFibreData.top hFamilySize
  by_cases hh : aeval (Sum.elim c x) h = 0
  ·
    right; left
    let indexMap : S.U ⊕ S.T → S.γ ⊕ (σ ⊕ ν) := Sum.elim (fun j => .inl j.1) fun i => .inr (.inl i.1)
    have hTm : Sum.elim c' x' ∘ indexMap = E.y := by
      funext j
      rcases j with j | j <;> rfl
    have hw : ∀ l, AlgOfSize2 (G (G (G (G (G g))))) E.y (Sum.elim c' x' l) := by
      have h4 := self_le_apply2 hG (G (G (G (G g))))
      rintro (j | l)
      · exact algOfSize_mono19 (h1.trans (h2.trans (h3.trans h4))) (hFibreData.size.1 j)
      · exact algOfSize_mono19 (h1.trans (h2.trans (h3.trans h4))) (hCoordSize l)
    obtain ⟨H, hHNe7, hHDegree2, hH⟩ := norm E _ _ (Sum.elim c' x') indexMap h hTm hw hPointData hPointBound
    refine ⟨H, hHNe7, bounded_mono63 (iterate_le_lift hL (k := 6) (by norm_num) g) hHDegree2, ?_⟩
    have hIndexMapEq : Sum.elim c x ∘ indexMap = S.restrictedCoordinates c (x ∘ .inl) := by
      funext j
      rcases j with j | j <;> rfl
    rw [← hIndexMapEq]
    exact hH F (Sum.elim c x) hspec hh
  obtain ⟨z, hFamilyMem, hzw⟩ := hSpecialization F (Sum.elim c x) hspec hh
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hzw (.inr l)).1
  have hxv : ∀ l, z.val (x' l) = x l := fun l => (hzw (.inr l)).2
  have hValCoeffs : ∀ j, z.val (c' j) = c j := fun j => (hzw (.inl j)).2
  have hTangentMem : ∀ s l, v' s l ∈ z.A := fun s l => hFamilyMem _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (s, l)))))
  have hInvMem : ∀ l, (x' l)⁻¹ ∈ z.A :=
    fun l => hFamilyMem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
  have hvEval : ∀ s l, z.val (v' s l) = v s l := fun s l => congrFun (congrFun
    ((quot g σ ν F ρ x v hcard hρ hWitness).1 _ (tangent_of_place_val z hxA hTangentMem hxv hTangent hWitness)) s) l
  have hValMinor : ∀ I, z.val (tangentLogMinor x' v' I) = tangentLogMinor x v I :=
    val_tangentMinor z hxA hInvMem hTangentMem hxv hvEval
  obtain ⟨a, b, ha, hb, hlt⟩ := hNoPair
  have hLiftMinorNeZero : ∀ I, tangentLogMinor x v I ≠ 0 → tangentLogMinor x' v' I ≠ 0 :=
    fun I hI h0 => hI (by rw [← hValMinor, h0, val_zero2])
  let a' : InfinitePlace F → B := fun w => ⟨a w, hLiftMinorNeZero _ (ha w)⟩
  let b' : FinitePlace F → B := fun w => ⟨b w, hLiftMinorNeZero _ (hb w)⟩
  have hframe :
      placeLogSum (fun β => z.val (ι (logJacobianDet reindexedDerivations (u β)))) (fun β i => z.val (ι (u β i))) a' b' =
      placeLogSum (tangentLogMinor x v) (fun I s => x (I s)) a b := by
    have hCardUnion2 : ∀ β : B, z.val (ι (logJacobianDet reindexedDerivations (u β))) = tangentLogMinor x v β.1 :=
      fun β => by rw [hMapMinor, hValMinor]
    have hCardUnionLe : ∀ (β : B) (w : FinitePlace F),
        (∃ i, w (z.val (ι (u β i))) ≠ 1) ↔ ∃ s, w (x (β.1 s)) ≠ 1 := fun β w => by
      change (∃ i, w (z.val (x' (β.1 (e.symm i)))) ≠ 1) ↔ _
      simp only [hxv]
      exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩, fun ⟨s, hs⟩ => ⟨e s, by simpa using hs⟩⟩
    simp only [placeLogSum, hCardUnion2, a', b']
    refine congrArg (fun t => _ + t) (finsum_congr fun w => ?_)
    by_cases hw : ∃ s, w (x (b w s)) ≠ 1
    · rw [ite_eq_left ((hCardUnionLe (b' w) w).2 hw), ite_eq_left hw]
    · rw [ite_eq_right (mt (hCardUnionLe (b' w) w).1 hw), ite_eq_right hw]
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have hHeightSumEq : (finrank ℚ F : ℝ) * ∑ l, ht (x l) = ∑ l, logHeight₁ (x l) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [ht]; field_simp
  have hxJ : ∀ l, ht (x l) ≤ ∑ l, ht (x l) :=
    fun l => Finset.single_le_sum (fun l _ => ht_nonneg (x l)) (Finset.mem_univ l)
  generalize ∑ l, ht (x l) = J at hdisc hc hHeightSumEq hxJ ⊢
  have hfr : (finrank ℚ F : ℝ) * J ≤ ((G (G g) : ℕ) + 1 : ℝ) *
      placeLogSum (fun β => z.val (ι (logJacobianDet reindexedDerivations (u β)))) (fun β i => z.val (ι (u β i))) a' b' := by
    rw [hframe, hHeightSumEq]
    have hCardUnion2 : (0 : ℝ) ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
    have hCardUnionLe : (g : ℝ) + 1 ≤ (G (G g) : ℕ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (hgLeG.trans h1) 1
    have hSumBound41 : ∑ l, logHeight₁ (x l) <
        ((g : ℝ) + 1) * placeLogSum (tangentLogMinor x v) (fun I s => x (I s)) a b := by
      rw [one_div, inv_mul_lt_iff₀ (by positivity)] at hlt
      exact hlt
    have hCardImage2 : 0 ≤ placeLogSum (tangentLogMinor x v) (fun I s => x (I s)) a b := by
      by_contra hneg
      push Not at hneg
      nlinarith
    nlinarith
  have hr0 : 0 < r := by
    by_contra hneg
    push Not at hneg
    nlinarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')]
  have hGrowthLe : G (G (G g) + g') ≤ G' g' := by
    have hCardUnion2 : G (G g) ≤ G (G g') := iterate_le_iterate_of_le13 hG (i := 2) le_rfl (by omega)
    have hCardUnionLe : g' ≤ G (G g') := iterate_le_iterate_of_le13 hG (i := 0) (j := 2) (by norm_num) le_rfl
    exact (hG.1 (add_le_apply hG hCardUnion2 hCardUnionLe)).trans (iterate_le_lift hL (k := 4) (by norm_num) g')
  have hGrowthCastLe : (G (G (G g) + g') : ℝ) ≤ G' g' := by exact_mod_cast hGrowthLe
  obtain ⟨H, hHNe7, hHData, hHBound, hHSpec19⟩ := hSmallFamily F (G (G g) + g') r (by omega)
    (by push_cast; nlinarith [(Nat.cast_nonneg (G (G g)) : (0 : ℝ) ≤ _)]) z J
    (fun f hf => hFamilyMem f (Finset.mem_union_left _ (Finset.mem_union_left _ hf)))
    ((mul_le_mul_of_nonneg_right hGrowthCastLe (one_add_log_discr_pos F).le).trans hdisc)
    (fun j => by rw [hValCoeffs]; exact (mul_le_mul_of_nonneg_right hGrowthCastLe (ht_nonneg _)).trans (hc j))
    (fun l => by rw [hxv]; exact hxJ l)
    a' b' hfr
  right; right
  refine ⟨rename T H, fun h0 => hHNe7 (rename_injective _ T.injective (by rw [h0, map_zero])),
    (totalDegree_rename_le T H).trans
      (hHData.trans (iterate_le_lift hL (k := 3) (by norm_num) g)),
    fun α => ?_, ?_⟩
  · obtain ⟨β, rfl⟩ : ∃ β, Finsupp.mapDomain T β = α := ⟨Finsupp.mapDomain T.symm α, by
      rw [← Finsupp.mapDomain_comp, T.self_comp_symm, Finsupp.mapDomain_id]⟩
    rw [coeff_rename_mapDomain T T.injective]
    exact hHBound β
  · rw [eval_rename]
    convert hHSpec19 using 3
    funext i
    simp [hT, hxv]

end ArithmeticCore.V.Vojta.Field
