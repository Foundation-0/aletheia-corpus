import AbcConjecture.NumberFields.Elimination.MonicRelation.Transport
import AbcConjecture.NumberFields.Elimination.MonicRelation.Normalisation
import AbcConjecture.NumberFields.Elimination.MonicRelation.Filtration

open MvPolynomial Finsupp
noncomputable section
namespace AbcNumberFields.Elimination

section Weight

variable {φ S : Type} [CommRing S] (u : φ → ℕ)

private theorem weightLe_add {p q : MvPolynomial φ S} {y : ℕ} (hp : WeightLe u p y) (hq : WeightLe u q y) :
    WeightLe u (p + q) y := by
  classical
  intro b hb
  rcases Finset.mem_union.1 (MvPolynomial.support_add hb) with h | h
  exacts [hp b h, hq b h]

private theorem weightLe_mul {p q : MvPolynomial φ S} {y y' : ℕ} (hp : WeightLe u p y) (hq : WeightLe u q y') :
    WeightLe u (p * q) (y + y') := by
  classical
  intro b hb
  obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hb)
  rw [map_add]
  exact add_le_add (hp c hc) (hq d hd)

private theorem weightLe_mono {p : MvPolynomial φ S} {y y' : ℕ} (hp : WeightLe u p y) (h : y ≤ y') :
    WeightLe u p y' :=
  fun b hb => (hp b hb).trans h

private theorem weightLe_C (c : S) : WeightLe u (C c : MvPolynomial φ S) 0 := by
  classical
  intro b hb
  rw [C_apply] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

private theorem weightLe_pow {p : MvPolynomial φ S} {y : ℕ} (hp : WeightLe u p y) (n : ℕ) :
    WeightLe u (p ^ n) (n * y) := by
  induction n with
  | zero => simpa using weightLe_C u (1 : S)
  | succ n ih => simpa [pow_succ, add_mul] using weightLe_mul u ih hp

private theorem weightLe_X (v : φ) : WeightLe u (X v : MvPolynomial φ S) (u v) := by
  classical
  intro b hb
  have hX : (X v : MvPolynomial φ S) = monomial (Finsupp.single v 1) 1 := rfl
  rw [hX] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem weightLe_sum {ι : Type} (s : Finset ι) (p : ι → MvPolynomial φ S) {y : ℕ}
    (hp : ∀ i ∈ s, WeightLe u (p i) y) : WeightLe u (∑ i ∈ s, p i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => intro b hb; simp at hb
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact weightLe_add u (hp i (Finset.mem_insert_self _ _)) (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))

private theorem weightLe_pow_sub_X_pow (v : φ) (hv : 0 < u v) {q : MvPolynomial φ S}
    (hq : WeightLe u (q - X v) (u v - 1)) (a : ℕ) : WeightLe u (q ^ a - X v ^ a) (a * u v - 1) := by
  obtain ⟨w', hw'⟩ : ∃ w', u v = w' + 1 := ⟨u v - 1, by omega⟩
  have hq' : q = (q - X v) + X v := by ring
  rw [hq', add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right]
  refine weightLe_sum u _ _ fun m hm => ?_
  have hm : m + 1 ≤ a := Finset.mem_range.1 hm
  obtain ⟨k, rfl⟩ : ∃ k, a = m + 1 + k := ⟨a - (m + 1), by omega⟩
  have h1 := weightLe_mul u (weightLe_mul u (weightLe_pow u hq (m + 1)) (weightLe_pow u (weightLe_X u v) (m + 1 + k - (m + 1))))
    (by simpa using weightLe_C u ((m + 1 + k).choose (m + 1) : S))
  refine weightLe_mono u (by simpa using h1) ?_
  rw [hw']
  simp only [Nat.add_sub_cancel]
  apply Nat.le_sub_of_add_le
  nlinarith

end Weight

section Abstract

variable {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]

private theorem sup_pow_succ_le (T : Submodule R A) (F : ℕ → Submodule R A) (g : ℕ) (hg : 0 < g)
    (hmul : ∀ y y', F y * F y' ≤ F (y + y')) (hmono : ∀ {y y'}, y ≤ y' → F y ≤ F y')
    (hT : ∀ n, T ^ n ≤ F (n * g)) (n : ℕ) :
    (T ⊔ F (g - 1)) ^ (n + 1) ≤ T ^ (n + 1) ⊔ F ((n + 1) * g - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (n + 1 + 1) * g = (n + 1) * g + g := by rw [add_mul, one_mul]
    have hTg : T ≤ F g := by simpa using hT 1
    have hgn : g ≤ (n + 1) * g := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans (Submodule.mul_le.2 fun x hx y hy => ?_)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨t, ht, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    have e1 : p * t ∈ T ^ (n + 1 + 1) := by rw [pow_succ]; exact Submodule.mul_mem_mul hp ht
    have e2 : p * c ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul (hT _ hp) hc))
    have e3 : q * t ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul hq (hTg ht)))
    have e4 : q * c ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul hq hc))
    rw [mul_add (p + q) t c, add_mul p q t, add_mul p q c]
    exact add_mem (add_mem (Submodule.mem_sup_left e1) (Submodule.mem_sup_right e3))
      (add_mem (Submodule.mem_sup_right e2) (Submodule.mem_sup_right e4))

end Abstract

section Ring

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]

private def shiftC (τL : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    MvPolynomial φ L →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (MvPolynomial.mapAlgHom Polynomial.CAlgHom).comp τL

private def shiftPoly (τL : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    Polynomial (MvPolynomial φ L) →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  Polynomial.eval₂AlgHom (shiftC τL) (C Polynomial.X) fun _ => Commute.all _ _

private def zShift (τL : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    MvPolynomial φ L →ₗ[K] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (LinearMap.mulLeft K (C Polynomial.X)).comp ((shiftC τL).restrictScalars K).toLinearMap

private def zSpan (τL : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (U : Submodule K (MvPolynomial φ L)) :
    Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) :=
  Submodule.span _ (U.map (zShift τL) : Set (MvPolynomial φ (Polynomial (MvPolynomial φ L))))

variable (τL : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L))

private theorem shiftC_apply (q : MvPolynomial φ L) : shiftC τL q = MvPolynomial.map Polynomial.C (τL q) := rfl

private theorem shiftPoly_C (q : MvPolynomial φ L) : shiftPoly τL (Polynomial.C q) = shiftC τL q := by
  simp [shiftPoly]

private theorem shiftPoly_monomial_one (q : MvPolynomial φ L) :
    shiftPoly τL (Polynomial.monomial 1 q) = C Polynomial.X * shiftC τL q := by
  simp [shiftPoly, mul_comm]

private theorem mem_zSpan {U : Submodule K (MvPolynomial φ L)} {q : MvPolynomial φ L} (hq : q ∈ U) :
    C Polynomial.X * shiftC τL q ∈ zSpan τL U :=
  Submodule.subset_span ⟨q, hq, rfl⟩

private theorem zSpan_fg {U : Submodule K (MvPolynomial φ L)} (hU : U.FG) : (zSpan τL U).FG := by
  obtain ⟨S, hS⟩ := hU.map (zShift τL)
  refine ⟨S, ?_⟩
  rw [zSpan, ← hS, Submodule.span_span_of_tower K]

variable (w : φ → ℕ) (g : ℕ)

private theorem exists_X_mem_fibreFiltration {U : Submodule K (MvPolynomial φ L)}
    (hU : Ideal.span (U : Set (MvPolynomial φ L)) = ⊤) :
    ∃ y, (C Polynomial.X : MvPolynomial φ (Polynomial (MvPolynomial φ L))) ∈ fibreFiltration w g (zSpan τL U) y := by
  classical
  have hbound : ∀ q : MvPolynomial φ (MvPolynomial φ L), ∃ y, WeightLe w q y :=
    fun q => ⟨q.support.sup (weight w), fun b hb => Finset.le_sup hb⟩
  let J : Ideal (MvPolynomial φ L) :=
    { carrier := {q | ∃ y, C Polynomial.X * shiftC τL q ∈ fibreFiltration w g (zSpan τL U) y}
      add_mem' := by
        rintro q q' ⟨y, hy⟩ ⟨y', hy'⟩
        refine ⟨y + y', ?_⟩
        rw [map_add, mul_add]
        exact add_mem (fibreFiltration_mono _ _ _ (Nat.le_add_right _ _) hy)
          (fibreFiltration_mono _ _ _ (Nat.le_add_left _ _) hy')
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c q ⟨y, hy⟩
        obtain ⟨y', hy'⟩ := hbound (τL c)
        refine ⟨y' + y, ?_⟩
        have e : C Polynomial.X * shiftC τL (c • q) = shiftC τL c * (C Polynomial.X * shiftC τL q) := by
          rw [smul_eq_mul, map_mul]; ring
        rw [e]
        exact fibreFiltration_mul _ _ _ _ _ (Submodule.mul_mem_mul (map_C_mem_fibreFiltration _ _ _ hy') hy) }
  have hUJ : Ideal.span (U : Set (MvPolynomial φ L)) ≤ J := by
    refine Ideal.span_le.2 fun q hq => ?_
    exact ⟨g, le_fibreFiltration _ _ _ (mem_zSpan τL hq)⟩
  obtain ⟨y, hy⟩ : (1 : MvPolynomial φ L) ∈ J := hUJ (hU ▸ Submodule.mem_top)
  exact ⟨y, by simpa using hy⟩

end Ring

section Relation

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]
  (τL : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (w : φ → ℕ) (g : ℕ)
  {U : Submodule K (MvPolynomial φ L)} (a : φ → ℕ)

private theorem shiftPoly_C_X_pow (v : φ) : shiftPoly τL (Polynomial.C (X v ^ a v)) =
    X v ^ a v + MvPolynomial.map Polynomial.C (τL (X v) ^ a v - X v ^ a v) := by
  rw [shiftPoly_C, shiftC_apply]
  simp only [map_pow, map_sub, MvPolynomial.map_X]
  ring

private theorem relationSpace_le_comap (hbox : ∀ v, a v * w v = g) (hlead : ∀ v, WeightLe w (τL (X v) - X v) (w v - 1)) :
    relationSpace U a ≤ ((fibreFiltration w g (zSpan τL U) g).restrictScalars K).comap ((shiftPoly τL).restrictScalars K).toLinearMap := by
  refine sup_le (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2 fun x hx => ?_)
  · rintro _ ⟨v, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
      AlgHom.coe_restrictScalars']
    rw [shiftPoly_C, shiftC_apply, map_pow]
    refine map_C_mem_fibreFiltration _ _ _ ?_
    have hw : WeightLe w (τL (X v)) (w v) := by
      have := weightLe_add w (weightLe_mono _ (hlead v) (Nat.sub_le _ _)) (weightLe_X w v)
      simpa using this
    have := weightLe_pow w hw (a v)
    rwa [hbox v] at this
  · simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
      AlgHom.coe_restrictScalars', LinearMap.coe_restrictScalars]
    rw [shiftPoly_monomial_one]
    exact le_fibreFiltration _ _ _ (mem_zSpan τL hx)

private theorem span_pow_le_comap (hbox : ∀ v, a v * w v = g) (hlead : ∀ v, WeightLe w (τL (X v) - X v) (w v - 1))
    (n : ℕ) : Submodule.span L (relationSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ n ≤
      ((fibreFiltration w g (zSpan τL U) (n * g)).restrictScalars L).comap (shiftPoly τL).toLinearMap := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply, map_one, zero_mul]
    simpa using map_C_mem_fibreFiltration w g (zSpan τL U) (weightLe_C w (1 : MvPolynomial φ L))
  | succ n ih =>
    rw [pow_succ, Submodule.mul_le]
    intro x hx y hy
    have hy' : shiftPoly τL y ∈ fibreFiltration w g (zSpan τL U) g :=
      (Submodule.span_le (p := ((fibreFiltration w g (zSpan τL U) g).restrictScalars L).comap (shiftPoly τL).toLinearMap)).2
        (fun z hz => by
          have := relationSpace_le_comap τL w g a hbox hlead hz
          simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
            AlgHom.coe_restrictScalars'] at this ⊢
          exact this) hy
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply, map_mul]
    rw [add_mul, one_mul]
    exact fibreFiltration_mul _ _ _ _ _ (Submodule.mul_mem_mul (ih hx) hy')

end Relation

section Power

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]
  (τL : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (w : φ → ℕ) (g : ℕ)
  {U : Submodule K (MvPolynomial φ L)} (a : φ → ℕ)

private theorem weightLe_shift_pow_sub (hg : 0 < g) (hbox : ∀ v, a v * w v = g)
    (hlead : ∀ v, WeightLe w (τL (X v) - X v) (w v - 1)) (v : φ) :
    WeightLe w (τL (X v) ^ a v - X v ^ a v) (g - 1) := by
  have hw : 0 < w v := Nat.pos_of_ne_zero fun h => by have := hbox v; rw [h, mul_zero] at this; omega
  have := weightLe_pow_sub_X_pow w v hw (hlead v) (a v)
  rwa [hbox v] at this

private theorem span_pow_succ_le_comap (hg : 0 < g) (hbox : ∀ v, a v * w v = g)
    (hlead : ∀ v, WeightLe w (τL (X v) - X v) (w v - 1)) (f₀ : MvPolynomial φ L) (h : φ → MvPolynomial φ L) (s : ℕ)
    (hs : Submodule.span L (relationSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
        Submodule.span L (relationSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
      ⨆ j ≤ s, Submodule.span L (relationSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ j)
    (I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial φ L)))) (hI0 : C Polynomial.X * shiftC τL f₀ ∈ I)
    (hIv : ∀ v, X v ^ a v + C Polynomial.X * shiftC τL (h v) ∈ I) :
    Submodule.span L (relationSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ fibreFiltration w g (zSpan τL U) ((s + 1) * g - 1)).restrictScalars L).comap
        (shiftPoly τL).toLinearMap := by
  have hV : Submodule.span L (insert (Polynomial.monomial 1 f₀)
      (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ fibreFiltration w g (zSpan τL U) (g - 1)).restrictScalars L).comap (shiftPoly τL).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | ⟨v, rfl⟩)
    · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply]
      rw [shiftPoly_monomial_one]
      exact Submodule.mem_sup_left hI0
    · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply]
      rw [map_add, shiftPoly_C_X_pow, shiftPoly_monomial_one]
      rw [show X v ^ a v + MvPolynomial.map Polynomial.C (τL (X v) ^ a v - X v ^ a v) +
          C Polynomial.X * shiftC τL (h v) = (X v ^ a v + C Polynomial.X * shiftC τL (h v)) +
          MvPolynomial.map Polynomial.C (τL (X v) ^ a v - X v ^ a v) by ring]
      exact Submodule.add_mem_sup (hIv v)
        (map_C_mem_fibreFiltration _ _ _ (weightLe_shift_pow_sub τL w g a hg hbox hlead v))
  refine hs.trans (sup_le ?_ (iSup₂_le fun j hj => ?_))
  · rw [Submodule.mul_le]
    intro x hx y hy
    have hx' := hV hx
    have hy' := span_pow_le_comap τL w g a hbox hlead s hy
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply] at hx' hy' ⊢
    rw [map_mul]
    obtain ⟨i, hi, e, he, hie⟩ := Submodule.mem_sup.1 hx'
    rw [← hie, add_mul i e]
    refine Submodule.add_mem_sup (I.mul_mem_right _ hi) ?_
    refine fibreFiltration_mono _ _ _ ?_ (fibreFiltration_mul _ _ _ _ _ (Submodule.mul_mem_mul he hy'))
    rw [add_mul s 1 g, one_mul]
    omega
  · intro x hx
    have := span_pow_le_comap τL w g a hbox hlead j hx
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply] at this ⊢
    refine Submodule.mem_sup_right (fibreFiltration_mono _ _ _ ?_ this)
    have := Nat.mul_le_mul_right g hj
    rw [add_mul s 1 g, one_mul]
    omega

private theorem relation_pow_le (hg : 0 < g) (hbox : ∀ v, a v * w v = g)
    (hlead : ∀ v, WeightLe w (τL (X v) - X v) (w v - 1)) (f₀ : MvPolynomial φ L) (h : φ → MvPolynomial φ L) (s : ℕ)
    (hs : Submodule.span L (relationSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
        Submodule.span L (relationSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
      ⨆ j ≤ s, Submodule.span L (relationSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ j)
    (I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial φ L)))) (hI0 : C Polynomial.X * shiftC τL f₀ ∈ I)
    (hIv : ∀ v, X v ^ a v + C Polynomial.X * shiftC τL (h v) ∈ I) :
    (Submodule.span (MvPolynomial φ L) (Set.range fun v => (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L)))) ⊔ zSpan τL U) ^ (s + 1) ≤
      I.restrictScalars (MvPolynomial φ L) ⊔ fibreFiltration w g (zSpan τL U) ((s + 1) * g - 1) := by
  let T : Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) := Submodule.span _
    ((Submodule.span L (relationSpace U a : Set (Polynomial (MvPolynomial φ L)))).map (shiftPoly τL).toLinearMap : Set _)
  have hTmem : ∀ y ∈ Submodule.span L (relationSpace U a : Set (Polynomial (MvPolynomial φ L))), shiftPoly τL y ∈ T :=
    fun y hy => Submodule.subset_span (Submodule.mem_map_of_mem hy)
  have hTpow : ∀ n, T ^ n ≤ fibreFiltration w g (zSpan τL U) (n * g) := by
    intro n
    refine (Submodule.span_pow _ _).le.trans ((Submodule.span_mono (Submodule.pow_subset_pow _)).trans ?_)
    rw [← Submodule.map_pow, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact span_pow_le_comap τL w g a hbox hlead n hy
  have hT1 : Submodule.span (MvPolynomial φ L) (Set.range fun v => (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L)))) ⊔ zSpan τL U ≤
      T ⊔ fibreFiltration w g (zSpan τL U) (g - 1) := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨v, rfl⟩
      have hY : (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L))) = shiftPoly τL (Polynomial.C (X v ^ a v)) -
          MvPolynomial.map Polynomial.C (τL (X v) ^ a v - X v ^ a v) := by
        rw [shiftPoly_C_X_pow]; ring
      simp only [SetLike.mem_coe]
      rw [hY]
      exact Submodule.sub_mem_sup (hTmem _ (Submodule.subset_span (Submodule.mem_sup_left
        (Submodule.subset_span ⟨v, rfl⟩))))
        (map_C_mem_fibreFiltration _ _ _ (weightLe_shift_pow_sub τL w g a hg hbox hlead v))
    · rintro _ ⟨q, hq, rfl⟩
      refine Submodule.mem_sup_left ?_
      have e : zShift (K := K) τL q = shiftPoly τL (Polynomial.monomial 1 q) := by
        rw [shiftPoly_monomial_one]; rfl
      rw [e]
      exact hTmem _ (Submodule.subset_span (Submodule.mem_sup_right (Submodule.mem_map_of_mem hq)))
  have hT3 : T ^ (s + 1) ≤ I.restrictScalars (MvPolynomial φ L) ⊔ fibreFiltration w g (zSpan τL U) ((s + 1) * g - 1) := by
    refine (Submodule.span_pow _ _).le.trans ((Submodule.span_mono (Submodule.pow_subset_pow _)).trans ?_)
    rw [← Submodule.map_pow, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact span_pow_succ_le_comap τL w g a hg hbox hlead f₀ h s hs I hI0 hIv hy
  calc _ ≤ (T ⊔ fibreFiltration w g (zSpan τL U) (g - 1)) ^ (s + 1) := pow_le_pow_left' hT1 _
    _ ≤ T ^ (s + 1) ⊔ fibreFiltration w g (zSpan τL U) ((s + 1) * g - 1) :=
      sup_pow_succ_le T _ g hg (fibreFiltration_mul _ _ _) (fibreFiltration_mono _ _ _) hTpow s
    _ ≤ _ := sup_le hT3 le_sup_right

end Power

theorem monicRelationOf : MonicRelationOf := by
  intro hdep hnorm σ φ K _ _ _ _ w f τ U a γ g hFD
  classical
  have hg : 0 < g := lt_of_le_of_lt (Nat.zero_le _) hFD.lt
  have ha : ∀ v, a v ≠ 0 := fun v h => by have := hFD.box v; rw [h, zero_mul] at this; omega
  obtain ⟨f₁, hf₁, h₁, s, hh₁, hs⟩ := exists_relationSpace_pow_le (K := K) (L := BaseField f K) hdep hnorm
    (U.map (toFibre f).toLinearMap) (hFD.fg.map _) a ha
  obtain ⟨f₀, hf₀, rfl⟩ := Submodule.mem_map.1 hf₁
  choose h hh hhe using fun v => Submodule.mem_map.1 (hh₁ v)
  simp only [AlgHom.toLinearMap_apply] at hs hhe
  have hlift : ∀ Q, liftFibre f (shifted τ Q) = C Polynomial.X * shiftC (shiftExt f τ) (toFibre f Q) := by
    intro Q
    rw [shiftC_apply, shiftExt_toFibre f τ hFD.shift.base]
    simp only [liftFibre, shifted, map_mul, MvPolynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_X,
      MvPolynomial.map_map]
    rw [show (Polynomial.mapRingHom (toFibre f (K := K)).toRingHom).comp Polynomial.C =
        Polynomial.C.comp (toFibre f (K := K)).toRingHom from RingHom.ext fun x => Polynomial.map_C _]
  have hlead : ∀ v, WeightLe (w ∘ f) (shiftExt f τ (X v) - X v) ((w ∘ f) v - 1) := by
    intro v β hβ
    have h1 : shiftExt f τ (X v) - X v = MvPolynomial.map (toFibre f (K := K)).toRingHom (τ (X (f v)) - X v) := by
      simp [shiftExt, map_sub]
    rw [h1] at hβ
    have := hFD.shift.lead v β (MvPolynomial.support_map_subset _ _ hβ)
    simp only [Function.comp_apply]
    omega
  have hspan : Ideal.span ((U.map (toFibre f).toLinearMap : Submodule K (MvPolynomial φ (BaseField f K))) :
      Set (MvPolynomial φ (BaseField f K))) = ⊤ := by
    obtain ⟨R, hR, hR0, hRs⟩ := hFD.meets
    refine Ideal.eq_top_of_isUnit_mem _ ?_ (isUnit_toFibre f hR0 hRs)
    rw [Submodule.map_coe, AlgHom.coe_toLinearMap, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ hR
  let G : Set (MvPolynomial φ (Polynomial (MvPolynomial σ K))) :=
    insert (shifted τ f₀) (Set.range fun v => X v ^ a v + shifted τ (h v))
  have hI0 : C Polynomial.X * shiftC (shiftExt f τ) (toFibre f f₀) ∈ Ideal.span (liftFibre f '' G) := by
    rw [← hlift]
    exact Ideal.subset_span ⟨_, Set.mem_insert _ _, rfl⟩
  have hIv : ∀ v, X v ^ a v + C Polynomial.X * shiftC (shiftExt f τ) (h₁ v) ∈ Ideal.span (liftFibre f '' G) := by
    intro v
    rw [← hhe v, ← hlift]
    have e : liftFibre f (X v ^ a v + shifted τ (h v)) = X v ^ a v + liftFibre f (shifted τ (h v)) := by
      simp [liftFibre]
    rw [← e]
    exact Ideal.subset_span ⟨_, Set.mem_insert_of_mem _ ⟨v, rfl⟩, rfl⟩
  obtain ⟨p, hp, hpI⟩ := exists_monic_mem_of_fibreFiltration (w ∘ f) g _ a s _ hg hFD.box
    (zSpan_fg (shiftExt f τ) (hFD.fg.map _))
    (relation_pow_le (shiftExt f τ) (w ∘ f) g a hg hFD.box hlead _ h₁ s hs _ hI0 hIv)
    (exists_X_mem_fibreFiltration (shiftExt f τ) (w ∘ f) g hspan)
  obtain ⟨M, hM0, hMs, hMI⟩ := exists_of_monic_mem_span_liftFibre f G p hp hpI
  exact ⟨f₀, hf₀, h, M, hh, hM0, hMs, hMI⟩

end AbcNumberFields.Elimination
