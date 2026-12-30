module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.ChainAdditivity
import AbcConjecture.Foundations.Heights.PlaceIncrements.Limits
import AbcConjecture.Foundations.WittJets.LiouvillePoints.RelativeLengths.OnePrime

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AbcFoundations.Heights
open HCone ValLat

namespace Setup
variable {R : Regime} {S : Setup R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.SubobjectSeq}
variable {u : ℕ → ℕ} {g : ℝ}

section Index
variable {m : ℕ} {φ : ℝ} {U U' U'' : S.A.M.Sub Unit}

private theorem log_mul_eq_sum (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ supp m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

private theorem sum_log_le {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

private theorem exponent_nonneg (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

theorem lenAt_nonneg : 0 ≤ S.lenAt m φ U U' :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

theorem lenAt_le (hφ : 0 ≤ φ) : S.lenAt m φ U U' ≤ Real.log m * φ * rel U U' := by
  rw [log_mul_eq_sum]
  exact sum_log_le fun ℓ => WindowLength.windowLengthAtPrime_le ℓ (exponent_nonneg hφ ℓ) U U'

theorem lenAt_tri (hφ : 0 ≤ φ) : S.lenAt m φ U U'' ≤ S.lenAt m φ U U' + S.lenAt m φ U' U'' := by
  simp only [lenAt, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_le fun ℓ => WindowLength.windowLengthAtPrime_triangle ℓ (exponent_nonneg hφ ℓ) U U' U''

theorem lenAt_sup (hφ : 0 ≤ φ) (h : S.A.Word U) (h' : S.A.Word U') : S.lenAt m φ (U ⊔ U') U'' ≤
    S.lenAt m φ U U'' + S.lenAt m φ U' U'' + ∑ ℓ ∈ supp m, Real.log ℓ * S.A.supDef ℓ U U' := by
  simp only [lenAt, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_le fun ℓ => WindowLength.windowLengthAtPrime_sup ℓ S.d (exponent_nonneg hφ ℓ) h h' U''

theorem lenAt_inf (hφ : 0 ≤ φ) (h : S.A.Word U) (h' : S.A.Word U') : S.lenAt m φ U'' (U ⊓ U') ≤
    S.lenAt m φ U'' U + S.lenAt m φ U'' U' + ∑ ℓ ∈ supp m, Real.log ℓ * S.A.supDef ℓ U U' := by
  simp only [lenAt, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_le fun ℓ => WindowLength.windowLengthAtPrime_inf ℓ S.d (exponent_nonneg hφ ℓ) h h' U''

theorem sub_lenAt_le (hφ : 0 ≤ φ) (h : S.A.Word U) (h' : S.A.Word U') :
    Real.log m * φ * rel U U' - S.lenAt m φ U U' ≤ ∑ ℓ ∈ supp m, Real.log ℓ * S.A.supDef ℓ U U' := by
  rw [sub_le_iff_le_add', log_mul_eq_sum]
  simp only [lenAt, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_le fun ℓ => WindowLength.mul_rel_le ℓ S.d (exponent_nonneg hφ ℓ) h h'

private theorem log_mul_supDef_nonneg (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ * S.A.supDef ℓ U U' :=
  mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

theorem sum_supDef_le (h : S.A.Word U) (h' : S.A.Word U') (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * S.A.supDef ℓ U U' ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.supDef ℓ U U' :=
  (WindowLength.summable_supDef S.d h h').sum_le_tsum s fun ℓ _ => log_mul_supDef_nonneg ℓ

private theorem sum_sub_lenAt_le (h : S.A.Word U) (h' : S.A.Word U') {ι : Type} [Fintype ι] {m : ι → ℕ} {φ : ι → ℝ}
    (hφ : ∀ f, 0 ≤ φ f) (hm : Pairwise fun f f' => Nat.Coprime (m f) (m f')) :
    ∑ f, (Real.log (m f) * φ f * rel U U' - S.lenAt (m f) (φ f) U U') ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.supDef ℓ U U' := by
  classical
  have disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => supp (m f) := fun f _ f' _ ne =>
    Finset.disjoint_left.2 fun ℓ hℓ hℓ' => Finset.disjoint_left.1 (hm ne).disjoint_primeFactors
      (Finset.mem_subtype.1 hℓ) (Finset.mem_subtype.1 hℓ')
  refine (Finset.sum_le_sum fun f _ => sub_lenAt_le (hφ f) h h').trans ?_
  rw [← Finset.sum_biUnion disj]
  exact sum_supDef_le h h' _

end Index

private theorem scale_pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) * R.J i :=
  S.one_le_scales.mono fun _ h => mul_pos (zero_lt_one.trans_le h.1) (zero_lt_one.trans_le h.2)

private theorem level_nonneg (hg : 0 ≤ g) (i : ℕ) : 0 ≤ g * S.lam i := mul_nonneg hg (Nat.cast_nonneg _)

private theorem le_of_scaled {f f' : ℕ → ℝ} {a a' : ℝ}
    (h : Tendsto (fun i => f i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a))
    (h' : Tendsto (fun i => f' i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a'))
    (le : ∀ᶠ i in (R.U : Filter ℕ), f i ≤ f' i) : a ≤ a' :=
  le_of_tendsto_of_tendsto h h' <| by
    filter_upwards [le, S.scale_pos] with i hi pos using div_le_div_of_nonneg_right hi pos.le

private theorem tendsto_bound (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (g : ℝ) (T T' : S.SubobjectSeq) :
    Tendsto (fun i => Real.log (u i) * (g * S.lam i) * rel (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ)
      (𝓝 ((LimitPlaceIndex.fin u).depth R * g * rel (S.cls T) (S.cls T'))) := by
  refine ((hu.tendsto_depth.mul_const g).mul (S.ultra.tendsto_rel T T')).congr' ?_
  filter_upwards [S.one_le_scales] with i ⟨h₁, h₂⟩
  simp only [LimitPlaceIndex.u]
  field_simp

theorem tendsto_len (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (hg : 0 ≤ g) (T T' : S.SubobjectSeq) : Tendsto
    (fun i => S.lenAt (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 (S.len u g T T')) := by
  refine tendsto_ultralimit_of_bounded R.U (C := (LimitPlaceIndex.fin u).depth R * g * rel (S.cls T) (S.cls T') + 1) ?_
  filter_upwards [(tendsto_bound hu g T T').eventually_le_const (lt_add_one _), S.scale_pos] with i hi pos
  rw [abs_of_nonneg (div_nonneg lenAt_nonneg pos.le)]
  exact (div_le_div_of_nonneg_right (lenAt_le (level_nonneg hg i)) pos.le).trans hi

theorem len_le (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (hg : 0 ≤ g) (T T' : S.SubobjectSeq) :
    S.len u g T T' ≤ (LimitPlaceIndex.fin u).depth R * g * rel (S.cls T) (S.cls T') :=
  le_of_scaled (tendsto_len hu hg T T') (tendsto_bound hu g T T') (.of_forall fun i => lenAt_le (level_nonneg hg i))

theorem len_tri (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (hg : 0 ≤ g) (T T' T'' : S.SubobjectSeq) :
    S.len u g T T'' ≤ S.len u g T T' + S.len u g T' T'' :=
  le_of_scaled (tendsto_len hu hg T T'')
    (((tendsto_len hu hg T T').add (tendsto_len hu hg T' T'')).congr fun _ => (add_div _ _ _).symm)
    (.of_forall fun i => lenAt_tri (level_nonneg hg i))

theorem len_congr (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (hg : 0 ≤ g) {V V' : S.SubobjectSeq} (e : S.cls T = S.cls V) (e' : S.cls T' = S.cls V') :
    S.len u g T T' = S.len u g V V' := by
  have key : ∀ {T T' V V' : S.SubobjectSeq}, S.cls T = S.cls V → S.cls T' = S.cls V' → S.len u g T T' ≤ S.len u g V V' :=
    fun {T T' V V'} e e' => by
      have h₁ := len_le hu hg T V
      have h₂ := len_le hu hg V' T'
      rw [rel_of_le e.le, mul_zero] at h₁
      rw [rel_of_le e'.ge, mul_zero] at h₂
      linarith [len_tri hu hg T V T', len_tri hu hg V V' T']
  exact (key e e').antisymm (key e.symm e'.symm)

theorem Tm.len_sup (h : S.Tm T) (h' : S.Tm T') (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (hg : 0 ≤ g) (V : S.SubobjectSeq) :
    S.len u g (T ⊔ T') V ≤ S.len u g T V + S.len u g T' V + S.iota T T' :=
  le_of_scaled (tendsto_len hu hg (T ⊔ T') V)
    ((((tendsto_len hu hg T V).add (tendsto_len hu hg T' V)).add (h.tendsto_iota h')).congr fun _ => by
      rw [← add_div, ← add_div])
    (.of_forall fun i => (lenAt_sup (level_nonneg hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (sum_supDef_le (h.word i) (h'.word i) _)))

theorem Tm.len_inf (h : S.Tm T) (h' : S.Tm T') (hu : (LimitPlaceIndex.fin u).IsAdmissiblePlace R) (hg : 0 ≤ g) (V : S.SubobjectSeq) :
    S.len u g V (T ⊓ T') ≤ S.len u g V T + S.len u g V T' + S.iota T T' :=
  le_of_scaled (tendsto_len hu hg V (T ⊓ T'))
    ((((tendsto_len hu hg V T).add (tendsto_len hu hg V T')).add (h.tendsto_iota h')).congr fun _ => by
      rw [← add_div, ← add_div])
    (.of_forall fun i => (lenAt_inf (level_nonneg hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (sum_supDef_le (h.word i) (h'.word i) _)))

theorem Tm.sum_sub_len_le (h : S.Tm T) (h' : S.Tm T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ}
    (hu : ∀ f, (LimitPlaceIndex.fin (u f)).IsAdmissiblePlace R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (LimitPlaceIndex.fin (u f)).Disj R (.fin (u f'))) :
    ∑ f, ((LimitPlaceIndex.fin (u f)).depth R * g f * rel (S.cls T) (S.cls T') - S.len (u f) (g f) T T') ≤ S.iota T T' := by
  have coprime : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun f f' => Nat.Coprime (u f i) (u f' i) :=
    eventually_all.2 fun f => eventually_all.2 fun f' => eventually_all.2 fun ne => hd ne
  have lim := tendsto_finsetSum Finset.univ fun f _ =>
    (tendsto_bound (hu f).1 (g f) T T').sub (tendsto_len (hu f).1 (hu f).2 T T')
  simp only [← sub_div, ← Finset.sum_div] at lim
  exact le_of_scaled lim (h.tendsto_iota h') (coprime.mono fun i hi =>
    sum_sub_lenAt_le (h.word i) (h'.word i) (fun f => level_nonneg (hu f).2 i) hi)

end Setup
end AbcFoundations.Heights
