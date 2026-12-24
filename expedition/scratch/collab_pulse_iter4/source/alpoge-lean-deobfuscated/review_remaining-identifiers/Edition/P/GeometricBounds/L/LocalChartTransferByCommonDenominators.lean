/- Reading edition
Places finitely many local ring elements in one principal localization and extends
differential spanning from generators to transfer local chart data.
-/

import P.GeometricBounds.L.LogFormReductionAssembly

namespace ArithmeticCore.MilnorWood2.ArithmeticModel

open ArithmeticCore.V.SchemeSetting2

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma mem_localization_set_of_mem {A : Subalgebra k K} (q : PrimeSpectrum A) {x : K} (hx : x ∈ A) :
    x ∈ localizationSet A q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), by simpa using hx⟩

private lemma add_mem_localization_set {A : Subalgebra k K} (q : PrimeSpectrum A) {x y : K}
    (hx : x ∈ localizationSet A q) (hy : y ∈ localizationSet A q) : x + y ∈ localizationSet A q := by
  obtain ⟨s, hs, hsx⟩ := hx
  obtain ⟨t, ht, hMemT⟩ := hy
  refine ⟨s * t, fun h => (q.isPrime.mem_or_mem h).elim hs ht, ?_⟩
  have h : ((s * t : A) : K) * (x + y) = (t : K) * ((s : K) * x) + (s : K) * ((t : K) * y) := by
    push_cast
    ring
  rw [h]
  exact A.add_mem (A.mul_mem t.2 hsx) (A.mul_mem s.2 hMemT)

private lemma mul_mem_localization_set_of_mem {A : Subalgebra k K} (q : PrimeSpectrum A) {a x : K} (ha : a ∈ A)
    (hx : x ∈ localizationSet A q) : a * x ∈ localizationSet A q := by
  obtain ⟨s, hs, hsx⟩ := hx
  exact ⟨s, hs, by rw [mul_left_comm]; exact A.mul_mem ha hsx⟩

private lemma coe_ne_zero_of_not_mem_prime2 {A : Subalgebra k K} (q : PrimeSpectrum A) {s : A}
    (hs : s ∉ q.asIdeal) : (s : K) ≠ 0 := fun h =>
  hs (by rw [show s = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)

private lemma exists_common_principal_localization (hA : PrincipalLocalizationFacts) {A : Subalgebra k K}
    (q : PrimeSpectrum A) {ι : Type} [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ localizationSet A q) :
    ∃ s : A, s ∉ q.asIdeal ∧ ∀ i, f i ∈ adjoinInv A s := by
  classical
  choose b hb hbf using hf
  have hProdNotMem : (∏ i, b i) ∉ q.asIdeal := fun h => by
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := q.isPrime)).1 h
    exact hb i hi
  refine ⟨∏ i, b i, hProdNotMem, fun i => ?_⟩
  refine ((hA k K A _ (∏ i, b i).2 (coe_ne_zero_of_not_mem_prime2 q hProdNotMem)).1 (f i)).2 ⟨1, ?_⟩
  rw [pow_one, ← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i), Subalgebra.coe_mul,
    mul_comm ((b i : A) : K), mul_assoc]
  exact A.mul_mem (SetLike.coe_mem _) (hbf i)

private lemma differential_span_of_mem_adjoin {S : Subalgebra k K} {n : ℕ} (z : Fin n → K)
    {T : Set K} (hTS : Algebra.adjoin k T ≤ S)
    (hT : ∀ t ∈ T, ∃ c : Fin n → K, (∀ i, c i ∈ S) ∧
      KaehlerDifferential.D k K t = ∑ i, c i • KaehlerDifferential.D k K (z i))
    {x : K} (hx : x ∈ Algebra.adjoin k T) : ∃ c : Fin n → K, (∀ i, c i ∈ S) ∧
      KaehlerDifferential.D k K x = ∑ i, c i • KaehlerDifferential.D k K (z i) := by
  induction hx using Algebra.adjoin_induction with
  | mem t ht => exact hT t ht
  | algebraMap r => exact ⟨0, fun _ => S.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hcEq13⟩ := hx
    obtain ⟨c', hc', hcPrimeSpec2⟩ := hy
    exact ⟨c + c', fun i => S.add_mem (hc i) (hc' i), by
      simp [hcEq13, hcPrimeSpec2, add_smul, Finset.sum_add_distrib]⟩
  | mul x y hxm hyMem47 hx hy =>
    obtain ⟨c, hc, hcEq13⟩ := hx
    obtain ⟨c', hc', hcPrimeSpec2⟩ := hy
    refine ⟨fun i => x * c' i + y * c i,
      fun i => S.add_mem (S.mul_mem (hTS hxm) (hc' i)) (S.mul_mem (hTS hyMem47) (hc i)), ?_⟩
    rw [Derivation.leibniz, hcEq13, hcPrimeSpec2, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_smul, mul_smul, mul_smul]

theorem monomial_chart_localization_of_fg : LocalizationTransferReduction := by
  intro hA k K _ _ _ n d y A q z a hfg hL
  classical
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hfg
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨G, hG⟩ := hfg
  have hLocalize : ∀ x ∈ A, x ∈ localizationSet A q := fun x hx => mem_localization_set_of_mem q hx
  have hGMem : ∀ g : G, (g : K) ∈ A := fun g => hG ▸ Algebra.subset_adjoin g.2
  choose c hcLarge hcEq13 using fun g : G => hL.span g (hLocalize _ (hGMem g))
  let m : Fin n → K := fun i => (∏ j ∈ Finset.univ.erase i, z j) / z i
  let J : Fin n → Ideal A := fun i =>
    { carrier := {x | (x : K) * m i ∈ localizationSet A q}
      add_mem' := fun {x y} hx hy => by
        simpa only [Set.mem_ofPred_eq, Subalgebra.coe_add, add_mul] using add_mem_localization_set q hx hy
      zero_mem' := by simpa using hLocalize 0 A.zero_mem
      smul_mem' := fun r x hx => by
        simpa only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, mul_assoc] using
          mul_mem_localization_set_of_mem q r.2 hx }
  choose generators14 hSpanEq56 using fun i => IsNoetherian.noetherian (J i)
  have hQuotientMem2 : ∀ i, ∀ g ∈ generators14 i, (g : K) / z i ∈ localizationSet A q := fun i g hg => by
    have hgMem : g ∈ J i := hSpanEq56 i ▸ Ideal.subset_span hg
    exact hL.coprime i g (hLocalize _ g.2) (by rw [mul_div_assoc]; exact hgMem)
  obtain ⟨l, hl, hLMem, hDeg, hmono⟩ := hL.monomial
  let f : Fin n ⊕ (G × Fin n) ⊕ (Σ i, generators14 i) ⊕ Fin d ⊕ Bool → K :=
    Sum.elim z (Sum.elim (fun p => c p.1 p.2) (Sum.elim (fun p => (p.2 : K) / z p.1)
      (Sum.elim (fun j => y j / y l) fun b => cond b
        (pairwiseDiffProduct (fun j => y j / y l) / ∏ i, z i ^ a i) ((∏ i, z i ^ a i) / pairwiseDiffProduct fun j => y j / y l))))
  have hf : ∀ x, f x ∈ localizationSet A q := by
    rintro (i | ⟨g, i⟩ | ⟨i, g⟩ | j | (_ | _))
    · exact (hL.mem i).1
    · exact hcLarge g i
    · exact hQuotientMem2 i g g.2
    · exact hLMem j
    · exact hmono
    · exact hDeg
  obtain ⟨s, hsq, hs⟩ := exists_common_principal_localization hA q f hf
  have hs0 : (s : K) ≠ 0 := coe_ne_zero_of_not_mem_prime2 q hsq
  have hAProp := (hA k K A s s.2 hs0).1
  have hLocalMem : ∀ x ∈ A, x ∈ adjoinInv A s := fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
  have hinv : (s : K)⁻¹ ∈ adjoinInv A s := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hExpand : ∀ x ∈ A, ∃ e : Fin n → K, (∀ i, e i ∈ adjoinInv A s) ∧
      KaehlerDifferential.D k K x = ∑ i, e i • KaehlerDifferential.D k K (z i) := by
    intro x hx
    rw [← hG] at hx
    refine differential_span_of_mem_adjoin z (by rw [hG]; exact fun x hx => hLocalMem x hx)
      (fun t ht => ⟨c ⟨t, ht⟩, fun i => hs (.inr (.inl (⟨t, ht⟩, i))), hcEq13 ⟨t, ht⟩⟩) hx
  refine ⟨s, hsq, ⟨fun i => ⟨hs (.inl i), (hL.mem i).2⟩, fun w hw => ?_, fun i w hw hW => ?_,
    ⟨l, hl, fun j => hs (.inr (.inr (.inr (.inl j)))), hs (.inr (.inr (.inr (.inr true)))),
      hs (.inr (.inr (.inr (.inr false))))⟩⟩⟩
  · refine differential_span_of_mem_adjoin z le_rfl ?_ hw
    rintro t (rfl | ht)
    · obtain ⟨e, he, hEq⟩ := hExpand s s.2
      refine ⟨fun i => -((s : K)⁻¹ ^ 2) * e i,
        fun i => mul_mem (neg_mem (pow_mem hinv 2)) (he i), ?_⟩
      rw [Derivation.leibniz_inv, hEq, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_smul _ _ _).symm
    · exact hExpand t ht
  · obtain ⟨e, he⟩ := (hAProp w).1 hw
    obtain ⟨e', hPowMem⟩ := (hAProp _).1 hW
    have hPowMul : (s : K) ^ (e + e') * w ∈ A := by
      rw [pow_add, mul_comm ((s : K) ^ e), mul_assoc]
      exact A.mul_mem (A.pow_mem s.2 e') he
    let u : A := ⟨(s : K) ^ (e + e') * w, hPowMul⟩
    have hu : u ∈ J i := by
      show (s : K) ^ (e + e') * w * m i ∈ localizationSet A q
      refine hLocalize _ ?_
      have h : (s : K) ^ (e + e') * w * m i =
          (s : K) ^ e * ((s : K) ^ e' * (w * (∏ j ∈ Finset.univ.erase i, z j) / z i)) := by
        simp only [m]
        ring
      rw [h]
      exact A.mul_mem (A.pow_mem s.2 e) hPowMem
    rw [← hSpanEq56 i] at hu
    have key : ∀ x ∈ Ideal.span (generators14 i : Set A), (x : K) / z i ∈ adjoinInv A s := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact hs (.inr (.inr (.inl ⟨i, x, hx⟩)))
      | zero => simp
      | add x y _ _ hx hy => simpa only [Subalgebra.coe_add, add_div] using add_mem hx hy
      | smul r x _ hx =>
        simpa only [smul_eq_mul, Subalgebra.coe_mul, mul_div_assoc] using mul_mem (hLocalMem _ r.2) hx
    have hw' : w / z i = ((s : K)⁻¹) ^ (e + e') * ((u : K) / z i) := by
      show w / z i = ((s : K)⁻¹) ^ (e + e') * ((s : K) ^ (e + e') * w / z i)
      rw [mul_div_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs0, one_pow, one_mul]
    rw [hw']
    exact mul_mem (pow_mem hinv _) (key u hu)

end ArithmeticCore.MilnorWood2.ArithmeticModel
