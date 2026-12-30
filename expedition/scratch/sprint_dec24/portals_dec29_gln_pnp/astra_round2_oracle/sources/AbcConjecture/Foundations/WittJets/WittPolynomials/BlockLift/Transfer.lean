module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.BlockLift.Towers

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.BlockLift
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A E : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A] [Ring E] [Algebra K E]

def fam {t : Mon dep →₀ E} (ht : IsRep p K t) (f : A →ₐ[K] E) : Fam K A (ι → ℕ) where
  G S := (piece p K t S).comap f.toLinearMap
  mono h := Submodule.comap_mono (Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, h _ hI, e⟩)
  one h := Submodule.subset_span ⟨0, by rwa [tw_zero], by simp [ht.zero]⟩
  mul h x y hx hy := by simpa using ht.mul_mem h hx hy

theorem mem_fam {t : Mon dep →₀ E} (ht : IsRep p K t) {f : A →ₐ[K] E} {S : (ι → ℕ) → Prop} {x : A} :
    x ∈ (fam ht f).G S ↔ f x ∈ piece p K t S := Iff.rfl

variable [CharP K p] {D : ℕ} {t : Mon (blockOrder dep) →₀ E} {f : A →ₐ[K] E}

theorem exists_blk (hc : IsArtinHasseCoeff p c) (ht : IsRep p K t)
    (hcut : ∀ I (β : Var dep), p ^ (D + β.1.2 + 1) ≤ tw p I β → t I = 0) (hf : Function.Injective f)
    {T : O A (blockOrder dep)} (hT : IsWittGroupCharacter p T) (hcoeff : ∀ I, f (T.coeff I) = t I)
    (hval : ∀ y : Pt p (Var dep) K, f (ev A (blockOrder dep) (Pt.map (algebraMap K A) y) T) = val t y) :
    ∃ n M, Blk p (fam ht f) D n ∧ (∀ β : Var dep, D + β.1.2 + 1 ≤ M) ∧ ∀ z : Var dep → ℤ, val t (auxiliaryPoint p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, truncArtinHassePairing c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun β : Var dep => D + β.1.2 + 1
  obtain ⟨n, h1, h2, h3⟩ := hT.exists_gen hc K M fun I β hI => hf (by
    rw [hcoeff, map_zero, hcut I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hM β)).trans hI)])
  refine ⟨n, M, ⟨fun β i => ?_, h2, fun β x hx => hf ?_⟩, hM, fun z => ?_⟩
  · refine (Submodule.span_le.2 ?_ : coeffSpanOfDegree p K T _ ≤ _) (h1 β i)
    rintro _ ⟨I, hI, rfl⟩
    exact (mem_fam ht).2 (Submodule.subset_span ⟨I, hI, hcoeff I⟩)
  · have hb : piece p K t (fun w => p ^ (D + β.1.2 + 1) ≤ w β) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact hcut I β hI
    rw [map_zero]
    exact hb ((mem_fam ht).1 hx)
  · rw [← hval, Pt.map_integerPoint, h3, map_prod (ev A _ _)]
    refine congrArg f (Finset.prod_congr rfl fun β _ => ?_)
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => ev_fac_int (p_eq_zero K) z β i _

omit [CharP K p] in
theorem mem_iSup_cellGr {ht : IsRep p K t} {S : Mon dep → Prop} {x : A}
    (hx : x ∈ ((fam ht f).comap (shift p D)).G S) : f x ∈ ⨆ s ∈ {s | S s}, cellGr p K D t s := by
  refine (Submodule.span_le.2 ?_ : piece p K t _ ≤ _) ((mem_fam ht).1 hx)
  rintro _ ⟨I, ⟨s, hs, hI⟩, rfl⟩
  exact le_iSup₂_of_le (f := fun s (_ : s ∈ {s | S s}) => cellGr p K D t s) s hs le_rfl
    (Submodule.subset_span ⟨I, congrFun hI, rfl⟩)

theorem lift_of_tower (hc : IsArtinHasseCoeff p c) {ht : IsRep p K t} {n : Var dep → ℕ → A} (h : Blk p (fam ht f) D n) {M' : ℕ}
    {ν : ι → ℕ → A} (g : TowerGenerators p c (fam ht f) D n M' ν) {M : ℕ} (hM : ∀ β : Var dep, D + β.1.2 + 1 ≤ M)
    (hval : ∀ z : Var dep → ℤ, val t (auxiliaryPoint p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, truncArtinHassePairing c (β.1.2 + 1) (z β : WittVector p A) (n β i))) :
    Lift p K D t (ePt p dep c K) (f.comp (aeval fun β : Var dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)))
      fun β => f (n β D) where
  nu_mem β := by
    refine (mem_fam ht).1 ((fam ht f).mono ?_ (h.mem_shift β 0))
    rintro _ ⟨_, rfl, rfl⟩ γ
    rfl
  lead a L hL hL' := by
    have e : (L.map fun β => f (n β D) ^ a β).prod = f (∏ β, n β D ^ a β) := by
      rw [← Finset.eq_univ_of_forall (s := L.toFinset) fun β => List.mem_toFinset.2 (hL' β),
        List.prod_toFinset _ hL, map_list_prod, List.map_map]
      simp [Function.comp_def]
    rw [e, AlgHom.comp_apply, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp), ← map_sub]
    exact mem_iSup_cellGr (g.lead h hc a)
  point z := by
    have hR : AddRel fun u w : Var dep → ℕ => ∀ β, w β ≤ u β :=
      ⟨fun _ => le_rfl, fun _ _ _ _ h h' β => add_le_add (h β) (h' β)⟩
    refine ⟨f (∏ β, corr p c D n β (z β.1.1)), (mem_fam ht).1 ?_, ?_⟩
    · have := (fam ht f).prod_mem hR Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2)))
        (x := fun β => corr p c D n β (z β.1.1)) fun β _ => (fam ht f).mono (fun w hw γ => by
          by_cases e : γ = β
          · simpa [e] using hw.1
          · simp [hw.2 γ e]) (h.correction_mem_G_weight_le hc β _)
      rwa [Finset.univ_sum_single fun β : Var dep => 2 * p ^ (D + β.1.2)] at this
    · have e : aeval (fun β : Var dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)) (ePt p dep c K z) =
          ∏ β : Var dep, truncArtinHassePairing c (dep β.1.1) (z β.1.1 : WittVector p A) (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) := by
        rw [ePt, map_prod]
        refine Finset.prod_congr rfl fun β _ => ?_
        rw [← RingHom.coe_coe, map_truncArtinHassePairing, auxiliaryPoint, map_intCast, RingHom.coe_coe, aeval_X]
      rw [hval, ← map_mul, ← Finset.prod_mul_distrib, AlgHom.comp_apply, e, ← map_sub,
        Finset.prod_congr rfl fun β _ => h.prod_mul_correction_eq_prod_artinHasse hc β (z β.1.1) (hM β)]
      exact (mem_fam ht).1 (g.point h hc z)
  top β := by
    obtain ⟨q, hq, hq'⟩ := h.prod_top hc β
    refine ⟨f (corr p c D n β ((p : ℤ) ^ β.1.2)), (mem_fam ht).1 (h.correction_mem_G_weight_le hc β _), q, hq, ?_⟩
    rw [hval, Finset.prod_eq_single β, ← map_mul, Pi.single_eq_same, h.prod_mul_correction_eq_prod_artinHasse hc β _ (hM β), hq',
      ← map_pow, Polynomial.aeval_algHom_apply]
    · intro γ _ hγ
      rw [Pi.single_eq_of_ne hγ, Int.cast_zero]
      exact Finset.prod_eq_one fun i _ => truncArtinHassePairing_zero_left hc.zero _ _
    · exact fun hβ => absurd (Finset.mem_univ β) hβ

end AbcFoundations.WittJets.WittPolynomials.BlockLift
