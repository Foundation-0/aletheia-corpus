module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.PrimitiveElement
public import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.PolynomialSizes

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Fibre
open MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities.BoundedLaws
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open Fintype (card)

namespace GenericRelation

theorem eq_zero_of_map {ι K L : Type} [Fintype ι] [Field K] [Field L] (ψ : K →+* L) (T : Finset ι)
    (A : ι → ι → K) (hA : ∀ v : ι → K, (∀ l ∈ T, v l = 0) → (∀ i ∉ T, ∑ l, v l * A i l = 0) → v = 0)
    (w : ι → L) (hT : ∀ l ∈ T, w l = 0) (hw : ∀ i ∉ T, ∑ l, w l * ψ (A i l) = 0) : w = 0 := by
  classical
  have hsum : ∀ {R : Type} [CommRing R] (u c : ι → R), (∀ l ∈ T, u l = 0) →
      ∑ l, u l * c l = ∑ l : {l // l ∉ T}, u l * c l := by
    intro R _ u c hu
    rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T)]
    rw [Finset.sum_eq_zero (fun l _ => by rw [hu l l.2, zero_mul]), zero_add]
  let B : Matrix {l // l ∉ T} {l // l ∉ T} K := fun i l => A i l
  have hB : B.det ≠ 0 := by
    intro h0
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    apply hu0
    let v : ι → K := fun l => if h : l ∈ T then 0 else u ⟨l, h⟩
    have hvT : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have hv := hA v hvT fun i hi => by
      rw [hsum v _ hvT]
      have := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, B, mul_comm]
    funext l
    have := congrFun hv l
    simpa [v, l.2] using this
  have hB' : (B.map ψ).det ≠ 0 := by
    rw [show B.map ψ = ψ.mapMatrix B from rfl, ← RingHom.map_det]
    exact (map_ne_zero ψ).2 hB
  have hu : (fun l : {l // l ∉ T} => w l) = 0 := by
    by_contra hne
    refine hB' (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hne, ?_⟩)
    funext i
    have := hw i i.2
    rw [hsum w _ hT] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  funext l
  by_cases hl : l ∈ T
  · exact hT l hl
  · exact congrFun hu ⟨l, hl⟩

theorem subst_rename {π σ τ F : Type} [CommRing F] (p : π → F) (f : σ → τ) (P : MvPolynomial (π ⊕ σ) ℤ) :
    subst p (rename (Sum.map id f) P) = rename f (subst p P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [subst]
  | add P Q hP hQ => simp_all [subst]
  | mul_X P i hP => cases i <;> simp_all [subst]

theorem pderiv_inl_rename_inr {σ τ R : Type} [CommRing R] (l : σ) (q : MvPolynomial τ R) :
    pderiv (Sum.inl l) (rename (Sum.inr : τ → σ ⊕ τ) q) = 0 := by
  induction q using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

end GenericRelation

open GenericRelation in
theorem genericRelationOf : GenericRelationOf := by
  intro a G hG hE g s F K γ ι _ _ _ _ _ _ c e ρ x hι hρ hx
  classical
  let L := FractionRing (MvPolynomial ι K)
  let Φ : MvPolynomial ι K →ₐ[F] L := IsScalarTower.toAlgHom F (MvPolynomial ι K) L
  have hΦ : Function.Injective Φ := IsFractionRing.injective (MvPolynomial ι K) L
  let ψ : K →ₐ[F] L := Φ.comp (IsScalarTower.toAlgHom F K (MvPolynomial ι K))
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let E : ι ⊕ Fin s ↪ ι ⊕ ι := Function.Embedding.sumMap (Function.Embedding.refl ι) e
  let T : Finset (ι ⊕ ι) := Finset.univ.map E
  let ρ' : ι ⊕ ι → MvPolynomial (γ ⊕ (ι ⊕ ι)) ℤ := Sum.elim 0 fun i => rename (Sum.map id Sum.inr) (ρ i)
  let h : MvPolynomial (γ ⊕ (ι ⊕ ι)) ℤ := ∑ l, X (Sum.inr (Sum.inl l)) * X (Sum.inr (Sum.inr l))
  let x' : ι ⊕ ι → L := fun y => Φ (Sum.elim X (fun l => C (x l)) y)
  have hfair : a + g + 2 ≤ G g := by
    refine le_trans ?_ (hG.2 g)
    unfold fair
    calc a + g + 2 = (a + g + 2) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega))
  have hρ' : ∀ i, Bounded (G g) (ρ' i) := by
    rintro (i | i)
    · exact bounded_zero _
    · exact bounded_mono (by omega) (bounded_rename (hρ i) _)
  have hh : Bounded (G g) h := by
    refine bounded_mono ?_ (bounded_sum Finset.univ _ fun l _ => bounded_mul (bounded_X _) (bounded_X _))
    rw [Finset.card_univ]
    omega
  have hinl : ∀ l, Sum.inl l ∈ T := fun l => Finset.mem_map_of_mem E (Finset.mem_univ (Sum.inl l))
  have hinr : ∀ i, Sum.inr i ∈ T ↔ i ∈ Finset.univ.map e := by
    intro i
    constructor
    · intro hi
      obtain ⟨y, -, hy⟩ := Finset.mem_map.1 hi
      rcases y with l | j
      · exact absurd hy (by simp [E])
      · have hj : e j = i := Sum.inr_injective hy
        exact hj ▸ Finset.mem_map_of_mem e (Finset.mem_univ j)
    · intro hi
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
      exact Finset.mem_map_of_mem E (Finset.mem_univ (Sum.inr j))
  have hxr : ∀ q : MvPolynomial ι F, aeval (fun l => x' (Sum.inr l)) q = ψ (aeval x q) := by
    intro q
    rw [comp_aeval_apply]
    rfl
  have hx' : EtaleAt T (fun i => subst c (ρ' i)) x' := by
    constructor
    · rintro (l | i) hi
      · exact absurd (hinl l) hi
      · simp only [ρ', Sum.elim_inr]
        rw [subst_rename, aeval_rename]
        change aeval (fun l => x' (Sum.inr l)) _ = 0
        rw [hxr, hx.1 i (fun hm => hi ((hinr i).2 hm)), map_zero]
    · intro v hvT hv
      have hw := eq_zero_of_map ψ.toRingHom (Finset.univ.map e)
        (fun i l => aeval x (pderiv l (subst c (ρ i)))) hx.2 (fun l => v (Sum.inr l))
        (fun l hl => hvT _ ((hinr l).2 hl)) fun i hi => by
          have := hv (Sum.inr i) fun hm => hi ((hinr i).1 hm)
          rw [Fintype.sum_sum_type, Finset.sum_eq_zero (fun l _ => by rw [hvT _ (hinl l), zero_mul]),
            zero_add] at this
          rw [← this]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [ρ', Sum.elim_inr]
          rw [subst_rename, pderiv_rename Sum.inr_injective, aeval_rename]
          change _ = _ * aeval (fun l => x' (Sum.inr l)) _
          rw [hxr]
          rfl
      funext y
      rcases y with l | l
      · exact hvT _ (hinl l)
      · exact congrFun hw l
  obtain ⟨P₀, hP₀, hne, hval⟩ := hE (G g) F L γ (ι ⊕ ι) c T ρ' h x' (by simp; omega) hρ' hh hx'
  let σ : T → ι ⊕ Fin s := fun t => (Finset.mem_map.1 t.2).choose
  have hσ : ∀ t : T, E (σ t) = t := fun t => (Finset.mem_map.1 t.2).choose_spec.2
  let φ : Option T → ι ⊕ Option (Fin s) := fun o => o.elim (Sum.inr none) fun t => Sum.map id some (σ t)
  have hφ : Function.Injective φ := by
    rintro (_ | t) (_ | t') hφ
    · rfl
    · rcases hσt : σ t' with l | j <;> simp [φ, hσt] at hφ
    · rcases hσt : σ t with l | j <;> simp [φ, hσt] at hφ
    · have : σ t = σ t' := (Sum.map_injective.2 ⟨Function.injective_id, Option.some_injective _⟩) hφ
      have := congrArg E this
      rw [hσ, hσ] at this
      exact congrArg some (Subtype.ext this)
  refine ⟨rename (Sum.map id φ) P₀, bounded_rename hP₀ _, ?_, ?_⟩
  · rw [subst_rename]
    exact fun h0 => hne (rename_injective φ hφ (by rw [h0, map_zero]))
  · rw [subst_rename, aeval_rename]
    apply hΦ
    rw [map_zero, comp_aeval_apply, ← hval]
    refine congrArg (fun f => aeval f (subst c P₀)) (funext fun o => ?_)
    rcases o with _ | t
    · simp [φ, genericPoint, subst, h, x', mul_comm]
    · obtain ⟨y, hy⟩ : ∃ y, σ t = y := ⟨_, rfl⟩
      have ht : (t : ι ⊕ ι) = E y := by rw [← hy, hσ]
      simp only [Function.comp_apply, φ, hy, Option.elim]
      rw [ht]
      rcases y with l | j <;> simp [E, genericPoint, x']

end AbcNumberFields.Extra.Towers.Fibre
