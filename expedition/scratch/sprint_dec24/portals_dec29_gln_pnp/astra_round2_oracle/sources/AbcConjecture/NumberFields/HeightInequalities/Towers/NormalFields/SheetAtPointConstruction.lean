module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.NormalFields
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.SheetAtPointGeneric
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.SheetAtPointStatements
public import AbcConjecture.NumberFields.HeightInequalities.Effective.GenericPoint.EtaleRelations

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V.EffectiveHeightInequalities
open AbcNumberFields.V.EffSharp.Adjunction (subst RelativeLift)
open Fintype (card)
open SheetAtPointGeneric SheetAtPointParts
open AbcNumberFields.V.EffSharp.Adjunction (EtaleRelativeOf.ht_nonneg)

namespace SheetAtPointOfParts

theorem add_two_sq_le_of_polyDominating {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (b : ℕ) : (b + 2) ^ 2 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold fair
  calc (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      (le_trans (by norm_num : 2 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))

theorem step_bound {a : ℕ} {G G' : ℕ → ℕ} (h : Step a G G') (g : ℕ) :
    G (G (G (G g))) * (1 + G g * G g) ≤ G' g ∧ G (G (G g)) ≤ G' g ∧ G g ≤ G' g := by
  have hsq := add_two_sq_le_of_polyDominating h.1
  have hle : ∀ b, b ≤ G b := fun b => le_trans (by nlinarith) (hsq b)
  have hmono := h.1.1
  have h9 := h.2 g
  have i1 : G g ≤ G (G g) := hle _
  have i2 : G (G g) ≤ G (G (G g)) := hle _
  have i4 : G (G (G g)) ≤ G (G (G (G g))) := hle _
  have i3 : G (G (G (G g))) * (1 + G g * G g) ≤ G (G (G (G (G g)))) := by
    refine le_trans ?_ (hsq _)
    have : 1 + G g * G g ≤ G (G (G (G g))) + 2 := by nlinarith [hsq (G g)]
    nlinarith
  have chain : ∀ n, G (G (G (G (G g)))) ≤ G^[n + 5] g := by
    intro n
    induction n with
    | zero => simp [Function.iterate_succ_apply']
    | succ n ih =>
      rw [show n + 1 + 5 = (n + 5) + 1 by omega, Function.iterate_succ_apply']
      exact ih.trans (hle _)
  have h4 := chain 4
  refine ⟨le_trans i3 (h4.trans h9), le_trans (i4.trans (le_trans ?_ i3)) (h4.trans h9),
    le_trans i1 (le_trans i2 (le_trans ?_ i3) |>.trans (h4.trans h9))⟩
  · nlinarith
  · nlinarith

theorem boundedPoly_mono {γ : Type} {n n' : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (h : BoundedPoly n P) (hn : n ≤ n') :
    BoundedPoly n' P :=
  ⟨h.1.trans hn, fun k => BoundedLaws.bounded_mono hn (h.2 k)⟩

theorem boundedPoly_derivative {γ : Type} {n : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (h : BoundedPoly n P) :
    BoundedPoly (2 * n) (Polynomial.derivative P) := by
  refine ⟨(Polynomial.natDegree_derivative_le P).trans (by have := h.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ n
  · have hC : Bounded n (MvPolynomial.C ((k : ℤ) + 1) : MvPolynomial γ ℤ) :=
      BoundedLaws.bounded_C (by
        have : k + 1 < 2 ^ n := Nat.lt_two_pow_self.trans_le' hk |>.trans_le le_rfl
        omega)
    have := BoundedLaws.bounded_mul (h.2 (k + 1)) hC
    rw [two_mul]
    convert this using 1
    simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := h.1; omega), zero_mul]
    exact BoundedLaws.bounded_zero _

theorem derivative_ne_zero {γ ι K : Type} [Field K] [CharZero K] (c : γ → K) (T : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hmon : W.Monic) (hW0 : evalRoot c T ϑ W = 0)
    (hmin : AbcNumberFields.V.FrameModel.IsMinimal c T ϑ W) : evalRoot c T ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : 1 ≤ W.natDegree := by
    by_contra h0
    have hW1 : W = 1 := hmon.natDegree_eq_zero.1 (by omega)
    subst hW1
    simp [evalRoot] at hW0
  have := hmin _ (Polynomial.degree_derivative_lt hmon.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn, hmon.coeff_natDegree, one_mul] at this
  simp only [evalAt, map_add, map_natCast, map_one] at this
  norm_cast at this

theorem bounded_of_rename {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {Q : MvPolynomial σ ℤ}
    (h : Bounded g (rename f Q)) : Bounded g Q :=
  BoundedLaws.bounded_of_coeff_eq (Finsupp.mapDomain f) (Finsupp.mapDomain_injective hf)
    (fun b => (coeff_rename_mapDomain f hf Q b).symm) (fun b => by rw [Finsupp.degree_mapDomain]) h

theorem evalRoot_cleared_unit {γ ι S : Type} {s : ℕ} [CommRing S] (c : γ → S) (t : Fin s → S) (θ : S)
    (B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (f : MvPolynomial ι ℤ) (hB : IsUnit (evalRoot c t θ B)) :
    evalRoot c t θ (cleared B A f) = evalRoot c t θ B ^ f.totalDegree *
      aeval (fun l => evalRoot c t θ (A l) * Ring.inverse (evalRoot c t θ B)) f := by
  set b := evalRoot c t θ B
  have hbv : b * Ring.inverse b = 1 := Ring.mul_inverse_cancel _ hB
  simp only [cleared, evalRoot, Polynomial.eval₂_finsetSum, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hle : α.degree ≤ f.totalDegree := le_totalDegree hα
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_finsetProd,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  simp only [evalAt, coe_eval₂Hom, eval₂_C]
  simp only [algebraMap_int_eq, eq_intCast]
  have hdeg : ∑ i ∈ α.support, α i = α.degree := rfl
  rw [hdeg]
  have key : b ^ f.totalDegree * Ring.inverse b ^ α.degree = b ^ (f.totalDegree - α.degree) := by
    conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, ← mul_pow, hbv, one_pow, mul_one]
  change _ * b ^ (f.totalDegree - α.degree) = _
  rw [← key]
  ring

theorem sheetAtPointOf_of_parts (hJ : JointEtale) (hS : SlopesAtPoint) (hP : SpanningAtPoint) : ComponentAtPointOf := by
  intro hRL a G G' hstep hQH hEP hGen hInv σ _ _ r 𝓛 g x V A ρ ha hρ hsize hAt t
  let z₀ : AbcNumberFields.V.Point ℚ ℚ := ⟨⊤, (⊤ : Subring ℚ).subtype⟩
  have hval : z₀.val ∘ 𝓛.c = 𝓛.c := funext fun k => by simp [AbcNumberFields.V.Point.val, z₀]
  have het := hJ σ r 𝓛 x V A hAt
  obtain ⟨K', _, _, x', z', -, hF, hx', hzero, hind, -⟩ := hRL ℚ ℚ 𝓛.γ (σ ⊕ Fin r) z₀ 𝓛.c
    (Finset.univ.map (free 𝓛)) (system 𝓛) x (fun k => trivial) (by simp [z₀]) (by rw [hval]; exact het)
  set T := Finset.univ.map (free 𝓛) with hT
  have hφ : ∀ {y : K'} (h : y ∈ z'.A), z'.φ ⟨y, h⟩ = z'.val y := fun h => by
    simp [AbcNumberFields.V.Point.val, h]
  let xA : σ ⊕ Fin r → z'.A := fun l => ⟨x' l, (hx' l).1⟩
  have hxA : ∀ l, z'.φ (xA l) = x l := fun l => by rw [hφ]; exact (hx' l).2
  have hq : ∀ q : ℚ, algebraMap ℚ K' q ∈ z'.A ∧ z'.val (algebraMap ℚ K' q) = q := fun q => by
    have := hF q trivial; simpa [AbcNumberFields.V.Point.val, z₀] using this
  let qA : ℚ → z'.A := fun q => ⟨algebraMap ℚ K' q, (hq q).1⟩
  have hqA : ∀ q, z'.φ (qA q) = q := fun q => by rw [hφ]; exact (hq q).2
  have hetK : EtaleAt T (fun i => subst 𝓛.c (system 𝓛 i)) x' := by
    refine etaleAt_of_specialise z'.A z'.φ 𝓛.c (qA ∘ 𝓛.c) (fun k => rfl) (fun k => hqA _) T (system 𝓛) xA x hxA
      (fun i hi => ?_) het
    rw [← evalAt_algebraMap]
    exact hzero i hi
  have hindF : AlgebraicIndependent ℚ (x' ∘ free 𝓛) :=
    hind.comp (fun j => ⟨free 𝓛 j, Finset.mem_map_of_mem _ (Finset.mem_univ j)⟩)
      (fun i j h => (free 𝓛).injective (congrArg Subtype.val h))
  have hsys : ∀ i, Bounded g (system 𝓛 i) := by
    rintro (i | i)
    · exact BoundedLaws.bounded_rename (hsize.2.1 i) _
    · exact hsize.2.2 i
  obtain ⟨γ', _, c', j, θ, W, B, A', hEnl, hθ, hWb, hBb, hAb, hmon, hgen⟩ := hGen g 𝓛.s ℚ K' 𝓛.γ (σ ⊕ Fin r) 𝓛.c
    (free 𝓛) (system 𝓛) x' (by simpa [Fintype.card_sum] using ha) hsize.1 hsys hetK hindF
  obtain ⟨hW0, hmin, hB0, hAx⟩ := hgen
  set ϑ' := evalAt (algebraMap ℚ K' ∘ c') x' θ with hϑ'
  set ϑ : ℚ := evalAt c' x θ with hϑ
  let cA : γ' → z'.A := fun k => qA (c' k)
  let ϑA : z'.A := evalAt cA xA θ
  have hsub : ∀ P, ((evalRoot cA (xA ∘ free 𝓛) ϑA P : z'.A) : K') =
      evalRoot (algebraMap ℚ K' ∘ c') (x' ∘ free 𝓛) ϑ' P := fun P => by
    have h1 := map_evalRoot z'.A.subtype cA (xA ∘ free 𝓛) ϑA P
    have h2 := map_evalAt z'.A.subtype cA xA θ
    simp only [Subring.coe_subtype] at h1 h2
    rw [h1, h2]; rfl
  have hcA : z'.φ ∘ cA = c' := funext fun k => hqA _
  have hxφ : z'.φ ∘ xA = x := funext hxA
  have hspec : ∀ P, z'.φ (evalRoot cA (xA ∘ free 𝓛) ϑA P) = evalRoot c' t ϑ P := fun P => by
    rw [map_evalRoot, map_evalAt, hcA, ← Function.comp_assoc, hxφ]; rfl
  have hspec0 : ∀ P, evalRoot (algebraMap ℚ K' ∘ c') (x' ∘ free 𝓛) ϑ' P = 0 → evalRoot c' t ϑ P = 0 := by
    intro P h
    have : evalRoot cA (xA ∘ free 𝓛) ϑA P = 0 := Subtype.ext (by rw [hsub]; exact h)
    rw [← hspec, this, map_zero]
  have hBx : ∀ l, evalRoot c' t ϑ B * x l = evalRoot c' t ϑ (A' l) := fun l => by
    have : evalRoot cA (xA ∘ free 𝓛) ϑA B * xA l = evalRoot cA (xA ∘ free 𝓛) ϑA (A' l) :=
      Subtype.ext (by push_cast; rw [hsub, hsub]; exact hAx l)
    have := congrArg z'.φ this
    rwa [map_mul, hspec, hspec, hxA] at this
  have hW0s : evalRoot c' t ϑ W = 0 := hspec0 W hW0
  have hsubAt : ∀ q, ((evalAt cA (xA ∘ free 𝓛) q : z'.A) : K') = evalAt (algebraMap ℚ K' ∘ c') (x' ∘ free 𝓛) q :=
    fun q => by rw [← Subring.coe_subtype, map_evalAt]; rfl
  have hspecAt : ∀ q, z'.φ (evalAt cA (xA ∘ free 𝓛) q) = evalAt c' t q := fun q => by
    rw [map_evalAt, hcA, ← Function.comp_assoc, hxφ]; rfl
  have hheight : 1 ≤ 𝓛.height := by
    unfold Locus.height
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => EtaleRelativeOf.ht_nonneg (𝓛.c k)
    linarith
  have hc' : ∀ k, ht (c' k) ≤ G g * 𝓛.height := hEnl.2.2
  have hsum' : 1 + ∑ k, ht (c' k) ≤ (1 + G g * G g) * 𝓛.height := by
    have h1 : ∑ k, ht (c' k) ≤ card γ' * (G g * 𝓛.height) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => hc' k
    have hcard : (card γ' : ℝ) ≤ G g := by exact_mod_cast hEnl.2.1
    have h0 : (0 : ℝ) ≤ G g * 𝓛.height := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hcard h0]
  have hb := step_bound hstep g
  have hmono := hstep.1.1
  have hrel : ∀ n b, G g ≤ n → n ≤ G (G g) → BoundedPoly n b →
      evalRoot (algebraMap ℚ K' ∘ c') (x' ∘ free 𝓛) ϑ' b ≠ 0 →
      evalRoot c' t ϑ b = 0 → HasRelation (G' g) (G' g * 𝓛.height) t := by
    intro n b hn1 hn2 hb' hne hz
    obtain ⟨q, b'', hqb, -, hq0, hqe⟩ := hInv n K' γ' (Fin 𝓛.s) _ _ ϑ' W b hmon (boundedPoly_mono hWb hn1) hb'
      hW0 hmin hne
    have hqt : evalAt c' t q = 0 := by
      have e1 : evalAt cA (xA ∘ free 𝓛) q = evalRoot cA (xA ∘ free 𝓛) ϑA b'' * evalRoot cA (xA ∘ free 𝓛) ϑA b :=
        Subtype.ext (by push_cast; rw [hsubAt, hsub, hsub]; exact hqe)
      have e2 := congrArg z'.φ e1
      rwa [map_mul, hspec, hspec, hz, mul_zero, hspecAt] at e2
    obtain ⟨H, h0, hd, hc, hz'⟩ := hasRelation_of_ne hQH c' hqb hq0 hqt
    have hGn : G (G n) ≤ G (G (G (G g))) := hmono (hmono hn2)
    refine ⟨H, h0, hd.trans ((hmono hn2).trans hb.2.1), fun α => (hc α).trans ?_, hz'⟩
    calc (G (G n) : ℝ) * (1 + ∑ k, ht (c' k)) ≤ G (G (G (G g))) * ((1 + G g * G g) * 𝓛.height) :=
          mul_le_mul (by exact_mod_cast hGn) hsum'
            (by have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => EtaleRelativeOf.ht_nonneg (c' k); linarith)
            (by positivity)
      _ = ((G (G (G (G g))) * (1 + G g * G g) : ℕ) : ℝ) * 𝓛.height := by push_cast; ring
      _ ≤ G' g * 𝓛.height := mul_le_mul_of_nonneg_right (by exact_mod_cast hb.1) (by linarith)
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap ℚ K').injective
  have hsqG := add_two_sq_le_of_polyDominating hstep.1 (G g)
  have hgG : g ≤ G g := by nlinarith [add_two_sq_le_of_polyDominating hstep.1 g]
  by_cases hBz : evalRoot c' t ϑ B = 0
  · exact Or.inl (hrel (G g) B le_rfl (by nlinarith) hBb hB0 hBz)
  by_cases hWz : evalRoot c' t ϑ (Polynomial.derivative W) = 0
  · exact Or.inl (hrel (2 * G g) _ (by omega) (by nlinarith) (boundedPoly_derivative hWb)
      (derivative_ne_zero _ _ _ hmon hW0 hmin) hWz)
  right
  have hcoord : Sheet.coord ⟨W, B, A', hmon⟩ c' t ϑ = x :=
    funext fun l => by rw [Sheet.coord, ← hBx l, mul_div_cancel_left₀ _ hBz]
  have hρb : ∀ i, Bounded g (ρ i) := fun i => bounded_of_rename Sum.inr_injective (hρ i ▸ hsize.2.2 i)
  have hreg : Sheet.Regular ⟨W, B, A', hmon⟩ c' t ϑ := ⟨hW0s, hWz, fun l => by rw [hcoord]; exact hAt.ne_zero l⟩
  have hρx : ∀ i, aeval x' (ρ i) = 0 := fun i => by
    have := hzero (.inr i) (by simp [hT, free])
    simpa [system, hρ i, aeval_rename] using this
  refine ⟨γ', inferInstance, ⟨W, B, A', hmon⟩, c', ϑ, ⟨hEnl.2.1.trans hb.2.2, boundedPoly_mono hWb hb.2.2,
    boundedPoly_mono hBb hb.2.2, fun l => boundedPoly_mono (hAb l) hb.2.2,
    fun i => BoundedLaws.bounded_mono (le_trans hgG hb.2.2) (hρb i)⟩, fun k => (hc' k).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hb.2.2) (by linarith)),
    valid_of_generic _ ρ c' 𝓛.e x' ϑ' hindF hmin hW0 hB0 hAx hρx, hreg, hcoord,
    ⟨θ, 1, BoundedLaws.bounded_mono hb.2.2 hθ, ⟨by simp, by simp; exact Nat.one_le_two_pow⟩, by simp, by
      simp [ϑ, evalAt, aeval_def]⟩, ?_, ?_⟩
  · refine hS σ r 𝓛 x V A γ' ⟨W, B, A', hmon⟩ c' j ϑ hEnl.1 hAt hreg hcoord ?_
    intro S _ _ t' θ hWθ hBu
    let A₂ : γ' ⊕ (σ ⊕ Fin r) → Polynomial (MvPolynomial (γ' ⊕ Fin 𝓛.s) ℤ) :=
      Sum.elim (fun k => B * Polynomial.C (X (.inl k))) A'
    have hgenA : (fun l => evalRoot (algebraMap ℚ K' ∘ c') (x' ∘ free 𝓛) ϑ' (A₂ l) /
        evalRoot (algebraMap ℚ K' ∘ c') (x' ∘ free 𝓛) ϑ' B) = Sum.elim (algebraMap ℚ K' ∘ c') x' := by
      funext l
      rcases l with k | l
      · simp only [A₂, Sum.elim_inl, evalRoot, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hB0 ⊢
        rw [mul_div_cancel_left₀ _ hB0]; simp [evalAt]
      · simp only [A₂, Sum.elim_inr]; rw [← hAx l, mul_div_cancel_left₀ _ hB0]
    have hspecA : (fun l => evalRoot (algebraMap ℚ S ∘ c') t' θ (A₂ l) *
        Ring.inverse (evalRoot (algebraMap ℚ S ∘ c') t' θ B)) = Sum.elim (algebraMap ℚ S ∘ c')
          (fun l => evalRoot (algebraMap ℚ S ∘ c') t' θ (A' l) *
            Ring.inverse (evalRoot (algebraMap ℚ S ∘ c') t' θ B)) := by
      funext l
      rcases l with k | l
      · have hv := Ring.mul_inverse_cancel _ hBu
        simp only [A₂, Sum.elim_inl, evalRoot, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hv ⊢
        rw [mul_comm (Polynomial.eval₂ _ _ B), mul_assoc, hv, mul_one]; simp [evalAt]
      · rfl
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ Set.range (free 𝓛)
      · exact Or.inr hi
      left
      have hiT : i ∉ T := by
        rw [hT, Finset.mem_map]; rintro ⟨b, -, hb'⟩; exact hi ⟨b, hb'⟩
      have hf0 : aeval (Sum.elim (algebraMap ℚ K' ∘ c') x') (rename (Sum.map j id) (system 𝓛 i)) = 0 := by
        rw [aeval_rename]
        have heq : Sum.elim (algebraMap ℚ K' ∘ c') x' ∘ Sum.map j id = Sum.elim (algebraMap ℚ K' ∘ 𝓛.c) x' := by
          funext l; rcases l with k | l
          · simp [← hEnl.1]
          · rfl
        rw [heq]; exact hzero i hiT
      have hgen : evalRoot (algebraMap ℚ K' ∘ c') (x' ∘ free 𝓛) ϑ'
          (cleared B A₂ (rename (Sum.map j id) (system 𝓛 i))) = 0 := by
        rw [evalRoot_cleared _ _ _ _ _ _ hB0, hgenA, hf0, mul_zero]
      have h := evalRoot_eq_zero_of_generic c' hindF hmon hmin hW0 hgen t' θ hWθ
      rw [evalRoot_cleared_unit _ _ _ _ _ _ hBu, hspecA] at h
      exact (hBu.pow _).mul_right_eq_zero.1 h
    · have hgen : evalRoot (algebraMap ℚ K' ∘ c') (x' ∘ free 𝓛) ϑ'
          (A' (free 𝓛 i) - B * Polynomial.C (X (.inr i))) = 0 := by
        have := hAx (free 𝓛 i)
        simp only [evalRoot, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at this ⊢
        rw [← this]; simp [evalAt]
      have h := evalRoot_eq_zero_of_generic c' hindF hmon hmin hW0 hgen t' θ hWθ
      simp only [evalRoot, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
      have hv := Ring.mul_inverse_cancel _ hBu
      simp only [evalRoot] at hv ⊢
      rw [sub_eq_zero.1 h, mul_right_comm, hv, one_mul]
      simp [evalAt]
  · intro E _ _ z t₀ ϑ₀ h hz hreg₀ hspan₀
    exact hP a G G' hstep hQH hInv γ' σ K' 𝓛.s r g ⟨W, B, A', hmon⟩ ρ c' (x' ∘ free 𝓛) ϑ' t ϑ 𝓛.height
      ha ⟨hEnl.2.1, hWb, hBb, hAb, fun i => BoundedLaws.bounded_mono hgG (hρb i)⟩ hheight hc' hindF
      hW0 hmin hreg E z t₀ ϑ₀ h hz hreg₀ hspan₀

end SheetAtPointOfParts
end AbcNumberFields.V.Four
