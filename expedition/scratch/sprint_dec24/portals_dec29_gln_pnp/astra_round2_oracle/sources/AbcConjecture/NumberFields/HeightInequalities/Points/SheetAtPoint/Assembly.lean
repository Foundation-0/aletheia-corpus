import AbcConjecture.NumberFields.HeightInequalities.Points.SheetAtPoint.Statements.Factor
import AbcConjecture.NumberFields.HeightInequalities.Points.SheetAtPoint.EtaleSpecialises
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.SheetAtPointConstruction

noncomputable section
namespace AbcNumberFields.Extra.Points.ComponentAtPointOf
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.V.Four.SheetAtPointParts
open AbcNumberFields.V.Four.SheetAtPointGeneric AbcNumberFields.V.Four.SheetAtPointOfParts
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open AbcNumberFields.Relative (At height)
open Fintype (card)

namespace SheetAtPointAssembly₂

theorem evalAt_rename_inl {γ δ ι S : Type} [CommRing S] (c : γ ⊕ δ → S) (t : ι → S)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    evalAt c t (rename (Sum.map Sum.inl id) q) = evalAt (c ∘ Sum.inl) t q := by
  simp only [evalAt, coe_eval₂Hom, eval₂_rename]
  congr 1
  funext l
  rcases l with k | k <;> rfl

theorem evalRoot_map_rename_inl {γ δ ι S : Type} [CommRing S] (c : γ ⊕ δ → S) (t : ι → S) (θ : S)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalRoot c t θ (P.map (rename (Sum.map Sum.inl id)).toRingHom) = evalRoot (c ∘ Sum.inl) t θ P := by
  have h : (evalAt c t).comp (rename (Sum.map Sum.inl id) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] _).toRingHom =
      evalAt (c ∘ Sum.inl) t :=
    RingHom.ext fun q => evalAt_rename_inl c t q
  simp only [evalRoot, Polynomial.eval₂_map, h]

theorem boundedPoly_map_rename {σ τ : Type} {n : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (f : σ → τ)
    (h : BoundedPoly n P) : BoundedPoly n (P.map (rename f).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans h.1, fun k => by
    rw [Polynomial.coeff_map]; exact BoundedLaws.bounded_rename (h.2 k) f⟩

theorem hasRelation_mono {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (h : HasRelation e r t) (he : e ≤ e') (hr : r ≤ r') : HasRelation e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

theorem size_mono {γ σ : Type} [Fintype γ] {s r n n' : ℕ} {𝒮 : Sheet γ s (σ ⊕ Fin r)}
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} (h : 𝒮.Size ρ n) (hn : n ≤ n') : 𝒮.Size ρ n' :=
  ⟨h.1.trans hn, boundedPoly_mono h.2.1 hn, boundedPoly_mono h.2.2.1 hn, fun l => boundedPoly_mono (h.2.2.2.1 l) hn,
    fun i => BoundedLaws.bounded_mono hn (h.2.2.2.2 i)⟩

theorem sq_le_iterate {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (g i : ℕ) : (G^[i] g + 2) ^ 2 ≤ G^[i + 1] g := by
  rw [Function.iterate_succ_apply']
  exact add_two_sq_le_of_polyDominating hG _

theorem iterate_mono {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] g ≤ G^[j] g :=
  (monotone_nat_of_le_succ (f := fun i => G^[i] g) fun n => by nlinarith [sq_le_iterate hG g n]) h

theorem mul_le_iterate {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (g : ℕ) {i j k : ℕ} (hi : i ≤ k) (hj : j ≤ k) :
    G^[i] g * G^[j] g ≤ G^[k + 1] g := by
  have h1 := iterate_mono hG g hi
  have h2 := iterate_mono hG g hj
  have h3 := sq_le_iterate hG g k
  nlinarith [Nat.mul_le_mul h1 h2]

theorem mul_add_le_of_le {p q U h k : ℝ} (hp : 0 ≤ p) (hq : 1 ≤ q) (hpq : p * q ≤ U) (hh : 1 ≤ h) (hk : 0 ≤ k) :
    p * (q * h + k) ≤ U * (h + k) := by
  have e1 : p * k ≤ p * q * k := by nlinarith [mul_le_mul_of_nonneg_left hq hp]
  have e2 : p * q * (h + k) ≤ U * (h + k) := mul_le_mul_of_nonneg_right hpq (by linarith)
  nlinarith

end SheetAtPointAssembly₂

open SheetAtPointAssembly₂

theorem sheetFactorOfParts_holds : SheetFactorOfParts := by
  intro hGV hES hRN hV hJ hS hMFO hNRO hSSO hRL a G G' hstep hQH _ hGen hInv hFH F _ _ σ _ _ r 𝓛 c₀ g x V A ρ ha
    hρ hsize hAt t
  have hG := hstep.1
  let z₀ : AbcNumberFields.V.Point F F := ⟨⊤, (⊤ : Subring F).subtype⟩
  have hval : z₀.val ∘ c₀ = c₀ := funext fun k => by simp [AbcNumberFields.V.Point.val, z₀]
  have het := hJ F σ r 𝓛 c₀ x V A hAt
  obtain ⟨K', _, _, x', z', -, hF, hx', hzero, hind, -⟩ := hRL F F 𝓛.γ (σ ⊕ Fin r) z₀ c₀
    (Finset.univ.map (free 𝓛)) (system 𝓛) x (fun k => trivial) (by simp [z₀]) (by rw [hval]; exact het)
  set T := Finset.univ.map (free 𝓛) with hT
  have hφ : ∀ {y : K'} (h : y ∈ z'.A), z'.φ ⟨y, h⟩ = z'.val y := fun h => by
    simp [AbcNumberFields.V.Point.val, h]
  let xA : σ ⊕ Fin r → z'.A := fun l => ⟨x' l, (hx' l).1⟩
  have hxA : ∀ l, z'.φ (xA l) = x l := fun l => by rw [hφ]; exact (hx' l).2
  have hq : ∀ q : F, algebraMap F K' q ∈ z'.A ∧ z'.val (algebraMap F K' q) = q := fun q => by
    have := hF q trivial; simpa [AbcNumberFields.V.Point.val, z₀] using this
  let qA : F → z'.A := fun q => ⟨algebraMap F K' q, (hq q).1⟩
  have hqA : ∀ q, z'.φ (qA q) = q := fun q => by rw [hφ]; exact (hq q).2
  have hetK : EtaleAt T (fun i => subst c₀ (system 𝓛 i)) x' := by
    refine hES F 𝓛.γ (σ ⊕ Fin r) K' z'.A z'.φ c₀ (qA ∘ c₀) (fun k => rfl) (fun k => hqA _) T (system 𝓛) xA x hxA
      (fun i hi => ?_) het
    rw [← EtaleSpecialises.evalAt_algebraMap_eq_aeval_subst]
    exact hzero i hi
  have hindF : AlgebraicIndependent F (x' ∘ free 𝓛) :=
    hind.comp (fun j => ⟨free 𝓛 j, Finset.mem_map_of_mem _ (Finset.mem_univ j)⟩)
      (fun i j h => (free 𝓛).injective (congrArg Subtype.val h))
  have hsys : ∀ i, Bounded g (system 𝓛 i) := by
    rintro (i | i)
    · exact BoundedLaws.bounded_rename (hsize.2.1 i) _
    · exact hsize.2.2 i
  have hsa : 𝓛.s ≤ a := by
    have := Fintype.card_le_of_embedding 𝓛.e
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨γ', _, c', j, θ, W, B, A', hEnl, hθ, hWb, hBb, hAb, hmon, hgen⟩ := hGen g 𝓛.s F K' 𝓛.γ (σ ⊕ Fin r) c₀
    (free 𝓛) (system 𝓛) x' (by simpa [Fintype.card_sum] using ha) hsize.1 hsys hetK hindF
  obtain ⟨hW0, hmin, hB0, hAx⟩ := hgen
  set ϑ' := evalAt (algebraMap F K' ∘ c') x' θ with hϑ'
  have hheight : 1 ≤ height c₀ := by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => EffSharp.Adjunction.EtaleRelativeOf.ht_nonneg (c₀ k)
    simp only [height]
    linarith
  have hc' : ∀ k, ht (c' k) ≤ G g * height c₀ := hEnl.2.2
  have hgG : g ≤ G g := by nlinarith [add_two_sq_le_of_polyDominating hG g]
  have h1G : 1 ≤ G g := by nlinarith [add_two_sq_le_of_polyDominating hG g]
  have hH : 1 ≤ (G g : ℝ) * height c₀ := by
    have : (1 : ℝ) ≤ G g := by exact_mod_cast h1G
    nlinarith
  obtain ⟨δ, _, d, W₁, hmon₁, hδ, hW₁b, hd, hW₁0, hmin₁, hover⟩ := hMFO a G hG hQH hFH F K' γ' 𝓛.s (G g) c'
    (x' ∘ free 𝓛) ϑ' W (G g * height c₀) hsa hEnl.2.1 hmon hWb hH hc' hindF hW0 hmin
  set c'' : γ' ⊕ δ → F := Sum.elim c' d with hc''
  set B₁ := B.map (rename (Sum.map Sum.inl id) : MvPolynomial (γ' ⊕ Fin 𝓛.s) ℤ →ₐ[ℤ] _).toRingHom with hB₁
  set A₁ := fun l => (A' l).map (rename (Sum.map Sum.inl id) :
    MvPolynomial (γ' ⊕ Fin 𝓛.s) ℤ →ₐ[ℤ] MvPolynomial ((γ' ⊕ δ) ⊕ Fin 𝓛.s) ℤ).toRingHom with hA₁
  set θ₁ : MvPolynomial ((γ' ⊕ δ) ⊕ (σ ⊕ Fin r)) ℤ := rename (Sum.map Sum.inl id) θ with hθ₁
  have hϑ'' : evalAt (algebraMap F K' ∘ c'') x' θ₁ = ϑ' := by
    rw [hθ₁, evalAt_rename_inl]; rfl
  have hB0₁ : evalRoot (algebraMap F K' ∘ c'') (x' ∘ free 𝓛) ϑ' B₁ ≠ 0 := by
    rw [hB₁, evalRoot_map_rename_inl]; exact hB0
  have hAx₁ : ∀ l, evalRoot (algebraMap F K' ∘ c'') (x' ∘ free 𝓛) ϑ' B₁ * x' l =
      evalRoot (algebraMap F K' ∘ c'') (x' ∘ free 𝓛) ϑ' (A₁ l) := fun l => by
    rw [hB₁, hA₁, evalRoot_map_rename_inl, evalRoot_map_rename_inl]; exact hAx l
  set ϑ : F := evalAt c'' x θ₁ with hϑ
  let cA : γ' ⊕ δ → z'.A := fun k => qA (c'' k)
  let ϑA : z'.A := evalAt cA xA θ₁
  have hsub : ∀ P, ((evalRoot cA (xA ∘ free 𝓛) ϑA P : z'.A) : K') =
      evalRoot (algebraMap F K' ∘ c'') (x' ∘ free 𝓛) ϑ' P := fun P => by
    have h1 := map_evalRoot z'.A.subtype cA (xA ∘ free 𝓛) ϑA P
    have h2 := map_evalAt z'.A.subtype cA xA θ₁
    simp only [Subring.coe_subtype] at h1 h2
    rw [h1, h2, ← hϑ'']; rfl
  have hcA : z'.φ ∘ cA = c'' := funext fun k => hqA _
  have hxφ : z'.φ ∘ xA = x := funext hxA
  have hspec : ∀ P, z'.φ (evalRoot cA (xA ∘ free 𝓛) ϑA P) = evalRoot c'' t ϑ P := fun P => by
    rw [map_evalRoot, map_evalAt, hcA, ← Function.comp_assoc, hxφ]; rfl
  have hspec0 : ∀ P, evalRoot (algebraMap F K' ∘ c'') (x' ∘ free 𝓛) ϑ' P = 0 → evalRoot c'' t ϑ P = 0 := by
    intro P h
    have : evalRoot cA (xA ∘ free 𝓛) ϑA P = 0 := Subtype.ext (by rw [hsub]; exact h)
    rw [← hspec, this, map_zero]
  have hBx : ∀ l, evalRoot c'' t ϑ B₁ * x l = evalRoot c'' t ϑ (A₁ l) := fun l => by
    have : evalRoot cA (xA ∘ free 𝓛) ϑA B₁ * xA l = evalRoot cA (xA ∘ free 𝓛) ϑA (A₁ l) :=
      Subtype.ext (by push_cast; rw [hsub, hsub]; exact hAx₁ l)
    have := congrArg z'.φ this
    rwa [map_mul, hspec, hspec, hxA] at this
  have hW0s : evalRoot c'' t ϑ W₁ = 0 := hspec0 W₁ hW₁0
  have hsubAt : ∀ q, ((evalAt cA (xA ∘ free 𝓛) q : z'.A) : K') = evalAt (algebraMap F K' ∘ c'') (x' ∘ free 𝓛) q :=
    fun q => by rw [← Subring.coe_subtype, map_evalAt]; rfl
  have hspecAt : ∀ q, z'.φ (evalAt cA (xA ∘ free 𝓛) q) = evalAt c'' t q := fun q => by
    rw [map_evalAt, hcA, ← Function.comp_assoc, hxφ]; rfl
  have h12 : G g ≤ G (G g) := iterate_mono hG g (i := 1) (j := 2) (by norm_num)
  have h23 : (G (G g) + 2) ^ 2 ≤ G^[3] g := sq_le_iterate hG g 2
  have h2n : 2 * G (G g) ≤ G^[3] g := by nlinarith
  have hcard'' : card (γ' ⊕ δ) ≤ G^[3] g := by
    rw [Fintype.card_sum]
    have : card γ' ≤ G g := hEnl.2.1
    nlinarith
  have hcH : ∀ k, ht (c'' k) ≤ G^[5] g * height c₀ := by
    have h15 : G g ≤ G^[5] g := iterate_mono hG g (i := 1) (j := 5) (by norm_num)
    have h45 : G^[3] (G g) * G g ≤ G^[5] g := mul_le_iterate hG g (i := 4) (j := 1) (k := 4) (by norm_num)
      (by norm_num)
    rintro (k | k)
    · calc ht (c'' (.inl k)) = ht (c' k) := rfl
        _ ≤ G g * height c₀ := hc' k
        _ ≤ G^[5] g * height c₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast h15) (by linarith)
    · calc ht (c'' (.inr k)) = ht (d k) := rfl
        _ ≤ G^[3] (G g) * (G g * height c₀) := hd k
        _ = ((G^[3] (G g) * G g : ℕ) : ℝ) * height c₀ := by push_cast; ring
        _ ≤ G^[5] g * height c₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast h45) (by linarith)
  have hsum : 1 + ∑ k, ht (c'' k) ≤ ((1 + G^[3] g * G^[5] g : ℕ) : ℝ) * height c₀ := by
    have h1 : ∑ k, ht (c'' k) ≤ card (γ' ⊕ δ) * (G^[5] g * height c₀) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => hcH k
    have hcard : (card (γ' ⊕ δ) : ℝ) ≤ G^[3] g := by exact_mod_cast hcard''
    have h0 : (0 : ℝ) ≤ G^[5] g * height c₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hcard h0]
  have h9 : G^[9] g ≤ G' g := hstep.2 g
  have h79 : G^[7] g ≤ G^[9] g := iterate_mono hG g (by norm_num)
  have hrel : ∀ b, BoundedPoly (2 * G (G g)) b → evalRoot (algebraMap F K' ∘ c'') (x' ∘ free 𝓛) ϑ' b ≠ 0 →
      evalRoot c'' t ϑ b = 0 → HasRelation (G' g) (G' g * height c₀) t := by
    intro b hb' hne hz
    obtain ⟨q, b'', hqb, -, hq0, hqe⟩ := hInv (2 * G (G g)) K' (γ' ⊕ δ) (Fin 𝓛.s) _ _ ϑ' W₁ b hmon₁
      (boundedPoly_mono hW₁b (by omega)) hb' hW₁0 hmin₁ hne
    have hqt : evalAt c'' t q = 0 := by
      have e1 : evalAt cA (xA ∘ free 𝓛) q = evalRoot cA (xA ∘ free 𝓛) ϑA b'' * evalRoot cA (xA ∘ free 𝓛) ϑA b :=
        Subtype.ext (by push_cast; rw [hsubAt, hsub, hsub]; exact hqe)
      have e2 := congrArg z'.φ e1
      rwa [map_mul, hspec, hspec, hz, mul_zero, hspecAt] at e2
    have hR := hRN G hQH F (γ' ⊕ δ) K' 𝓛.s _ c'' (x' ∘ free 𝓛) q t hqb hq0 hqt
    have hn4 : G (2 * G (G g)) ≤ G^[4] g := hG.1 h2n
    have hn5 : G (G (2 * G (G g))) ≤ G^[5] g := hG.1 hn4
    have h35 : G^[3] g * G^[5] g ≤ G^[6] g := mul_le_iterate hG g (by norm_num) (by norm_num)
    have h56 : G^[5] g ≤ G^[6] g := iterate_mono hG g (by norm_num)
    have h67 : (G^[6] g + 2) ^ 2 ≤ G^[7] g := sq_le_iterate hG g 6
    have hN : G (G (2 * G (G g))) * (1 + G^[3] g * G^[5] g) ≤ G' g := by
      calc G (G (2 * G (G g))) * (1 + G^[3] g * G^[5] g) ≤ (G^[6] g + 2) * (G^[6] g + 2) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ ≤ G' g := by nlinarith
    refine hasRelation_mono hR ?_ ?_
    · have : G^[4] g ≤ G^[9] g := iterate_mono hG g (by norm_num)
      omega
    · calc (G (G (2 * G (G g))) : ℝ) * (1 + ∑ k, ht (c'' k))
          ≤ G (G (2 * G (G g))) * (((1 + G^[3] g * G^[5] g : ℕ) : ℝ) * height c₀) :=
            mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
        _ = ((G (G (2 * G (G g))) * (1 + G^[3] g * G^[5] g) : ℕ) : ℝ) * height c₀ := by push_cast; ring
        _ ≤ G' g * height c₀ := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by linarith)
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap F K').injective
  have hB₁b : BoundedPoly (G g) B₁ := boundedPoly_map_rename _ hBb
  have hA₁b : ∀ l, BoundedPoly (G g) (A₁ l) := fun l => boundedPoly_map_rename _ (hAb l)
  by_cases hBz : evalRoot c'' t ϑ B₁ = 0
  · exact Or.inl (hrel B₁ (boundedPoly_mono hB₁b (by omega)) hB0₁ hBz)
  by_cases hWz : evalRoot c'' t ϑ (Polynomial.derivative W₁) = 0
  · exact Or.inl (hrel _ (boundedPoly_derivative hW₁b) (derivative_ne_zero _ _ _ hmon₁ hW₁0 hmin₁) hWz)
  right
  have hcoord : Sheet.coord ⟨W₁, B₁, A₁, hmon₁⟩ c'' t ϑ = x :=
    funext fun l => by rw [Sheet.coord, ← hBx l, mul_div_cancel_left₀ _ hBz]
  have hρb : ∀ i, Bounded g (ρ i) := fun i => bounded_of_rename Sum.inr_injective (hρ i ▸ hsize.2.2 i)
  have hreg : Sheet.Regular ⟨W₁, B₁, A₁, hmon₁⟩ c'' t ϑ := ⟨hW0s, hWz, fun l => by rw [hcoord]; exact hAt.ne_zero l⟩
  have hρx : ∀ i, aeval x' (ρ i) = 0 := fun i => by
    have := hzero (.inr i) (by simp [hT, free])
    simpa [system, hρ i, aeval_rename] using this
  have h1 : G g ≤ G^[3] g := iterate_mono hG g (i := 1) (j := 3) (by norm_num)
  have hsize'' : Sheet.Size ⟨W₁, B₁, A₁, hmon₁⟩ ρ (G^[3] g) :=
    ⟨hcard'', boundedPoly_mono hW₁b (by omega), boundedPoly_mono hB₁b h1, fun l => boundedPoly_mono (hA₁b l) h1,
      fun i => BoundedLaws.bounded_mono (by omega) (hρb i)⟩
  have h3 : G^[3] g ≤ G' g := (iterate_mono hG g (by norm_num)).trans h9
  have h5 : G^[5] g ≤ G' g := (iterate_mono hG g (by norm_num)).trans h9
  refine ⟨γ' ⊕ δ, inferInstance, ⟨W₁, B₁, A₁, hmon₁⟩, c'', ϑ, size_mono hsize'' h3, fun k => (hcH k).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h5) (by linarith)),
    hV F (γ' ⊕ δ) σ K' 𝓛.s r ⟨W₁, B₁, A₁, hmon₁⟩ ρ c'' 𝓛.e x' ϑ' hindF hmin₁ hW₁0 hB0₁ hAx₁ hρx, hreg, hcoord,
    ⟨θ₁, 1, BoundedLaws.bounded_mono (h1.trans h3) (BoundedLaws.bounded_rename hθ _),
      ⟨by simp, by simp; exact Nat.one_le_two_pow⟩, by simp, by simp [ϑ, evalAt, aeval_def]⟩, ?_, ?_⟩
  ·
    refine hS F σ r 𝓛 c₀ x V A (γ' ⊕ δ) ⟨W₁, B₁, A₁, hmon₁⟩ c'' (Sum.inl ∘ j) ϑ hEnl.1 hAt hreg hcoord ?_
    intro S _ _ t' θ' hWθ hBu
    let A₂ : (γ' ⊕ δ) ⊕ (σ ⊕ Fin r) → Polynomial (MvPolynomial ((γ' ⊕ δ) ⊕ Fin 𝓛.s) ℤ) :=
      Sum.elim (fun k => B₁ * Polynomial.C (X (.inl k))) A₁
    have hgenA : (fun l => evalRoot (algebraMap F K' ∘ c'') (x' ∘ free 𝓛) ϑ' (A₂ l) /
        evalRoot (algebraMap F K' ∘ c'') (x' ∘ free 𝓛) ϑ' B₁) = Sum.elim (algebraMap F K' ∘ c'') x' := by
      funext l
      rcases l with k | l
      · simp only [A₂, Sum.elim_inl, evalRoot, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hB0₁ ⊢
        rw [mul_div_cancel_left₀ _ hB0₁]; simp [evalAt]
      · simp only [A₂, Sum.elim_inr]; rw [← hAx₁ l, mul_div_cancel_left₀ _ hB0₁]
    have hspecA : (fun l => evalRoot (algebraMap F S ∘ c'') t' θ' (A₂ l) *
        Ring.inverse (evalRoot (algebraMap F S ∘ c'') t' θ' B₁)) = Sum.elim (algebraMap F S ∘ c'')
          (fun l => evalRoot (algebraMap F S ∘ c'') t' θ' (A₁ l) *
            Ring.inverse (evalRoot (algebraMap F S ∘ c'') t' θ' B₁)) := by
      funext l
      rcases l with k | l
      · have hv := Ring.mul_inverse_cancel _ hBu
        simp only [A₂, Sum.elim_inl, evalRoot, Polynomial.eval₂_mul, Polynomial.eval₂_C] at hv ⊢
        rw [mul_comm (Polynomial.eval₂ _ _ B₁), mul_assoc, hv, mul_one]; simp [evalAt]
      · rfl
    refine ⟨fun i => ?_, fun i => ?_⟩
    · by_cases hi : i ∈ Set.range (free 𝓛)
      · exact Or.inr hi
      left
      have hiT : i ∉ T := by
        rw [hT, Finset.mem_map]; rintro ⟨b, -, hb'⟩; exact hi ⟨b, hb'⟩
      have hf0 : aeval (Sum.elim (algebraMap F K' ∘ c'') x') (rename (Sum.map (Sum.inl ∘ j) id) (system 𝓛 i)) = 0 := by
        rw [aeval_rename]
        have heq : Sum.elim (algebraMap F K' ∘ c'') x' ∘ Sum.map (Sum.inl ∘ j) id =
            Sum.elim (algebraMap F K' ∘ c₀) x' := by
          funext l; rcases l with k | l
          · simp [c'', ← hEnl.1]
          · rfl
        rw [heq]; exact hzero i hiT
      have hgen : evalRoot (algebraMap F K' ∘ c'') (x' ∘ free 𝓛) ϑ'
          (cleared B₁ A₂ (rename (Sum.map (Sum.inl ∘ j) id) (system 𝓛 i))) = 0 := by
        rw [evalRoot_cleared _ _ _ _ _ _ hB0₁, hgenA, hf0, mul_zero]
      have h := hGV F (γ' ⊕ δ) (Fin 𝓛.s) K' S c'' (x' ∘ free 𝓛) ϑ' W₁ _ hindF hmon₁ hmin₁ hW₁0 hgen t' θ' hWθ
      rw [evalRoot_cleared_unit _ _ _ _ _ _ hBu, hspecA] at h
      exact (hBu.pow _).mul_right_eq_zero.1 h
    · have hgen : evalRoot (algebraMap F K' ∘ c'') (x' ∘ free 𝓛) ϑ'
          (A₁ (free 𝓛 i) - B₁ * Polynomial.C (X (.inr i))) = 0 := by
        have := hAx₁ (free 𝓛 i)
        simp only [evalRoot, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at this ⊢
        rw [← this]; simp [evalAt]
      have h := hGV F (γ' ⊕ δ) (Fin 𝓛.s) K' S c'' (x' ∘ free 𝓛) ϑ' W₁ _ hindF hmon₁ hmin₁ hW₁0 hgen t' θ' hWθ
      simp only [evalRoot, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
      have hv := Ring.mul_inverse_cancel _ hBu
      simp only [evalRoot] at hv ⊢
      rw [sub_eq_zero.1 h, mul_right_comm, hv, one_mul]
      simp [evalAt]
  ·
    intro E _ _ z t₀ ϑ₀ h hz hreg₀ hspan₀
    have hH5 : 1 ≤ (G^[5] g : ℝ) * height c₀ := by
      have : (1 : ℝ) ≤ G^[5] g := by exact_mod_cast h1G.trans (iterate_mono hG g (i := 1) (j := 5) (by norm_num))
      nlinarith
    rcases hSSO hGV a G hG (hNRO hGV a G hG hInv hQH) F (γ' ⊕ δ) σ 𝓛.s r (G^[3] g) ⟨W₁, B₁, A₁, hmon₁⟩ ρ c'' t ϑ
        (G^[5] g * height c₀) K' (x' ∘ free 𝓛) ϑ' ha hsize'' hH5 hcH hreg hindF hW₁0 hover E z t₀ ϑ₀ h hz hreg₀
        hspan₀ with hR | hR
    · left
      have h7 : G^[4] (G^[3] g) = G^[7] g := (Function.iterate_add_apply G 4 3 g).symm
      have h57 : G^[7] g * G^[5] g ≤ G^[8] g := mul_le_iterate hG g (by norm_num) (by norm_num)
      have h89 : G^[8] g ≤ G^[9] g := iterate_mono hG g (by norm_num)
      refine hasRelation_mono hR (by rw [h7]; omega) ?_
      rw [h7]
      have u5 : (1 : ℝ) ≤ G^[5] g := by exact_mod_cast h1G.trans (iterate_mono hG g (i := 1) (j := 5) (by norm_num))
      have u75 : ((G^[7] g : ℕ) : ℝ) * G^[5] g ≤ G' g := by exact_mod_cast h57.trans (h89.trans h9)
      exact mul_add_le_of_le (Nat.cast_nonneg _) u5 u75 hheight (abs_nonneg h)
    · exact Or.inr hR

end AbcNumberFields.Extra.Points.ComponentAtPointOf
