module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.ModelStatements
public import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.PolynomialSizes

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Fibre
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.V.Taylor AbcNumberFields.V.FrameModel
  AbcNumberFields.V.EffectiveHeightInequalities.BoundedLaws
open AbcNumberFields.V.EffSharp.Adjunction (subst RelativeLift)
open AbcNumberFields.V.EffSharp (IsLocal)
open AbcNumberFields.SharpDiscriminant.Core (Model)
open Fintype (card)

namespace ModelSpecialisation

section Point
variable {K F : Type} [Field K] [Field F] (z : Point K F)

theorem val_coe (y : z.A) : z.val y = z.φ y := by
  simp [Point.val]

theorem val_zero : z.val 0 = 0 := by
  simpa using val_coe z 0

theorem val_mul {y y' : K} (hy : y ∈ z.A) (hy' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  have h := val_coe z (⟨y, hy⟩ * ⟨y', hy'⟩)
  rw [map_mul, ← val_coe, ← val_coe] at h
  exact h

variable [Algebra F K] (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)

def evalHom {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) : MvPolynomial (γ ⊕ σ) ℤ →+* z.A :=
  eval₂Hom (Int.castRingHom z.A) (Sum.elim (fun k => ⟨algebraMap F K (c k), (hF _).1⟩) fun i => ⟨u i, hu i⟩)

def evalHomF {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) : MvPolynomial σ F →+* z.A :=
  eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hF f).1) fun i => ⟨u i, hu i⟩

include hF

theorem subtype_comp_evalHom {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (evalHom z hF c u hu) = evalAt (algebraMap F K ∘ c) u := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [evalHom, evalAt]
  · rintro (k | i) <;> simp [evalHom, evalAt]

theorem φ_comp_evalHom {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (evalHom z hF c u hu) = evalAt c (z.val ∘ u) := by
  apply MvPolynomial.ringHom_ext
  · intro n; simp [evalHom, evalAt]
  · rintro (k | i)
    · simp only [evalHom, RingHom.comp_apply, evalAt, coe_eval₂Hom, eval₂_X, Sum.elim_inl]
      rw [← val_coe]
      exact (hF _).2
    · simp only [evalHom, RingHom.comp_apply, evalAt, coe_eval₂Hom, eval₂_X, Sum.elim_inr, Function.comp_apply]
      rw [← val_coe]

theorem subtype_comp_evalHomF {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.A.subtype.comp (evalHomF z hF u hu) = (aeval u).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f; simp [evalHomF]
  · intro i; simp [evalHomF]

theorem φ_comp_evalHomF {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) :
    z.φ.comp (evalHomF z hF u hu) = (aeval (z.val ∘ u)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro f
    simp only [evalHomF, RingHom.comp_apply, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    rw [← val_coe]
    exact (hF f).2
  · intro i
    simp only [evalHomF, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      aeval_X, Function.comp_apply]
    rw [← val_coe]

theorem evalAt_val {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    evalAt (algebraMap F K ∘ c) u P ∈ z.A ∧ z.val (evalAt (algebraMap F K ∘ c) u P) = evalAt c (z.val ∘ u) P := by
  have e1 : evalAt (algebraMap F K ∘ c) u P = (evalHom z hF c u hu P : K) :=
    (RingHom.congr_fun (subtype_comp_evalHom z hF c u hu) P).symm
  refine ⟨e1 ▸ (evalHom z hF c u hu P).2, ?_⟩
  rw [e1, val_coe, ← RingHom.comp_apply, φ_comp_evalHom z hF c u hu]

theorem evalRoot_val {γ σ : Type} (c : γ → F) (u : σ → K) (hu : ∀ i, u i ∈ z.A) {Θ : K} (hΘ : Θ ∈ z.A)
    (q : Polynomial (MvPolynomial (γ ⊕ σ) ℤ)) :
    evalRoot (algebraMap F K ∘ c) u Θ q ∈ z.A ∧
      z.val (evalRoot (algebraMap F K ∘ c) u Θ q) = evalRoot c (z.val ∘ u) (z.val Θ) q := by
  let ψ := Polynomial.eval₂RingHom (evalHom z hF c u hu) ⟨Θ, hΘ⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (evalAt (algebraMap F K ∘ c) u) Θ := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← subtype_comp_evalHom z hF c u hu]
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (evalAt c (z.val ∘ u)) (z.val Θ) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp [ψ, ← φ_comp_evalHom z hF c u hu]
    · simp [ψ, val_coe z ⟨Θ, hΘ⟩]
  have e1 : evalRoot (algebraMap F K ∘ c) u Θ q = (ψ q : K) := (RingHom.congr_fun h1 q).symm
  refine ⟨e1 ▸ (ψ q).2, ?_⟩
  rw [e1, val_coe, ← RingHom.comp_apply, h2]
  rfl

theorem eval₂_val {σ : Type} (u : σ → K) (hu : ∀ i, u i ∈ z.A) {y : K} (hy : y ∈ z.A)
    (R : Polynomial (MvPolynomial σ F)) :
    R.eval₂ (aeval u).toRingHom y ∈ z.A ∧
      z.val (R.eval₂ (aeval u).toRingHom y) = R.eval₂ (aeval (z.val ∘ u)).toRingHom (z.val y) := by
  let ψ := Polynomial.eval₂RingHom (evalHomF z hF u hu) ⟨y, hy⟩
  have h1 : z.A.subtype.comp ψ = Polynomial.eval₂RingHom (aeval u).toRingHom y := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (subtype_comp_evalHomF z hF u hu) p
    · simp [ψ]
  have h2 : z.φ.comp ψ = Polynomial.eval₂RingHom (aeval (z.val ∘ u)).toRingHom (z.val y) := by
    apply Polynomial.ringHom_ext
    · intro p
      simpa [ψ] using RingHom.congr_fun (φ_comp_evalHomF z hF u hu) p
    · simp [ψ, val_coe z ⟨y, hy⟩]
  have e1 : R.eval₂ (aeval u).toRingHom y = (ψ R : K) := (RingHom.congr_fun h1 R).symm
  refine ⟨e1 ▸ (ψ R).2, ?_⟩
  rw [e1, val_coe, ← RingHom.comp_apply, h2]
  rfl

end Point

section Polynomials
variable {γ σ F : Type} [Field F]

theorem evalAt_eq_aeval {S : Type} [CommRing S] (c : γ → S) (x : σ → S) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    evalAt c x P = aeval (Sum.elim c x) P := by
  rw [evalAt, aeval_def, algebraMap_int_eq]
  rfl

theorem evalAt_rename {γ' S : Type} [CommRing S] (j : γ → γ') (c : γ' → S) (x : σ → S)
    (P : MvPolynomial (γ ⊕ σ) ℤ) : evalAt c x (rename (Sum.map j id) P) = evalAt (c ∘ j) x P := by
  rw [evalAt_eq_aeval, evalAt_eq_aeval, aeval_rename, Sum.elim_comp_map]
  rfl

theorem aeval_subst {L : Type} [CommRing L] [Algebra F L] (c : γ → F) (u : σ → L) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (subst c P) = evalAt (algebraMap F L ∘ c) u P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp [subst, evalAt]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp [evalAt]

theorem aeval_subst_self (c : γ → F) (u : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval u (subst c P) = evalAt c u P :=
  aeval_subst c u P

theorem subst_algebraMap {K : Type} [Field K] [Algebra F K] (c : γ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    subst (algebraMap F K ∘ c) P = MvPolynomial.map (algebraMap F K) (subst c P) := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [subst, eq_intCast, map_intCast]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases n with k | i <;> simp

theorem etaleAt_of_algebraMap {ι K : Type} [Fintype ι] [Field K] [Algebra F K] (T : Finset ι) (c : γ → F)
    (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → K)
    (h : EtaleAt T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x) : EtaleAt T (fun i => subst c (ρ i)) x := by
  simpa only [EtaleAt, subst_algebraMap, pderiv_map, MvPolynomial.aeval_map_algebraMap] using h

end Polynomials

section Lowest
variable {γ ι F : Type} [Field F] {s : ℕ} (e : Fin s ↪ ι)

def index (t : Finset.univ.map e) : Fin s := (Finset.mem_map.1 t.2).choose

theorem e_index (t : Finset.univ.map e) : e (index e t) = t := (Finset.mem_map.1 t.2).choose_spec.2

def regroup : γ ⊕ Option (Finset.univ.map e) → Option (γ ⊕ Fin s) :=
  Sum.elim (fun k => some (.inl k)) fun o => o.elim none fun t => some (.inr (index e t))

def substHom {σ : Type} (c : γ → F) : MvPolynomial (γ ⊕ σ) ℤ →+* MvPolynomial σ F :=
  (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom

def lowestForm (c : γ → F) (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) :
    Polynomial (MvPolynomial (Fin s) F) :=
  (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (regroup e) P)).map (substHom c)

theorem aeval_subst_eq_eval₂ {L : Type} [CommRing L] [Algebra F L] (c : γ → F)
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (y : L) (w : Fin s → L) :
    aeval (fun o => o.elim y fun t => w (index e t)) (subst c P) = (lowestForm e c P).eval₂ (aeval w).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    simp only [subst, lowestForm, eq_intCast]
    rw [← Polynomial.coe_eval₂RingHom]
    simp only [map_intCast, Polynomial.map_intCast]
  | add p q hp hq =>
    simp only [subst, map_add, Polynomial.map_add, Polynomial.eval₂_add, lowestForm] at hp hq ⊢; rw [hp, hq]
  | mul_X p n hp =>
    simp only [subst, map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, lowestForm] at hp ⊢
    rw [hp]
    congr 1
    rcases n with k | _ | t
    · simp [regroup, substHom, optionEquivLeft_X_some]
    · simp [regroup, substHom, optionEquivLeft_X_none]
    · simp [regroup, substHom, optionEquivLeft_X_some]

end Lowest

section Relation
variable {γ ι K F : Type} [Field K] [Field F] [NumberField F] [Algebra F K] [Fintype γ] {s : ℕ}

theorem hasRelation_mono {σ : Type} {d d' : ℕ} {r r' : ℝ} {t : σ → F} (h : HasRelation d r t) (hd : d ≤ d')
    (hr : r ≤ r') : HasRelation d' r' t :=
  let ⟨H, h0, hdeg, hc, hv⟩ := h
  ⟨H, h0, hdeg.trans hd, fun α => (hc α).trans hr, hv⟩

theorem hasRelation_of_lowest (relation : RelationOfVanishing) (z : Point K F)
    (hF : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) (e : Fin s ↪ ι) (c : γ → F) {g : ℕ}
    (P : MvPolynomial (γ ⊕ Option (Finset.univ.map e)) ℤ) (hP : Bounded g P) (hP0 : subst c P ≠ 0) (x' : ι → K)
    (x : ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) {y : K} (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hyv : z.val y = 0) (hrel : aeval (fun o => o.elim y fun t => x' t) (subst c P) = 0) :
    HasRelation g ((g + 1) * (1 + ∑ k, ht (c k))) (x ∘ e) := by
  classical
  set Pf := lowestForm e c P with hPf
  have hw : (fun o : Option (Finset.univ.map e) => o.elim y fun t => (x' ∘ e) (index e t)) =
      fun o => o.elim y fun t => x' t := by
    funext o
    cases o with
    | none => rfl
    | some t => simp [e_index]
  have hgen : Pf.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hPf, ← aeval_subst_eq_eval₂, hw]
    exact hrel
  have hne : Pf ≠ 0 := by
    intro h0
    apply hP0
    have h1 := aeval_subst_eq_eval₂ e c P (L := MvPolynomial (Option (Finset.univ.map e)) F) (X none)
      (fun i => X (some ⟨e i, Finset.mem_map_of_mem e (Finset.mem_univ i)⟩))
    have hX : (fun o : Option (Finset.univ.map e) => o.elim (X none) fun t =>
        (X (some ⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩) :
          MvPolynomial (Option (Finset.univ.map e)) F)) = X := by
      funext o
      cases o with
      | none => rfl
      | some t =>
        have ht : (⟨e (index e t), Finset.mem_map_of_mem e (Finset.mem_univ _)⟩ : Finset.univ.map e) = t :=
          Subtype.ext (e_index e t)
        simp only [Option.elim_some, ht]
    rw [hX, aeval_X_left_apply] at h1
    rw [h1, ← hPf, h0, Polynomial.eval₂_zero]
  set k := Pf.natTrailingDegree with hk
  obtain ⟨R, hR⟩ : Polynomial.X ^ k ∣ Pf :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hk0 : Pf.coeff k ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hne
  have hR0 : R.coeff 0 = Pf.coeff k := by
    have h := Polynomial.coeff_X_pow_mul R k 0
    rw [zero_add] at h
    rw [hR, h]
  have hRgen : R.eval₂ (aeval (x' ∘ e)).toRingHom y = 0 := by
    rw [hR, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hgen
    exact (mul_eq_zero.mp hgen).resolve_left (pow_ne_zero _ hy0)
  obtain ⟨-, hval⟩ := eval₂_val z hF (x' ∘ e) (fun i => (hx _).1) hy R
  have hxe : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  rw [hRgen, val_zero, hxe, hyv, Polynomial.eval₂_at_zero, hR0] at hval
  set q := (optionEquivLeft ℤ (γ ⊕ Fin s) (rename (regroup e) P)).coeff k
  have hq : Pf.coeff k = subst c q := Polynomial.coeff_map _ _
  refine relation g s F γ c q (x ∘ e) ((boundedPoly_optionEquivLeft (bounded_rename hP _)).2 k) ?_ ?_
  · rw [← hq]
    exact hk0
  · rw [← hq]
    simpa using hval.symm

end Relation

section Bounds
variable {a : ℕ} {G : ℕ → ℕ}

theorem cube_le_apply (hG : IsMonotoneDominating a G) (b : ℕ) : (a + b + 2) ^ 3 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold fair
  exact Nat.pow_le_pow_right (by omega)
    (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))

theorem le_apply (hG : IsMonotoneDominating a G) (b : ℕ) : a + b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by norm_num) _) (cube_le_apply hG b)

theorem le_iterate (hG : IsMonotoneDominating a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((le_apply hG _).trans' (by omega))

theorem iterate_le_iterate (hG : IsMonotoneDominating a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' := by
  refine (Monotone.iterate hG.1 i hb).trans ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact Monotone.iterate hG.1 i (le_iterate hG d b')

theorem mul_le_apply (hG : IsMonotoneDominating a G) {A B M : ℕ} (hA : A ≤ M + 1) (hB : B ≤ M) : A * (1 + B * B) ≤ G M := by
  refine le_trans ?_ (cube_le_apply hG M)
  have h1 : A * (1 + B * B) ≤ (M + 1) * (1 + M * M) := Nat.mul_le_mul hA (by nlinarith)
  refine h1.trans (le_trans ?_ (Nat.pow_le_pow_left (by omega : M + 2 ≤ a + M + 2) 3))
  ring_nf
  nlinarith

theorem real_le {A B M : ℕ} {S C Y : ℝ} (hS : 0 ≤ S) (hY : 0 ≤ Y) (hC : C ≤ B * (B * (1 + S)))
    (hM : A * (1 + B * B) ≤ M) : A * (1 + C + Y) ≤ M * (1 + S + Y) := by
  have hM' : (A : ℝ) * (1 + B * B) ≤ M := by exact_mod_cast hM
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have h0 : 0 ≤ (A : ℝ) * (S + B * B * Y) := by positivity
  calc (A : ℝ) * (1 + C + Y) ≤ A * (1 + B * (B * (1 + S)) + Y) := by gcongr
    _ ≤ A * (1 + B * B) * (1 + S + Y) := by nlinarith
    _ ≤ M * (1 + S + Y) := mul_le_mul_of_nonneg_right hM' (by positivity)

end Bounds

section Model
variable {F : Type} [Field F]

theorem boundedPoly_mono {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : BoundedPoly g q) : BoundedPoly g' q :=
  ⟨hq.1.trans h, fun k => bounded_mono h (hq.2 k)⟩

theorem valid_mono {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ} {𝓜 : Model γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} {g g' : ℕ} (h : g ≤ g') (hv : Valid g 𝓜 I) : Valid g' 𝓜 I :=
  ⟨hv.1, hv.2.1, hv.2.2.1.trans h, bounded_mono h hv.2.2.2.1, boundedPoly_mono h hv.2.2.2.2.1,
    fun f => boundedPoly_mono h (hv.2.2.2.2.2.1 f), fun β => bounded_mono h (hv.2.2.2.2.2.2 β)⟩

theorem zero_le_ht [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (Height.zero_le_logHeight₁ y) (Nat.cast_nonneg _)

theorem quotOfSize_symbol {γ ι : Type} {s N : ℕ} (c : γ → F) (x : ι → F) (e : Fin s ↪ ι)
    (θ : MvPolynomial (γ ⊕ ι) ℤ) (el : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (dl : MvPolynomial (γ ⊕ Fin s) ℤ)
    (hθ : Bounded N θ) (hel : BoundedPoly N el) (hdl : Bounded N dl) {v : F} (hD : evalAt c (x ∘ e) dl ≠ 0)
    (hv : evalAt c (x ∘ e) dl * v = evalRoot c (x ∘ e) (evalAt c x θ) el) :
    QuotOfSize ((N + 1) ^ 2) (Sum.elim c x) v := by
  have hren : ∀ P : MvPolynomial (γ ⊕ Fin s) ℤ,
      aeval (Sum.elim c x) (rename (Sum.map id e) P) = evalAt c (x ∘ e) P := by
    intro P
    rw [aeval_rename, evalAt_eq_aeval, Sum.elim_comp_map]
    rfl
  have hcomp : (aeval (Sum.elim c x)).toRingHom.comp (rename (Sum.map id e)).toRingHom = evalAt c (x ∘ e) :=
    RingHom.ext fun P => by simpa using hren P
  have hdeg := hel.1
  refine ⟨el.eval₂ (rename (Sum.map id e)).toRingHom θ, rename (Sum.map id e) dl, ?_, ?_, ?_, ?_⟩
  · rw [Polynomial.eval₂_eq_sum_range]
    refine bounded_mono ?_ (bounded_sum _ _ fun i hi =>
      bounded_mono (?_ : N + i * N ≤ N + N * N) (bounded_mul (bounded_rename (hel.2 i) _) (bounded_pow hθ i)))
    · rw [Finset.card_range]
      nlinarith
    · have := Finset.mem_range.1 hi
      have : i ≤ N := by omega
      nlinarith
  · exact bounded_mono (by nlinarith) (bounded_rename hdl _)
  · rw [hren]
    exact hD
  · rw [hren, hv]
    unfold evalRoot
    change _ = (aeval (Sum.elim c x)).toRingHom (el.eval₂ _ θ)
    rw [Polynomial.hom_eval₂, hcomp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← evalAt_eq_aeval]

end Model

end ModelSpecialisation

end AbcNumberFields.Extra.Towers.Fibre

namespace AbcNumberFields.V.Four
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Taylor AbcNumberFields.V.FrameModel AbcNumberFields.V.EffectiveHeightInequalities.BoundedLaws
  AbcNumberFields.Extra.Towers.Fibre AbcNumberFields.Extra.Towers.Fibre.ModelSpecialisation
open AbcNumberFields.V.EffSharp.Adjunction (subst RelativeLift)
open Fintype (card)

theorem modelAtPointOf (generic : GenericPointOver) (relation : RelationOfVanishing) (model : GenericModelOf) :
    ModelAtPointOf := by
  intro hlift hfree hcover a G G' hstep hquot hetale hgen hinv g s F γ ι Ψ _ _ _ _ _ c e ρ num den x hs hι hγΨ hρ
    het hx0 hnd
  obtain ⟨hfair, h9⟩ := hstep
  obtain ⟨K, _, _, x', z, hloc, hF, hx, het', hind⟩ := generic hlift F γ ι s c e ρ x het
  have hetF := etaleAt_of_algebraMap _ c ρ x' het'
  obtain ⟨γ', _, c', j, θ, W, B, A, hEn, hθ, hW, hB, hA, hmon, hrest⟩ :=
    hgen g s F K γ ι c e ρ x' hι (by omega) hρ hetF hind
  dsimp only at hrest
  obtain ⟨hWϑ, hmin, hBϑ, hBA⟩ := hrest
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hx l).1
  have hvx : z.val ∘ x' = x := funext fun l => (hx l).2
  have hvxe : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  have hspec : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, evalAt (algebraMap F K ∘ c) x' P ∈ z.A ∧
      z.val (evalAt (algebraMap F K ∘ c) x' P) = evalAt c x P := by
    intro P
    have h := evalAt_val z hF c x' hxA P
    rwa [hvx] at h
  have hren : ∀ P : MvPolynomial (γ ⊕ ι) ℤ,
      evalAt (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) = evalAt (algebraMap F K ∘ c) x' P := by
    intro P
    rw [evalAt_rename, Function.comp_assoc, hEn.1]
  have hne : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, evalAt c x P ≠ 0 →
      evalAt (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) ≠ 0 := by
    intro P hP h0
    rw [hren] at h0
    apply hP
    rw [← (hspec P).2, h0, val_zero]
  have hx'0 : ∀ l, x' l ≠ 0 := fun l h0 => hx0 l (by rw [← (hx l).2, h0, val_zero])
  set g₁ := G g + a + g with hg₁
  have hGg := le_apply hfair g
  have hg₁G : g₁ ≤ G^[2] g := by
    have h := cube_le_apply hfair (G g)
    have h2 : 2 ≤ a + G g + 2 := by omega
    have h3 : 2 * (a + G g + 2) ≤ (a + G g + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul_right _ (le_trans h2 (Nat.le_mul_of_pos_right _ (by omega)))
    rw [show G^[2] g = G (G g) from rfl]
    omega
  have hcard : card γ' + card ι + card Ψ ≤ g₁ := by
    have := hEn.2.1
    omega
  obtain ⟨Φ, _, 𝓜, vg, co, sym, hValid, -, hpt, hvco, huniv⟩ := model hfree hcover a G hfair hinv g₁ s F K γ' ι Ψ
    c' e x' θ W B A (fun f => rename (Sum.map j id) (num f)) (fun f => rename (Sum.map j id) (den f)) hs hcard
    (bounded_mono (by omega) hθ) (boundedPoly_mono (by omega) hW) (boundedPoly_mono (by omega) hB)
    (fun l => boundedPoly_mono (by omega) (hA l)) hmon hind hx'0
    (fun f => ⟨bounded_mono (by omega) (bounded_rename (hnd f).1 _),
      bounded_mono (by omega) (bounded_rename (hnd f).2.1 _), hne _ (hnd f).2.2.1, hne _ (hnd f).2.2.2⟩)
    hWϑ hmin hBϑ hBA
  set N := G^[4] g₁ with hN
  have hN6 : N ≤ G^[6] g := by
    rw [hN, show G^[6] g = G^[4] (G^[2] g) from (Function.iterate_add_apply G 4 2 g)]
    exact iterate_le_iterate hfair le_rfl hg₁G
  have hit : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi => (iterate_le_iterate hfair hi le_rfl).trans (h9 g)
  have hGN : G g ≤ N := by
    have h := iterate_le_iterate hfair (i := 1) (j := 4) (by norm_num) (show g ≤ g₁ by omega)
    rw [Function.iterate_one] at h
    exact h
  have hG7 : G (G^[6] g) ≤ G' g := by
    rw [← Function.iterate_succ_apply' G 6 g]
    exact hit 7 (by omega)
  have hS : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ => zero_le_ht (c k)
  have hC : ∑ k, ht (c' k) ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) := by
    calc ∑ k, ht (c' k) ≤ ∑ _k : γ', (G g : ℝ) * (1 + ∑ k, ht (c k)) :=
          Finset.sum_le_sum fun k _ => hEn.2.2 k
      _ = card γ' * ((G g : ℝ) * (1 + ∑ k, ht (c k))) := by simp [Finset.card_univ]
      _ ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hEn.2.1) (by positivity)
  by_cases hDl : evalAt c' (x ∘ e) 𝓜.dl = 0
  · left
    have hsub : subst c' 𝓜.dl ≠ 0 := by
      intro h0
      apply hpt.1.ne_zero
      rw [← aeval_subst, h0, map_zero]
    have hvan : aeval (x ∘ e) (subst c' 𝓜.dl) = 0 := by
      rw [aeval_subst_self]
      exact hDl
    have hrel := relation N s F γ' c' 𝓜.dl (x ∘ e) hValid.2.2.2.1 hsub hvan
    have hM : (N + 1) * (1 + G g * G g) ≤ G' g :=
      (mul_le_apply hfair (by omega) (hGN.trans hN6)).trans hG7
    refine hasRelation_mono hrel (hN6.trans (hit 6 (by omega))) ?_
    have := real_le (Y := 0) hS le_rfl hC hM
    simpa using this
  have hit1 : G g ≤ G' g := by
    have h := hit 1 (by omega)
    rwa [Function.iterate_one] at h
  by_cases hBcase : ∃ h : MvPolynomial (γ ⊕ ι) ℤ, Bounded g h ∧ evalAt c x h = 0 ∧
      evalAt (algebraMap F K ∘ c) x' h ≠ 0
  · left
    obtain ⟨h, hh, hh0, hh'⟩ := hBcase
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨P, hP, hP0, hPrel⟩ := hetale g F K γ ι c (Finset.univ.map e) ρ h x' (by omega) hρ hh hetF
    rw [aeval_subst c x' h] at hPrel
    have hrel := hasRelation_of_lowest relation z hF e c P hP hP0 x' x hx (hspec h).1 hh'
      (by rw [(hspec h).2, hh0]) hPrel
    have h2 : G g + 1 ≤ G' g := le_trans (show G g + 1 ≤ G (G g) by have := le_apply hfair (G g); omega)
      (hit 2 (by omega))
    refine hasRelation_mono hrel hit1 (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (by positivity))
  · right
    push Not at hBcase
    obtain ⟨hDmem, hDval⟩ := evalAt_val z hF c' (x' ∘ e) (fun i => hxA _) 𝓜.dl
    rw [hvxe] at hDval
    obtain ⟨hθmem, hθval⟩ := evalAt_val z hF c' x' hxA θ
    rw [hvx] at hθval
    have hvg : ∀ f, vg f ∈ z.A ∧
        evalAt c' (x ∘ e) 𝓜.dl * z.val (vg f) = evalRoot c' (x ∘ e) (evalAt c' x θ) (𝓜.el f) := by
      intro f
      obtain ⟨hEmem, hEval⟩ := evalRoot_val z hF c' (x' ∘ e) (fun i => hxA _) hθmem (𝓜.el f)
      rw [hvxe, hθval] at hEval
      have hinv : (evalAt (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ ∈ z.A :=
        hloc _ hDmem (by rw [hDval]; exact hDl)
      have hmem : vg f ∈ z.A := by
        have h := hpt.2.2 f
        have hq : vg f = (evalAt (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ *
            evalRoot (algebraMap F K ∘ c') (x' ∘ e) (evalAt (algebraMap F K ∘ c') x' θ) (𝓜.el f) := by
          rw [← h, inv_mul_cancel_left₀ hpt.1.ne_zero]
        rw [hq]
        exact z.A.mul_mem hinv hEmem
      refine ⟨hmem, ?_⟩
      rw [← hDval, ← val_mul z hDmem hmem, hpt.2.2 f, hEval]
    have hWx : evalRoot c' (x ∘ e) (evalAt c' x θ) 𝓜.W = 0 := by
      obtain ⟨-, hWhittaker_value_on_shell⟩ := evalRoot_val z hF c' (x' ∘ e) (fun i => hxA _) hθmem 𝓜.W
      rw [hvxe, hθval, hpt.2.1, val_zero] at hWhittaker_value_on_shell
      exact hWhittaker_value_on_shell.symm
    refine ⟨γ', Φ, inferInstance, inferInstance, 𝓜, c', j, evalAt c' x θ, fun f => z.val (vg f), co, sym,
      ⟨hEn.1, hEn.2.1.trans hit1, fun k => (hEn.2.2 k).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hit1) (by positivity))⟩,
      valid_mono (hN6.trans (hit 6 (by omega))) hValid, ⟨isUnit_iff_ne_zero.mpr hDl, hWx, fun f => (hvg f).2⟩,
      ?_, ?_, ?_⟩
    · funext l
      simp only [Function.comp_apply]
      rw [show vg (co l) = x' l from congrFun hvco l, (hx l).2]
    · intro f
      have hq := quotOfSize_symbol c' x e θ (𝓜.el f) 𝓜.dl (bounded_mono hGN hθ) (hValid.2.2.2.2.2.1 f)
        hValid.2.2.2.1 hDl (hvg f).2
      have hht := hquot ((N + 1) ^ 2) F (γ' ⊕ ι) (Sum.elim c' x) _ hq
      rw [Fintype.sum_sum_type] at hht
      simp only [Sum.elim_inl, Sum.elim_inr] at hht
      have hsq : (N + 1) ^ 2 ≤ G N := by
        refine le_trans ?_ (cube_le_apply hfair N)
        calc (N + 1) ^ 2 ≤ (a + N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (a + N + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hY : G ((N + 1) ^ 2) ≤ G^[8] g := by
        have h := iterate_le_iterate hfair (i := 2) (j := 2) le_rfl hN6
        rw [← Function.iterate_add_apply] at h
        exact le_trans (hfair.1 hsq) h
      have hG8 : G g ≤ G^[8] g := by
        have h := iterate_le_iterate hfair (i := 1) (j := 8) (by norm_num) (le_refl g)
        rwa [Function.iterate_one] at h
      have hG9 : G (G^[8] g) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G 8 g]
        exact h9 g
      have hM : G ((N + 1) ^ 2) * (1 + G g * G g) ≤ G' g :=
        (mul_le_apply hfair (by omega) hG8).trans hG9
      have hX : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg fun l _ => zero_le_ht _
      rw [← add_assoc] at hht
      exact hht.trans (real_le hS hX hC hM)
    · intro S _ c'' T Θ v' hsat hpt'
      obtain ⟨h1, h2, h3⟩ := huniv S c'' T Θ v' hsat hpt'
      refine ⟨h1, fun f => ?_, fun h hh hh0 => ?_⟩
      · simpa only [evalAt_rename] using h2 f
      · have h4 := h3 (rename (Sum.map j id) h) (by rw [hren]; exact hBcase h hh hh0)
        rwa [evalAt_rename] at h4

end AbcNumberFields.V.Four
