module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.IntegralDirections.Degrees
public import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.IntegralDirections.Generic

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal.IntegralDirections
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four
open Fintype (card)
open AbcNumberFields.Extra.Towers.Normal.IntegralDirections.Slopes AbcNumberFields.Extra.Towers.Normal.IntegralDirections.Degrees AbcNumberFields.Extra.Towers.Normal.IntegralDirections.Generic

section Assembly
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] {s r : ℕ}
  (𝒮 : Sheet γ s (σ ⊕ Fin r)) (ck : γ → k)

def relNum (dk : γ → k) (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    Option (Fin s → σ ⊕ Fin r) → MvPolynomial (Option (Fin s)) k :=
  fun o => Option.elim o (reducedNum 𝒮 ck dk I l) fun I' => slopeDen 𝒮 ck * minorNum 𝒮 ck I'

def relDen (I : Fin s → σ ⊕ Fin r) : MvPolynomial (Option (Fin s)) k := slopeDen 𝒮 ck * minorNum 𝒮 ck I

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem eval₂_optionEquivLeft {S : Type} [CommRing S] [Algebra k S] (t : Fin s → S) (ϑ : S)
    (p : MvPolynomial (Option (Fin s)) k) :
    (optionEquivLeft k (Fin s) p).eval₂ (aeval t).toRingHom ϑ = aeval (point t ϑ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p n hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases n with
    | none => simp [optionEquivLeft_X_none, point]
    | some i => simp [optionEquivLeft_X_some, point]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem aeval_optionEquivLeft (ϑ : GenericField k s) (p : MvPolynomial (Option (Fin s)) k) :
    Polynomial.aeval ϑ (optionEquivLeft k (Fin s) p) = aeval (point genericT ϑ) p := by
  have hmap : algebraMap (MvPolynomial (Fin s) k) (GenericField k s) = (aeval genericT).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => by simp [genericT])
    simp [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin s) k) (GenericField k s)]
  rw [Polynomial.aeval_def, hmap, eval₂_optionEquivLeft]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem optionEquivLeft_subst (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    optionEquivLeft k (Fin s) (subst ck h) =
      h.map (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (ck g)) X)) := by
  have hc : (optionEquivLeft k (Fin s)).toRingHom.comp
      (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (ck g)) (fun i => X (some i)))) =
      Polynomial.C.comp (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (ck g)) X)) := by
    refine MvPolynomial.ringHom_ext (fun n => by simp) (fun i => ?_)
    cases i <;> simp [optionEquivLeft_C, optionEquivLeft_X_some]
  have := Polynomial.hom_eval₂ h
    (eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (ck g)) (fun i => X (some i))))
    (optionEquivLeft k (Fin s)).toRingHom (X none)
  simp only [subst]
  rw [show (optionEquivLeft k (Fin s)) _ = (optionEquivLeft k (Fin s)).toRingHom _ from rfl, this, hc]
  simp [optionEquivLeft_X_none, Polynomial.map]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem monic_optionEquivLeft_subst : (optionEquivLeft k (Fin s) (subst ck 𝒮.W)).Monic := by
  rw [optionEquivLeft_subst]
  exact 𝒮.monic.map _

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem natDegree_optionEquivLeft_subst_le : (optionEquivLeft k (Fin s) (subst ck 𝒮.W)).natDegree ≤ 𝒮.W.natDegree := by
  rw [optionEquivLeft_subst]
  exact Polynomial.natDegree_map_le

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem algebraicIndependent_genericT : AlgebraicIndependent k (genericT : Fin s → GenericField k s) := by
  have hinj : Function.Injective (IsScalarTower.toAlgHom k (MvPolynomial (Fin s) k) (GenericField k s)) := by
    rw [IsScalarTower.coe_toAlgHom', IsScalarTower.algebraMap_eq (MvPolynomial (Fin s) k)
      (FractionRing (MvPolynomial (Fin s) k)) (GenericField k s), RingHom.coe_comp]
    exact (algebraMap (FractionRing (MvPolynomial (Fin s) k)) (GenericField k s)).injective.comp
      (IsFractionRing.injective _ _)
  have h := (MvPolynomial.algebraicIndependent_X (Fin s) k).map' hinj
  have he : (IsScalarTower.toAlgHom k (MvPolynomial (Fin s) k) (GenericField k s)) ∘ X = genericT := by
    funext i
    simp [genericT]
  rwa [he] at h

theorem le_and_mul_self_le_of_fair {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (b : ℕ) : b ≤ G b ∧ b * b ≤ G b := by
  have h1 : 1 ≤ a + b + 2 := by omega
  have h2 : 2 ≤ (a + 10) ^ 2 := by nlinarith
  have hsq : b * b ≤ (a + b + 2) ^ 2 := by nlinarith
  have hp : (a + b + 2) ^ 2 ≤ fair a b := Nat.pow_le_pow_right h1 h2
  refine ⟨?_, hsq.trans (hp.trans (hG.2 b))⟩
  have : b ≤ (a + b + 2) ^ 2 := by nlinarith
  exact this.trans (hp.trans (hG.2 b))

theorem mul_le_of_step {a : ℕ} {G G' : ℕ → ℕ} (hS : Step a G G') (g : ℕ) : g * G (fair a g) ≤ G' g := by
  have hF := hS.1
  have hmono : Monotone fun n => G^[n] g := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [Function.iterate_succ_apply']
    exact (le_and_mul_self_le_of_fair hF _).1
  have h1 : fair a g ≤ G g := hF.2 g
  have h2 : G (fair a g) ≤ G (G g) := hF.1 h1
  have h3 : g ≤ G (G g) := (le_and_mul_self_le_of_fair hF g).1.trans (le_and_mul_self_le_of_fair hF (G g)).1
  have h4 : G (G g) * G (G g) ≤ G (G (G g)) := (le_and_mul_self_le_of_fair hF _).2
  have h5 : G (G (G g)) ≤ G' g := by
    have : G^[3] g ≤ G^[9] g := hmono (by norm_num)
    exact this.trans (hS.2 g)
  calc g * G (fair a g) ≤ G (G g) * G (G g) := Nat.mul_le_mul h3 h2
    _ ≤ G' g := h4.trans h5

theorem totalDegree_map_le {ι R T : Type} [CommSemiring R] [CommSemiring T] (f : R →+* T) (p : MvPolynomial ι R) :
    (map f p).totalDegree ≤ p.totalDegree := by
  classical
  exact Finset.sup_mono (support_map_subset f p)

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
theorem fg_top_of_fg {Ω : Type} [Field Ω] [CharZero Ω] {κ : IntermediateField ℚ Ω} (h : κ.FG) :
    (⊤ : IntermediateField ℚ κ).FG :=
  IntermediateField.fg_top_iff.mpr (IntermediateField.essFiniteType_iff.mpr h)

end Assembly

section Relation
variable {γ σ k : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field k] [CharZero k] {s r : ℕ}
  (𝒮 : Sheet γ s (σ ⊕ Fin r)) (ck : γ → k)

theorem exists_root_relation {a : ℕ} {G : ℕ → ℕ} (hDeg : IntegralDegree a G) (hLog : Bertini.LogPlace)
    (hDual : Bertini.DualDerivations) (hExt : Bertini.DerivationExt) (hSlope : DerivationSlope)
    (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k) {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ}
    {g : ℕ} (hg : 𝒮.Size ρ g) (hs : s ≤ card σ) (ha : card σ + r ≤ a) (ϑ : GenericField k s)
    (hW : aeval (point genericT ϑ) (subst ck 𝒮.W) = 0) (I : Fin s → σ ⊕ Fin r)
    (hd : aeval (point genericT ϑ) (relDen 𝒮 ck I) ≠ 0) (l : σ ⊕ Fin r) :
    ∃ q : Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k), q.Monic ∧ q.natDegree ≤ G (fair a g) ∧
      (∀ n, (q.coeff n).totalDegree ≤ G (fair a g)) ∧
      q.eval₂ (aeval fun i => aeval (point genericT ϑ) (relNum 𝒮 ck (fun x => D (ck x)) I l (some i)) /
          aeval (point genericT ϑ) (relDen 𝒮 ck I)).toRingHom
        (aeval (point genericT ϑ) (relNum 𝒮 ck (fun x => D (ck x)) I l none) /
          aeval (point genericT ϑ) (relDen 𝒮 ck I)) = 0 := by
  set pt := point genericT ϑ
  set f : Option (Fin s → σ ⊕ Fin r) → GenericField k s :=
    fun o => aeval pt (relNum 𝒮 ck (fun x => D (ck x)) I l o) / aeval pt (relDen 𝒮 ck I) with hf
  have hsa : s ≤ a := by omega
  have hW0 : subst ck 𝒮.W ≠ 0 := by
    intro h0
    have := (monic_optionEquivLeft_subst 𝒮 ck).ne_zero
    rw [h0, map_zero] at this
    exact this rfl
  have hdeg := fun I' => degrees_le 𝒮 ck hg hs ha (fun x => D (ck x)) I' l
  have hP : aeval pt (slopeDen 𝒮 ck) ≠ 0 := by
    intro h0; apply hd; simp [relDen, h0]
  have hnum : ∀ o, (relNum 𝒮 ck (fun x => D (ck x)) I l o).totalDegree ≤ fair a g ∧
      aeval pt (relDen 𝒮 ck I) * f o = aeval pt (relNum 𝒮 ck (fun x => D (ck x)) I l o) := by
    intro o
    refine ⟨?_, mul_div_cancel₀ _ hd⟩
    cases o with
    | none => exact (hdeg I).2.2
    | some I' => exact (hdeg I').2.1
  have hratio : (f ∘ some) = fun I' => aeval pt (minorNum 𝒮 ck I') / aeval pt (minorNum 𝒮 ck I) := by
    funext I'
    simp only [Function.comp, hf, relNum, relDen, Option.elim, map_mul]
    exact mul_div_mul_left _ _ hP
  have hint := isIntegral_generic 𝒮 ck hLog hDual hExt hSlope hfg D ϑ hW I hd l
  obtain ⟨q, hq, hqd, hqc, hqe⟩ := hDeg (fair a g) s k (GenericField k s) (Fin s → σ ⊕ Fin r) pt (subst ck 𝒮.W)
    (relDen 𝒮 ck I) (relNum 𝒮 ck (fun x => D (ck x)) I l) f hsa hW0 (hdeg I).1 hW (hdeg I).2.1 hd hnum
    (algebraicIndependent_genericT (k := k)) (by rw [hratio]; exact hint)
  exact ⟨q, hq, hqd, hqc, hqe⟩

theorem exists_generic_relation {a : ℕ} {G G' : ℕ → ℕ} (hStep : Step a G G') (hDeg : IntegralDegree a G)
    (hLog : Bertini.LogPlace) (hDual : Bertini.DualDerivations) (hExt : Bertini.DerivationExt)
    (hSlope : DerivationSlope) (hfg : (⊤ : IntermediateField ℚ k).FG) (D : Derivation ℚ k k)
    {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {g : ℕ} (hg : 𝒮.Size ρ g) (hs : s ≤ card σ) (ha : card σ + r ≤ a)
    (I : Fin s → σ ⊕ Fin r) (l : σ ⊕ Fin r) :
    ∃ Q : Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k), Q.Monic ∧ Q.natDegree = G' g ∧
      (∀ n, (Q.coeff n).totalDegree ≤ G' g) ∧ ∀ ϑ : GenericField k s,
        aeval (point genericT ϑ) (subst ck 𝒮.W) = 0 → aeval (point genericT ϑ) (relDen 𝒮 ck I) ≠ 0 →
        Q.eval₂ (aeval fun i => aeval (point genericT ϑ) (relNum 𝒮 ck (fun x => D (ck x)) I l (some i)) /
            aeval (point genericT ϑ) (relDen 𝒮 ck I)).toRingHom
          (aeval (point genericT ϑ) (relNum 𝒮 ck (fun x => D (ck x)) I l none) /
            aeval (point genericT ϑ) (relDen 𝒮 ck I)) = 0 := by
  classical
  set Wg := optionEquivLeft k (Fin s) (subst ck 𝒮.W)
  set roots := (Wg.map (algebraMap (MvPolynomial (Fin s) k) (GenericField k s))).roots.toFinset
  have hne : Wg.map (algebraMap (MvPolynomial (Fin s) k) (GenericField k s)) ≠ 0 :=
    ((monic_optionEquivLeft_subst 𝒮 ck).map _).ne_zero
  have hmem : ∀ ϑ, ϑ ∈ roots ↔ aeval (point genericT ϑ) (subst ck 𝒮.W) = 0 := by
    intro ϑ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_map,
      ← Polynomial.aeval_def, aeval_optionEquivLeft]
  have hcard : roots.card ≤ g :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans
      ((natDegree_optionEquivLeft_subst_le 𝒮 ck).trans hg.2.1.1)))
  let good : GenericField k s → Prop := fun ϑ =>
    aeval (point genericT ϑ) (subst ck 𝒮.W) = 0 ∧ aeval (point genericT ϑ) (relDen 𝒮 ck I) ≠ 0
  let qOf : GenericField k s → Polynomial (MvPolynomial (Fin s → σ ⊕ Fin r) k) := fun ϑ =>
    if h : good ϑ then Classical.choose
      (exists_root_relation 𝒮 ck hDeg hLog hDual hExt hSlope hfg D hg hs ha ϑ h.1 I h.2 l) else 1
  have hq : ∀ ϑ, (qOf ϑ).Monic ∧ (qOf ϑ).natDegree ≤ G (fair a g) ∧
      ∀ n, ((qOf ϑ).coeff n).totalDegree ≤ G (fair a g) := by
    intro ϑ
    by_cases h : good ϑ
    · have := Classical.choose_spec
        (exists_root_relation 𝒮 ck hDeg hLog hDual hExt hSlope hfg D hg hs ha ϑ h.1 I h.2 l)
      simp only [qOf, dite_eq_left h]
      exact ⟨this.1, this.2.1, this.2.2.1⟩
    · simp only [qOf, dite_eq_right h]
      refine ⟨Polynomial.monic_one, by simp, fun n => ?_⟩
      rw [Polynomial.coeff_one]
      split_ifs <;> simp
  set Q₀ := ∏ ϑ ∈ roots, qOf ϑ
  have hQ₀ : Q₀.Monic := Polynomial.monic_prod_of_monic _ _ fun ϑ _ => (hq ϑ).1
  have hbound : roots.card * G (fair a g) ≤ G' g :=
    (Nat.mul_le_mul_right _ hcard).trans (mul_le_of_step hStep g)
  have hQ₀d : Q₀.natDegree ≤ G' g := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun ϑ _ => (hq ϑ).1]
    refine (Finset.sum_le_sum fun ϑ _ => (hq ϑ).2.1).trans ?_
    simpa using hbound
  have hQ₀c : ∀ n, (Q₀.coeff n).totalDegree ≤ G' g := by
    intro n
    refine (totalDegree_coeff_prod_le roots qOf (fun _ => G (fair a g)) (fun ϑ _ => (hq ϑ).2.2) n).trans ?_
    simpa using hbound
  obtain ⟨hQm, hQn⟩ := monic_mul_X_pow_sub hQ₀ hQ₀d
  refine ⟨Q₀ * Polynomial.X ^ (G' g - Q₀.natDegree), hQm, hQn,
    totalDegree_coeff_mul_X_pow_le hQ₀c _, fun ϑ hW hd => ?_⟩
  have hgood : good ϑ := ⟨hW, hd⟩
  have hroot : ϑ ∈ roots := (hmem ϑ).2 hW
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_finsetProd]
  refine mul_eq_zero_of_left (Finset.prod_eq_zero hroot ?_) _
  have := Classical.choose_spec
    (exists_root_relation 𝒮 ck hDeg hLog hDual hExt hSlope hfg D hg hs ha ϑ hgood.1 I hgood.2 l)
  simp only [qOf, dite_eq_left hgood]
  exact this.2.2.2

end Relation

end AbcNumberFields.Extra.Towers.Normal.IntegralDirections

namespace AbcNumberFields.Extra.Towers.Normal
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four IntegralDirections
open AbcNumberFields.Extra.Towers.Normal.IntegralDirections.Slopes AbcNumberFields.Extra.Towers.Normal.IntegralDirections.Degrees AbcNumberFields.Extra.Towers.Normal.IntegralDirections.Generic

theorem integralDirectionsOf : IntegralDirectionsOf := by
  intro hLog hDual hExt hSlope hRoots a G G' hStep hDeg γ σ Ω _ _ _ _ _ _ s r g 𝒮 ρ c κ hc D hκ hs ha hg
  classical
  set ck : γ → κ := fun x => ⟨c x, hc x⟩ with hck
  set dk : γ → κ := fun x => D (ck x) with hdk
  have hfg : (⊤ : IntermediateField ℚ κ).FG := fg_top_of_fg hκ
  choose Q hQm hQn hQc hQe using
    fun I l => exists_generic_relation 𝒮 ck hStep hDeg hLog hDual hExt hSlope hfg D hg hs ha I l
  refine ⟨fun I l k => MvPolynomial.map (algebraMap κ Ω) ((Q I l).coeff k),
    fun I l k => (totalDegree_map_le _ _).trans (hQc I l k), ?_⟩
  intro S' _ _ t ϑ
  intro c' hreg I y hmin v hv l
  have he : ∀ h, evalRoot c' t ϑ h = aeval (point t ϑ) (subst ck h) := fun h => evalRoot_eq_aeval ck t ϑ h
  have hB : evalRoot c' t ϑ 𝒮.B ≠ 0 := fun h0 => hreg.2.2 l (by simp [Sheet.coord, h0])
  have hA : ∀ l', evalRoot c' t ϑ (𝒮.A l') ≠ 0 := fun l' h0 => hreg.2.2 l' (by simp [Sheet.coord, h0])
  have hP : aeval (point t ϑ) (slopeDen 𝒮 ck) ≠ 0 := by
    simp only [slopeDen, map_mul, map_prod, ← he]
    exact mul_ne_zero (mul_ne_zero hreg.2.1 hB) (Finset.prod_ne_zero_iff.mpr fun l' _ => hA l')
  have hminor : ∀ I', 𝒮.minor c' t ϑ I' * aeval (point t ϑ) (slopeDen 𝒮 ck) ^ s = aeval (point t ϑ) (minorNum 𝒮 ck I') :=
    fun I' => minor_mul_slopeDen 𝒮 ck t ϑ hP I'
  have hμ : aeval (point t ϑ) (minorNum 𝒮 ck I) ≠ 0 := by
    rw [← hminor I]
    exact mul_ne_zero hmin (pow_ne_zero _ hP)
  have hd : aeval (point t ϑ) (relDen 𝒮 ck I) ≠ 0 := by
    simp only [relDen, map_mul]
    exact mul_ne_zero hP hμ
  have hvl : v l = aeval (point t ϑ) (relNum 𝒮 ck dk I l none) / aeval (point t ϑ) (relDen 𝒮 ck I) :=
    eq_div_of_mul_eq hd (logSlope_mul_den 𝒮 ck t ϑ dk hP I y hv l)
  have hratio : (fun I' => 𝒮.minor c' t ϑ I' / 𝒮.minor c' t ϑ I) =
      fun I' => aeval (point t ϑ) (relNum 𝒮 ck dk I l (some I')) / aeval (point t ϑ) (relDen 𝒮 ck I) := by
    funext I'
    simp only [relNum, relDen, Option.elim, map_mul]
    rw [mul_div_mul_left _ _ hP, ← hminor I', ← hminor I, mul_div_mul_right _ _ (pow_ne_zero _ hP)]
  set F := relDen 𝒮 ck I * cleared (Q I l) (G' g) (G' g) (relNum 𝒮 ck dk I l) (relDen 𝒮 ck I) with hF
  have hgen : ∀ θ : AlgebraicClosure (FractionRing (MvPolynomial (Fin s) κ)),
      Polynomial.aeval θ (optionEquivLeft κ (Fin s) (subst ck 𝒮.W)) = 0 →
        Polynomial.aeval θ (optionEquivLeft κ (Fin s) F) = 0 := by
    intro θ hθ
    rw [aeval_optionEquivLeft] at hθ ⊢
    by_cases h0 : aeval (point genericT θ) (relDen 𝒮 ck I) = 0
    · simp [F, h0]
    · rw [hF, map_mul, map_cleared _ (Q I l) _ _ (hQn I l).le (hQc I l) _ _ h0, hQe I l θ hθ h0]
      simp
  have hspec := hRoots κ s _ _ (monic_optionEquivLeft_subst 𝒮 ck) hgen S' t ϑ
    (by rw [eval₂_optionEquivLeft, ← he]; exact hreg.1)
  rw [eval₂_optionEquivLeft, hF, map_mul, map_cleared _ (Q I l) _ _ (hQn I l).le (hQc I l) _ _ hd] at hspec
  have hzero := (mul_eq_zero.mp ((mul_eq_zero.mp hspec).resolve_left hd)).resolve_left (pow_ne_zero _ hd)
  rw [eval₂_eq_pow_add_sum _ (hQm I l) (hQn I l), ← hratio, ← hvl] at hzero
  simpa [MvPolynomial.aeval_map_algebraMap] using hzero

end AbcNumberFields.Extra.Towers.Normal
