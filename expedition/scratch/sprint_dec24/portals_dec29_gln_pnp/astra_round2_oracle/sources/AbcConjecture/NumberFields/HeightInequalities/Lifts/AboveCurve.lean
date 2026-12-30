import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut HCone

namespace AboveCurve

theorem exists_snoc {N n : ℕ} [NeZero N] {Δ : Type} {E : NameSampleSpace → Fin n → ZMod N} {Z : NameSampleSpace → Δ} (hE : Unif E)
    (hi : Indep E Z) : ∃ E' : NameSampleSpace → Fin (n + 1) → ZMod N, Unif E' ∧ Indep E' Z ∧
      ∀ ω (a : Fin n), E' ω a.castSucc = E ω a := by
  obtain ⟨F, hF, hFi⟩ := exists_indep (ZMod N) (hE.1.pair hi.2.1)
  have hFE : Indep F E := hFi.mono (FiniteVariables.funOf_refl F) (FiniteVariables.funOf_fst E Z)
  have hu : Unif (pair E F) := unif_pair_iff.2 ⟨hE, hF, hFE.symm⟩
  have hEF : Indep (pair E F) Z := (hFi.assoc hi).1.mono
    (fun ω ω' h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) (FiniteVariables.funOf_refl Z)
  let e : (Fin n → ZMod N) × ZMod N ≃ (Fin (n + 1) → ZMod N) :=
    { toFun := fun x => Fin.snoc (α := fun _ => ZMod N) x.1 x.2
      invFun := fun f => (Fin.init f, f (Fin.last n))
      left_inv := fun x => by simp
      right_inv := fun f => by simp }
  refine ⟨fun ω => e (pair E F ω), FiniteVariables.unif_equiv hu e,
    hEF.mono (fun ω ω' h => congrArg e h) (FiniteVariables.funOf_refl Z), fun ω a => ?_⟩
  simp [e, pair]

end AboveCurve

theorem aboveCurve_of (hCurveLadder : CurveLadder) (hAboveShift : AboveShift) : AboveCurve := by
  intro p _ _ W _ n k l θ R t J η δ D L q _ c I u i v hN hP hq hq2 hη hI hu hA hk hlk hv hinj
  have hsub : (c.box i).I ⊆ I := by
    intro x hx
    simp only [Box.I, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [(c.ends i).1]
      exact hI i (by omega)
    · rw [(c.ends i).2]
      exact hI (i + 1) (by omega)
  have label : ∀ a, Fix (CoordinateRestriction₂ I) ((c.box i).g (v a) • u) := fun a =>
    (hu.smul _).mono fun ω ω' e => ((((c.box i).ren (v a)).mono hsub).inv).2 ω ω' e
  have hcP : Function.Injective fun a => ((v a : ℤ) : ZMod p) := fun a b h => hinj (by simpa using h)
  have hcK : Function.Injective fun a => ((v a : ℤ) : AlgebraicClosure (ZMod p)) := fun a b h =>
    hcP ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa only [map_intCast] using h))
  refine ⟨fix_smul (fix_integerNodeFiber hcK label 0) _, fun E hE hi => ?_⟩
  obtain ⟨E', hE', hi', hE'E⟩ := AboveCurve.exists_snoc hE hi
  have hf : FunOf (fun ω (a : Fin (n + 1)) => rs (p ^ n) (iv (c.X a)) ω) (CoordinateRestriction₂ I) := fun ω ω' e => funext fun a => by
    have h := congrFun e ⟨c.name a, hI a (Nat.lt_succ_iff.1 a.2)⟩
    simp only [rs, iv, Chain.X, coord, CoordinateRestriction₂] at h ⊢
    rw [h]
  have hE'' : Unif (fun ω a => E' ω a + rs (p ^ n) (iv (c.X a)) ω) := (LocalPeriod.shift hE' hi' hf).1
  have hi'' : Indep (fun ω a => E' ω a + rs (p ^ n) (iv (c.X a)) ω) (CoordinateRestriction₂ I) := (LocalPeriod.shift hE' hi' hf).2
  have s0 : slide E' i 0 = E := by
    funext ω a
    simp [slide, hE'E]
  have s0' : slide (fun ω a => E' ω a + rs (p ^ n) (iv (c.X a)) ω) i 0 =
      fun ω a => E ω a + rs (p ^ n) (iv (c.X a)) ω := by
    funext ω a
    simp [slide, hE'E]
  have ht : 0 < t := by linarith [hN.ent.2.1]
  have one := hCurveLadder L (c := fun a => (v a : ℤ)) (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    hcP hE' hi' label
  have two := hCurveLadder L (c := fun a => (v a : ℤ)) (y := fun a => (c.box i).g (v a) • u) i hP ht hη hk hlk
    hcP hE'' hi'' label
  rw [s0] at one
  rw [s0'] at two
  have lip := lipschitz_dist_integerNodeFiber_le p hcK
    (fun a => ladder L n (slide (fun ω a => E' ω a + rs (p ^ n) (iv (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g (v a) • u)
    (fun a => ladder L n (slide E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0
  have sum := Finset.sum_le_card_nsmul Finset.univ _ (δ + 1 / 2) fun a _ =>
    hAboveShift L c i (v a) hN hP hq hq2 hI hu hA (hv a) hE' hi'
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have mid : dist ((k : ℝ≥0)⁻¹ • hZ p (fun a => (v a : ℤ)) (fun a =>
        ladder L n (slide (fun ω a => E' ω a + rs (p ^ n) (iv (c.X a)) ω) i (v a)) ⊞₂ (c.box i).g (v a) • u) 0)
      ((k : ℝ≥0)⁻¹ • hZ p (fun a => (v a : ℤ)) (fun a =>
        ladder L n (slide E' i (v a)) ⊞₂ (c.box i).g (v a) • u) 0) ≤ δ + 1 / 2 := by
    rw [HCone.dist_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hk0]
    exact lip.trans sum
  have h2t : 2 / t ≤ 1 / 2 := by
    rw [div_le_div_iff₀ ht (by norm_num)]
    linarith [hN.ent.2.1]
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ ≤ 2 / t + (δ + 1 / 2) + 2 / t := add_le_add (add_le_add (by rw [dist_comm]; exact two) mid) one
    _ ≤ δ + 2 := by linarith

end AbcNumberFields.E.LiftsP
