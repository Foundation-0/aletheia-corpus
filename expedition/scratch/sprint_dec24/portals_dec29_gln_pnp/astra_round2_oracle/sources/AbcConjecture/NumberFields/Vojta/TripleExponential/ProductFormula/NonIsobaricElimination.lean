import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormulaAssembly
import AbcConjecture.NumberFields.Vojta.Taylor.NonIsobaricElimination
import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.Pullback

open MvPolynomial
noncomputable section
namespace AbcNumberFields.V.Four
open AbcFoundations.WittJets.WittPolynomials AbcNumberFields.V.Taylor.AffineWeights AbcNumberFields.V.Taylor.Affine
open AbcNumberFields.SharpDiscriminant.Rat (Jet pull)
open AbcNumberFields.SharpDiscriminant.RationalSystems (varMap)
open AbcNumberFields.Elimination (elimBound)

private theorem four_mul_le_sq (x y : ℕ) : 4 * (x * y) ≤ (x + y) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((x : ℤ) - y)]

private theorem elimBound_add_le_leastPolyDominating {a s m k : ℕ} (h : s + (m + 1) ≤ a) :
    elimBound (s + 1) m ((m + 1) * k + 1) + 2 * (s + 1) * (m + 1) ≤ fair a k := by
  obtain ⟨A, hA⟩ : ∃ A, A = a + k + 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (s + 1) * m := ⟨_, rfl⟩
  have hA2 : 2 ≤ A := by omega
  have hr : s + 1 ≤ a := by omega
  have hm : m + 1 ≤ a := by omega
  have hsq : a * a + 2 ≤ A ^ 2 := by
    have : a * a + 2 ≤ (a + k + 2) ^ 2 := by nlinarith
    rwa [← hA] at this
  have hak : a * k + 2 ≤ A ^ 2 := by
    have : a * k + 2 ≤ (a + k + 2) ^ 2 := by nlinarith
    rwa [← hA] at this
  have h1 : (s + 1) * (m + 1) + 2 ≤ A ^ 2 :=
    (Nat.add_le_add_right (Nat.mul_le_mul hr hm) 2).trans hsq
  have hmk : (m + 1) * k ≤ a * k := Nat.mul_le_mul_right k hm
  have h2 : (m + 1) * k + 1 ≤ A ^ 2 := by omega
  have h4 : (m + 1) * k + 1 + 1 ≤ A ^ 2 := by omega
  have htA : t ≤ A ^ 2 := by
    have : t ≤ a * a := ht ▸ Nat.mul_le_mul hr (by omega)
    omega
  have h3 : t.factorial ≤ (A ^ 2) ^ t := (Nat.factorial_le_pow t).trans (Nat.pow_le_pow_left htA t)
  have h5 : ((m + 1) * k + 1 + 1) ^ t ≤ (A ^ 2) ^ t := Nat.pow_le_pow_left h4 t
  have hprod : elimBound (s + 1) m ((m + 1) * k + 1) ≤ A ^ (4 + 4 * t) := by
    unfold elimBound
    rw [← ht]
    calc ((s + 1) * (m + 1) + 2) * ((m + 1) * k + 1) * t.factorial * ((m + 1) * k + 1 + 1) ^ t
        ≤ A ^ 2 * A ^ 2 * (A ^ 2) ^ t * (A ^ 2) ^ t :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h5
      _ = A ^ (4 + 4 * t) := by ring
  have hadd : 2 * (s + 1) * (m + 1) ≤ A ^ (4 + 4 * t) := by
    have h6 : A ^ 4 ≤ A ^ (4 + 4 * t) := Nat.pow_le_pow_right (by omega) (by omega)
    have h7 : 2 * A ^ 2 ≤ A ^ 2 * A ^ 2 := Nat.mul_le_mul_right _ (by omega)
    have h8 : 2 * (s + 1) * (m + 1) ≤ 2 * A ^ 2 := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 (by omega)
    calc 2 * (s + 1) * (m + 1) ≤ A ^ 2 * A ^ 2 := h8.trans h7
      _ = A ^ 4 := by ring
      _ ≤ A ^ (4 + 4 * t) := h6
  have hexp : 5 + 4 * t ≤ (a + 10) ^ 2 := by
    have h9 := four_mul_le_sq (s + 1) m
    have h10 : (s + 1 + m) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h11 : a ^ 2 + 5 ≤ (a + 10) ^ 2 := by nlinarith
    rw [ht]
    omega
  calc elimBound (s + 1) m ((m + 1) * k + 1) + 2 * (s + 1) * (m + 1)
      ≤ 2 * A ^ (4 + 4 * t) := by omega
    _ ≤ A * A ^ (4 + 4 * t) := Nat.mul_le_mul_right _ hA2
    _ = A ^ (5 + 4 * t) := by ring
    _ ≤ A ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) hexp
    _ = fair a k := by rw [hA]; rfl

private theorem le_iterate_nine {a : ℕ} {G : ℕ → ℕ} (hG : IsMonotoneDominating a G) (b : ℕ) : G b ≤ G^[9] b := by
  have hid : id ≤ G := fun x => by
    have h1 : a + x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    have h2 : fair a x ≤ G x := hG.2 x
    unfold fair at h2
    change x ≤ G x
    omega
  rw [Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le hid 8 (G b)

private theorem rename_mem_dEq {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
    {e : σ → ι} (he : Function.Injective e) {γ : ℝ} {A : Jet K n σ} (hA : A ∈ dEq p _ K 1 γ) :
    rename (varMap n e) A ∈ dEq p _ K 1 γ := by
  refine mem_dEq.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := AbcNumberFields.SharpDiscriminant.RationalSystems.exists_of_mem_support_rename he hb
  rw [AbcNumberFields.SharpDiscriminant.RationalSystems.deg_mapDomain_varMap, Pi.one_comp]
  exact mem_dEq.1 hA a ha

private theorem pull_mem_derivativeIdeal {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
    {e : σ → ι} (he : Function.Injective e) {c : ℝ} {A R : Jet K n σ} (hR : R ∈ DerivativeIdeal₂ p c A) :
    pull p K n e R ∈ DerivativeIdeal₂ p c (pull p K n e A) := by
  have hle : DerivativeIdeal₂ p c A ≤ (DerivativeIdeal₂ p c (pull p K n e A)).comap (pull p K n e).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AbcNumberFields.SharpDiscriminant.RationalSystems.pull_D p K he]
    refine Ideal.subset_span ⟨_, ?_, rfl⟩
    rw [AbcNumberFields.SharpDiscriminant.RationalSystems.deg_mapDomain_varMap, Pi.one_comp]
    exact hI
  exact hle hR

theorem eliminationPowerOf_holds : EliminationPowerOf := by
  intro clear elim a G G' hstep s n k hsn hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set κ := elimBound (s + 1) m ((m + 1) * k + 1) with hκdef
  refine ⟨κ + 2 * (s + 1) * (m + 1),
    (elimBound_add_le_leastPolyDominating hsn).trans
      ((hstep.1.2 k).trans ((le_iterate_nine hstep.1 k).trans (hstep.2 k))),
    fun p _ hp K _ _ _ Q hQ0 hQk => ?_⟩
  classical
  obtain ⟨Qs, hQsd, hcl⟩ := clear p K (Fin s) (m + 1) k Q hn hQk
  have hσQ : ev K _ (affinePt p K s (m + 1)) Qs = Q := by
    have h1 := hcl (Jet K (m + 1) (Fin s)) 1 (uni p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, ev_uni] at h1
    exact h1
  have hQs0 : Qs ≠ 0 := fun h => hQ0 (by rw [← hσQ, h, map_zero])
  have he : Function.Injective (finSuccEquiv s).symm := (finSuccEquiv s).symm.injective
  have he' : Function.Injective (finSuccEquiv s) := (finSuccEquiv s).injective
  have hback :
      pull p K (m + 1) (finSuccEquiv s) (pull p K (m + 1) (finSuccEquiv s).symm Qs) = Qs := by
    rw [AbcNumberFields.SharpDiscriminant.RationalSystems.pull_eq_rename, AbcNumberFields.SharpDiscriminant.RationalSystems.pull_eq_rename, rename_rename]
    convert rename_id_apply Qs
    funext v
    exact Subtype.ext (Prod.ext (by simp [varMap]) rfl)
  have hQ'0 : pull p K (m + 1) (finSuccEquiv s).symm Qs ≠ 0 := fun h0 =>
    hQs0 (by rw [← hback, h0, map_zero])
  have hQ'd : pull p K (m + 1) (finSuccEquiv s).symm Qs ∈ dEq p _ K 1 (((m + 1) * k : ℕ) : ℝ) := by
    rw [AbcNumberFields.SharpDiscriminant.RationalSystems.pull_eq_rename]
    exact rename_mem_dEq he hQsd
  obtain ⟨h', δ, hh0', hhom', hδκ, hDI'⟩ := elim p K (s + 1) m ((m + 1) * k + 1)
    (pull p K (m + 1) (finSuccEquiv s).symm Qs) (((m + 1) * k : ℕ) : ℝ) (by omega)
    (lt_of_le_of_lt (Nat.le_add_right _ _) hp) hQ'0 hQ'd (by push_cast; linarith)
  set h := rename (finSuccEquiv s) h' with hhdef
  have hh0 : h ≠ 0 := fun h0 =>
    hh0' ((rename_injective _ he').eq_iff.1 (h0.trans (map_zero _).symm))
  have hhom : h.IsHomogeneous δ := hhom'.rename_isHomogeneous
  have hDI : bar p (fun _ : Option (Fin s) => m + 1) K h ∈
      DerivativeIdeal₂ p (((2 * ((s + 1) * m) + 1 + (s + 1) : ℕ) : ℝ)) Qs := by
    have h1 := pull_mem_derivativeIdeal (p := p) (K := K) (n := m + 1) he' hDI'
    rw [hback, AbcNumberFields.SharpDiscriminant.RationalSystems.pull_bar] at h1
    convert h1 using 2
    push_cast
    ring
  have hspan := mem_span_cofactor_degree_le_of_mem_DI hQsd (bar_mem_dEq (fun _ => hn) hhom) hDI
  obtain ⟨Gs, hG⟩ : ∃ Gs : Set (Jet K (m + 1) (Fin s)), Gs = {x | ∃ J : Mon fun _ : Fin s => m + 1,
      deg p 1 J ≤ ((2 * (s + 1) * (m + 1) : ℕ) : ℝ) ∧
      ∃ A ∈ weightedDegreeLE p (fun _ : Fin s => m + 1) K 1 ((κ + 2 * (s + 1) * (m + 1) : ℕ) : ℝ),
        x = A * D p K J Q} :=
    ⟨_, rfl⟩
  set c := 2 * ((s + 1) * m) + 1 + (s + 1) with hc
  have hc0 : c ≤ 2 * (s + 1) * (m + 1) := by rw [hc]; nlinarith
  have key : ∀ I : Mon fun _ : Option (Fin s) => m + 1, deg p 1 I ≤ ((c : ℕ) : ℝ) →
      ∀ A ∈ weightedDegreeLE p (fun _ : Option (Fin s) => m + 1) K 1 (δ : ℝ),
      ev K _ (affinePt p K s (m + 1)) (D p K I Qs * A) ∈ Submodule.span K Gs := by
    intro I hI A hA
    have hw := weight_le_of_deg_le (p := p) hn hI
    obtain ⟨t, cf, hexp, hcf⟩ := affine_taylor_coeff (k := k) (N := c * p ^ (m + 1 - 1) + 1)
      (Nat.succ_pos _) hcl I (by push_cast at hw ⊢; linarith)
    rw [map_mul, hexp, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases hcJ : cf J = 0
    · rw [hcJ, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hcf J hcJ
    have hA' : A ∈ weightedDegreeLE p _ K 1 (κ : ℝ) :=
      mem_dLe.2 fun a ha => (mem_dLe.1 hA a ha).trans (by exact_mod_cast hδκ)
    have h1 : cf J ∈ weightedDegreeLE p _ K 1 ((c : ℕ) : ℝ) := mem_dLe_of_mem_filLe hn hcF (hJI.trans hw)
    have h2 := dLe_mul h1 (ev_affinePt_mem_dLe hn hA')
    refine Submodule.subset_span ?_
    rw [hG]
    refine ⟨J, (deg_le_of_weight_le hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      cf J * ev K _ (affinePt p K s (m + 1)) A,
      mem_dLe.2 fun a ha => (mem_dLe.1 h2 a ha).trans ?_, by ring⟩
    have : c + κ ≤ κ + 2 * (s + 1) * (m + 1) := by omega
    exact_mod_cast this
  have hσ : ev K _ (affinePt p K s (m + 1)) (bar p (fun _ : Option (Fin s) => m + 1) K h) ∈
      Submodule.span K Gs := by
    refine (Submodule.span_le
      (p := (Submodule.span K Gs).comap (ev K _ (affinePt p K s (m + 1))).toLinearMap)).2 ?_ hspan
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [ev_affinePt_bar hn] at hσ
  subst hG
  obtain ⟨r, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : Mon fun _ : Fin s => m + 1, deg p 1 J ≤ ((2 * (s + 1) * (m + 1) : ℕ) : ℝ) ∧
      ∃ A ∈ weightedDegreeLE p (fun _ : Fin s => m + 1) K 1 ((κ + 2 * (s + 1) * (m + 1) : ℕ) : ℝ),
        (g i : Jet K (m + 1) (Fin s)) = A * D p K J Q := fun i => (g i).2
  choose J hJ A hA hgA using hg
  refine ⟨r, J, fun i => f i • A i, dehom K s h, dehom_ne_zero hhom hh0,
    (totalDegree_dehom_le hhom).trans (hδκ.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨hJ i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

end AbcNumberFields.V.Four
