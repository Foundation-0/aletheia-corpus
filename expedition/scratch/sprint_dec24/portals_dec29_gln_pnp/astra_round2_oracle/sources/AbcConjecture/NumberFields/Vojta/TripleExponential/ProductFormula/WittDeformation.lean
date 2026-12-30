module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.ProductFormula
public import AbcConjecture.NumberFields.Vojta.Taylor.DeformationEquations
public import AbcConjecture.NumberFields.Vojta.Taylor.FixedPoint
public import AbcConjecture.NumberFields.Vojta.Taylor.RootLift

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.V AbcNumberFields.V.Types AbcNumberFields.V.Taylor
  AbcNumberFields.V.Taylor.Deform AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.Gate
open AbcNumberFields.SharpDiscriminant.Core (Model Eqn)
open AbcNumberFields.SharpDiscriminant.Rat (Jet)

private theorem deformation_deformationBound (hfix : FixedPoint) (hlift : RootLift)
    {γ Φ B : Type} [Fintype Φ] {s : ℕ} (𝓜 : Model γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (hH : ModelHolds 𝓜 I) (hC : ModelComplete 𝓜 I) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n t : ℕ) (c : γ → WittVector p K) (hn : 0 < n) (hc : Satisfies I c) :
    ∃ ρ : Pt p Φ (O (Jet K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧
        ∀ J, ((ρ f).coeff j).coeff J ∈ weightedDegreeLE p _ K 1 (deformationBound 𝓜 * deg p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : Pt p (Fin s) A) (Θ : WittVector p A)
        (v : Pt p Φ A), IsPoint 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : Mon fun _ : Fin s => n, t ≤ deg p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (Θ' : WittVector p A) (v' : Pt p Φ A),
          IsPoint 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) Θ' v' ∧
          ∀ f, Eqn n (v' f) (v f * (1 + WittVector.map
            (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f))) := by
  obtain ⟨fa, fa', fb, fe, hC⟩ := hC
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  set Φd := degFil p (fun _ : Φ => m + 1) K (m + 1) Finset.univ
  have hΦd : Monotone Φd.F := WittJetsTheory.filLe_mono _
  set v₀ : Pt p Φ (Jet K (m + 1) Φ) := uni p (fun _ : Φ => m + 1) K
  set c₀ : γ → WittVector p (Jet K (m + 1) Φ) :=
    fun g => WittVector.map (algebraMap K (Jet K (m + 1) Φ)) (c g) with hc₀_def
  have hv₀ : ∀ f, v₀ f ∈ (wittFil Φd m).F 1 := fun f =>
    (uni_isobaric_degFil (p := p) (dep := fun _ : Φ => m + 1) (K := K) (n := m + 1) Finset.univ f m).of_eq
      (by simp)
  have hc₀ : ∀ g, c₀ g ∈ (wittFil Φd m).F 1 := fun g =>
    wittFil_mono hΦd m zero_le_one (WittJetsTheory.ComponentsInFiltration.cst (S := Jet K (m + 1) Φ) (fun x => by
      rw [MvPolynomial.algebraMap_eq]; exact WittJetsTheory.C_mem_filLe _ x) (c g))
  have hT₀ : ∀ i, v₀ (𝓜.fr 𝓜.root i) ∈ (wittFil Φd m).F 1 := fun i => hv₀ _
  have hΘ₀ : v₀ fa - v₀ fa' ∈ (wittFil Φd m).F 1 := sub_mem (hv₀ fa) (hv₀ fa')
  have hcoef : ∀ N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (Jet K (m + 1) Φ)),
      N ∈ (coeffFil (wittFil Φd m) (fun _ : Unit ⊕ Fin s => 0) 0).F (fixedCostPointDegreeBound 𝓜) →
        ∀ a, WittJetsTheory.ComponentsInFiltration Φd (fixedCostPointDegreeBound 𝓜) m (N.coeff a) := fun N hN a => by
    have := (mem_coeffFil _ _ _ N).1 hN a
    rwa [zero_mul, add_zero] at this
  obtain ⟨η, hη⟩ := hfix p (Jet K (m + 1) Φ) Unit (Fin s) Φd m (fixedCostPointDegreeBound 𝓜) t
    (fun _ => thetaEquation 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fa - v₀ fa') (v₀ fe)) hΦd
    (fun _ => hcoef _ (thetaEquation_mem_fil 𝓜 (wittFil Φd m) (wittFil_mono hΦd m) hc₀ hT₀ hΘ₀
      (hv₀ fe)))
    (fun _ a ha => thetaEquation_mem_farIdeal 𝓜 _ _ _ _ a ha)
  obtain ⟨η', hη'⟩ := hfix p (Jet K (m + 1) Φ) Unit (Fin s) Φd m (fixedCostPointDegreeBound 𝓜) t
    (fun _ => denEquation 𝓜 c₀ (fun i => v₀ (𝓜.fr 𝓜.root i)) (v₀ fb)) hΦd
    (fun _ => hcoef _ (denEquation_mem_fil 𝓜 (wittFil Φd m) (wittFil_mono hΦd m) hc₀ hT₀ (hv₀ fb)))
    (fun _ a ha => denEquation_mem_farIdeal 𝓜 _ _ _ a ha)
  set uε := uni p (fun _ : Fin s => m + 1) (Jet K (m + 1) Φ) with huε_def
  set mapC : WittVector p (Jet K (m + 1) Φ) →+*
      WittVector p (O (Jet K (m + 1) Φ) fun _ : Fin s => m + 1) :=
    WittVector.map C with hmapC
  set ρ : Pt p Φ (O (Jet K (m + 1) Φ) fun _ : Fin s => m + 1) := fun f => rho 𝓜 (mapC ∘ c₀)
    (fun i => mapC (v₀ (𝓜.fr 𝓜.root i))) (mapC (v₀ fa - v₀ fa')) (mapC (v₀ fb)) (mapC ∘ v₀) uε
    (η ()) (η' ()) f
    with hρ_def
  refine ⟨ρ, ?_, ?_⟩
  · set Ψ := coeffFil Φd (levelWeight p : Var (fun _ : Fin s => m + 1) → ℕ) (2 * (fixedCostPointDegreeBound 𝓜 : ℤ))
    have hΨ : Monotone Ψ.F := coeffFil_mono hΦd _ _
    have hC' : ∀ {w γ'}, w ∈ (wittFil Φd m).F γ' → mapC w ∈ (wittFil Ψ m).F γ' := fun hw j hj => by
      change (mapC _).coeff j ∈ Ψ.F _
      rw [hmapC, WittVector.map_coeff]; exact C_mem_coeffFil _ _ (hw j hj)
    have huΨ : ∀ i, uε i ∈ (wittFil Ψ m).F 0 := fun i j hj => by
      have h : (uε i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by simp [huε_def, uni, hj]
      change (uε i).coeff j ∈ Ψ.F _
      rw [h, zero_mul]
      exact X_mem_coeffFil hΦd _ (by positivity) _
    have hηΨ : ∀ ζ : Pt p Unit (O (Jet K (m + 1) Φ) fun _ : Fin s => m + 1), (∀ j ≤ m, ∀ J,
        ((ζ ()).coeff j).coeff J ∈ Φd.F (2 * (fixedCostPointDegreeBound 𝓜 : ℤ) * ∑ k, (tw p J k : ℤ))) →
          ζ () ∈ (wittFil Ψ m).F 0 := fun ζ h j hj J => by
      have hs : (∑ k, (tw p J k : ℤ)) = (Finsupp.weight (levelWeight p) J : ℤ) := by
        rw [← sum_tw, Nat.cast_sum]
      have := h j hj J
      rw [hs] at this
      simpa using this
    have hρΨ : ∀ f, ρ f ∈ (wittFil Ψ m).F (1 + (jointDegree (𝓜.el f) + 1)) := fun f =>
      rho_mem_fil 𝓜 (wittFil Ψ m) (wittFil_mono hΨ m) (fun g => hC' (hc₀ g)) (fun i => hC' (hT₀ i))
        (hC' hΘ₀)
        (hC' (hv₀ fb)) (fun f => hC' (hv₀ f)) huΨ (hηΨ η fun j hj => (hη () j hj).2.1)
        (hηΨ η' fun j hj => (hη' () j hj).2.1) f
    set G := epsFil p (Jet K (m + 1) Φ) (Fin s) (m + 1) with hG_def
    have htop : ∀ w, w ∈ (wittFil (p := p) G m).F 0 := fun w j _ => by
      simpa using epsFil_top (w.coeff j)
    set Iε := filIdeal (wittFil G m) htop (-1)
    have huI : ∀ i, uε i ∈ Iε := fun i j hj => uni_coeff_mem_epsFil i hj
    have hηI : ∀ ζ : Pt p Unit (O (Jet K (m + 1) Φ) fun _ : Fin s => m + 1), (∀ j ≤ m,
        (ζ ()).coeff j ∈ weightedDegreeGE p (fun _ : Fin s => m + 1) (Jet K (m + 1) Φ) 1 ((p : ℝ) ^ j / p ^ m)) →
          ζ () ∈ Iε := fun ζ h j hj => mem_epsFil_of_dGe (h j hj)
    have hρI : ∀ f, ρ f ∈ Iε := fun f => rho_mem_ideal 𝓜 Iε _ _ _ _ _ huI
      (hηI η fun j hj => (hη () j hj).1) (hηI η' fun j hj => (hη' () j hj).1) f
    intro f j hj
    have hj' : j ≤ m := Nat.le_of_lt_succ hj
    have hG : ∀ a ∈ ((ρ f).coeff j).support, p ^ j ≤ Finsupp.weight (levelWeight p) a := by
      have h1 := hρI f j hj'
      have h2 : (ρ f).coeff j ∈ (WittJetsTheory.filLe (Jet K (m + 1) Φ) fun v : Var (fun _ : Fin s => m + 1) =>
          -(levelWeight p v : ℤ)).F (-((p ^ j : ℕ) : ℤ)) := by simpa [hG_def, epsFil] using h1
      exact (WittJetsTheory.mem_filLe_iff_weightGe).1 h2
    have hpj : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
    refine ⟨?_, fun J => ?_⟩
    · by_contra h0
      have := hG 0 (mem_support_iff.2 h0)
      rw [map_zero] at this
      omega
    · by_cases hJ : J ∈ ((ρ f).coeff j).support
      swap
      · rw [notMem_support_iff.1 hJ]; exact zero_mem _
      have hw : ((p ^ j : ℕ) : ℤ) ≤ (Finsupp.weight (levelWeight p) J : ℤ) := by
        exact_mod_cast hG J hJ
      have hjd : (jointDegree (𝓜.el f) : ℤ) ≤
          (Finset.univ.sup fun f => jointDegree (𝓜.el f) : ℕ) := by
        exact_mod_cast Finset.le_sup (f := fun f => jointDegree (𝓜.el f)) (Finset.mem_univ f)
      have hmem : ((ρ f).coeff j).coeff J ∈
          Φd.F ((deformationBound 𝓜 * Finsupp.weight (levelWeight p) J : ℕ) : ℤ) := by
        refine hΦd ?_ (hρΨ f j hj' J)
        push_cast at hw ⊢
        simp only [deformationBound]
        push_cast
        have e1 := mul_le_mul_of_nonneg_left hw
          (by positivity : (0 : ℤ) ≤ (jointDegree (𝓜.el f) : ℤ) + 2)
        have e2 := mul_le_mul_of_nonneg_right (by linarith : (jointDegree (𝓜.el f) : ℤ) + 2 ≤
          ((Finset.univ.sup fun f => jointDegree (𝓜.el f) : ℕ) : ℤ) + 2)
          (by positivity : (0 : ℤ) ≤ (Finsupp.weight (levelWeight p) J : ℤ))
        nlinarith
      have hwle := (WittJetsTheory.mem_filLe_iff_weightedDegreeLe (w := wtN p (m + 1) (Finset.univ : Finset Φ))).1 hmem
      rw [weightedDegreeLE, mem_restrictSupport_iff]
      intro a ha
      have h1 := hwle a (Finset.mem_coe.1 ha)
      have h2 := weight_natWeight_mul_eq_deg (p := p) (dep := fun _ : Φ => m + 1) (n := m + 1) (fun _ => le_rfl)
        Finset.univ a
      have h3 := deg_mul_pow (p := p) J
      have hind : towerIndicator (Finset.univ : Finset Φ) = 1 := funext fun l => by simp [towerIndicator]
      rw [hind] at h2
      change deg p 1 a ≤ (deformationBound 𝓜 : ℝ) * deg p 1 J
      have hpn : (0 : ℝ) < (p : ℝ) ^ (m + 1) := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
      have h4 : (Finsupp.weight (wtN p (m + 1) (Finset.univ : Finset Φ)) a : ℝ) ≤
          deformationBound 𝓜 * (Finsupp.weight (levelWeight p) J : ℝ) := by exact_mod_cast h1
      have h5 : deg p 1 a * (p : ℝ) ^ (m + 1) ≤
          ((deformationBound 𝓜 : ℝ) * deg p 1 J) * (p : ℝ) ^ (m + 1) := by
        rw [← h2, mul_assoc, h3]
        have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
        nlinarith
      exact le_of_mul_le_mul_right h5 hpn
  · intro A _ _ T ε Θ v hP hε
    rcases subsingleton_or_nontrivial A with hA | hA
    · have : Subsingleton (WittVector p A) :=
        ⟨fun x y => WittVector.ext fun _ => Subsingleton.elim _ _⟩
      exact ⟨Θ, v,
        ⟨isUnit_of_subsingleton _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
        fun _ _ _ => Subsingleton.elim _ _⟩
    have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
    set cA : γ → WittVector p A := fun g => WittVector.map (algebraMap K A) (c g) with hcA
    set evv : Jet K (m + 1) Φ →+* A := (ev K (fun _ : Φ => m + 1) v).toRingHom with hevv
    set E : (O (Jet K (m + 1) Φ) fun _ : Fin s => m + 1) →+* A :=
      eval₂Hom evv fun x => (ε x.1.1).coeff x.1.2 with hE
    set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
    have hsat : Satisfies I cA := fun q hq => by
      have h := congrArg (WittVector.map (algebraMap K A)) (hc q hq)
      rw [map_zero] at h
      rw [← h, aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom,
        RingHom.ext_int ((WittVector.map (algebraMap K A)).comp (algebraMap ℤ _)) (algebraMap ℤ _)]
    obtain ⟨-, hinv, hroot, -, -⟩ := hH (WittVector p A) cA T Θ v hsat hP.1 hP.2.1 hP.2.2
    obtain ⟨hΘa, hb, he⟩ := hC (WittVector p A) cA T Θ v hsat hP.1 hP.2.1 hP.2.2
    have s1 : ∀ w, WittVector.map E (mapC w) = WittVector.map evv w := fun w =>
      WittVector.ext fun j => by simp [hE, hmapC, WittVector.map_coeff]
    have s2 : ∀ g, WittVector.map evv (c₀ g) = cA g := fun g =>
      WittVector.ext fun j => by simp [hc₀_def, hcA, hevv, WittVector.map_coeff]
    have s3 : ∀ f, tr (WittVector.map evv (v₀ f)) = tr (v f) := fun f =>
      truncate_map_uni (K := K) (dep := fun _ : Φ => m + 1) v f
    have s4 : ∀ i, tr (WittVector.map E (uε i)) = tr (ε i) := fun i =>
      truncate_map_eval₂Hom_uni evv ε i
    have s6 : tr (v fa) - tr (v fa') = tr Θ := by rw [← map_sub, hΘa]
    have hkill : ∀ P ∈ weightedDegreeGE p (fun _ : Fin s => m + 1) (Jet K (m + 1) Φ) 1 t, E P = 0 :=
        fun P hP => by
      rw [P.as_sum, map_sum]
      refine Finset.sum_eq_zero fun J hJ => ?_
      have hdeg : (t : ℝ) ≤ deg p 1 J := ((mem_restrictSupport_iff _).1 hP) (Finset.mem_coe.2 hJ)
      have h0 := hε J hdeg
      simp only [ev, aeval_monomial, map_one, one_mul] at h0
      rw [hE, eval₂Hom_monomial, h0, mul_zero]
    have hεn : ∀ x : Var (fun _ : Fin s => m + 1), IsNilpotent ((ε x.1.1).coeff x.1.2) :=
      isNilpotent_coeff_of_vanish (K := K) ε hε
    have hEnil : ∀ P : O (Jet K (m + 1) Φ) (fun _ : Fin s => m + 1), (∀ a ∈ P.support, a ≠ 0) →
        IsNilpotent (E P) := fun P hP => by
      have hspan : P ∈ Ideal.span (X '' Set.univ) := mem_ideal_span_X_image.2 fun a ha => by
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (hP a ha)
        exact ⟨i, Set.mem_univ _, by simpa using hi⟩
      have hle : Ideal.span (X '' Set.univ) ≤ (nilradical A).comap E :=
          Ideal.span_le.2 fun _ ⟨x, _, hx⟩ => by
        rw [← hx]
        change E (X x) ∈ nilradical A
        rw [hE, eval₂Hom_X']
        exact mem_nilradical.2 (hεn x)
      exact mem_nilradical.1 (hle hspan)
    have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hηn : IsNilpotent ((WittVector.map E (η ())).coeff 0) := by
      rw [WittVector.map_coeff]
      refine hEnil _ fun a ha h0 => ?_
      have h := ((mem_restrictSupport_iff _).1 (hη () 0 (Nat.zero_le m)).1) (Finset.mem_coe.2 ha)
      subst h0
      have hd0 : deg p 1 (0 : Mon fun _ : Fin s => m + 1) = 0 := by simp [deg]
      have : (0 : ℝ) < (p : ℝ) ^ 0 / p ^ m := div_pos (by simp) (pow_pos hp0 m)
      simp only [Set.mem_ofPred_eq, hd0] at h
      linarith
    have hfixA : ∀ (ζ : Pt p Unit (O (Jet K (m + 1) Φ) fun _ : Fin s => m + 1))
        (N : MvPolynomial (Unit ⊕ Fin s) (WittVector p (Jet K (m + 1) Φ))),
        (∀ j ≤ m, (ζ () - eval₂ mapC (Sum.elim ζ uε) N).coeff j ∈ weightedDegreeGE p _ (Jet K (m + 1) Φ) 1 t) →
          tr (WittVector.map E (ζ ())) =
            eval₂Hom ((tr.comp (WittVector.map E)).comp mapC)
              (fun i => (tr.comp (WittVector.map E)) (Sum.elim ζ uε i)) N :=
      fun ζ N h => by
        have h1 : tr (WittVector.map E (ζ () - eval₂ mapC (Sum.elim ζ uε) N)) = tr 0 :=
          WittJetsTheory.truncate_eq_iff.2 fun j hj => by
            rw [WittVector.map_coeff, WittVector.zero_coeff]; exact hkill _ (h j hj)
        rw [map_sub, map_sub, map_zero, sub_eq_zero] at h1
        rw [h1, ← comp_eval₂Hom]
        rfl
    have hηA : tr (WittVector.map E (η ())) = tr (-v fe * (evalRoot cA (fun i => T i + ε i)
        (Θ + WittVector.map E (η ())) 𝓜.W - evalRoot cA T Θ 𝓜.W -
        evalRoot cA T Θ (Polynomial.derivative 𝓜.W) * WittVector.map E (η ()))) := by
      rw [hfixA η _ fun j hj => (hη () j hj).2.2, eval₂Hom_thetaEquation]
      simp only [map_mul, map_neg, map_sub, map_add, map_evalRoot, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, s3, s4, hroot, s6]
    have hη'A : tr (WittVector.map E (η' ())) = tr (-v fb * (evalAt cA (fun i => T i + ε i) 𝓜.dl -
        evalAt cA T 𝓜.dl) * (v fb + WittVector.map E (η' ()))) := by
      rw [hfixA η' _ fun j hj => (hη' () j hj).2.2, eval₂Hom_denEquation]
      simp only [map_mul, map_neg, map_sub, map_add, map_evalAt, Function.comp_def,
        RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr, s1, s2, s3, s4, hroot]
    have hρA : ∀ f, tr (WittVector.map E (ρ f)) = tr (rho 𝓜 cA T Θ (v fb) v ε
        (WittVector.map E (η ())) (WittVector.map E (η' ())) f) := fun f => by
      simp only [hρ_def, map_rho, Function.comp_def, s1, s2, s3, s4, hroot, map_sub, s6]
    obtain ⟨Θ', v', hP', hEq⟩ := exists_isPoint_add 𝓜 hlift m fb fe hP hinv hb he
      (fun i => hεn ⟨(i, 0), Nat.succ_pos m⟩) hηn hηA hη'A
    refine ⟨Θ', v', hP', fun f => ?_⟩
    have h := hEq f
    rw [eqn_iff_truncate] at h ⊢
    rw [h, map_mul, map_mul, map_add, map_add, map_one, hρA]

private theorem jointDegree_le_of_boundedPoly {σ : Type} {g : ℕ} {a : Polynomial (MvPolynomial σ ℤ)}
    (h : BoundedPoly g a) : jointDegree a ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have h1 := (h.2 k).1
    have h2 := Polynomial.le_natDegree_of_mem_supp k hk
    have h3 := h.1
    omega

private theorem jointDegree_derivative_le_of_boundedPoly {σ : Type} {g : ℕ}
    {a : Polynomial (MvPolynomial σ ℤ)} (h : BoundedPoly g a) :
    jointDegree (Polynomial.derivative a) ≤ 2 * g :=
  Finset.sup_le fun k hk => by
    have hne : a.coeff (k + 1) ≠ 0 := fun h0 => by
      simp [Polynomial.mem_support_iff, Polynomial.coeff_derivative, h0] at hk
    have h1 : ((Polynomial.derivative a).coeff k).totalDegree ≤ g := by
      rw [Polynomial.coeff_derivative]
      refine (totalDegree_mul _ _).trans ?_
      have : ((k : MvPolynomial σ ℤ) + 1) = C ((k : ℤ) + 1) := by simp
      rw [this, totalDegree_C, add_zero]
      exact (h.2 (k + 1)).1
    have h2 := Polynomial.le_natDegree_of_ne_zero hne
    have h3 := h.1
    omega

private theorem deformationBound_le {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s g : ℕ}
    {𝓜 : Model γ s Φ B} (h : ModelBounded g 𝓜) : deformationBound 𝓜 ≤ 6 * g + 6 := by
  obtain ⟨-, hdl, hW, hel, -⟩ := h
  have he : Finset.univ.sup (fun f => jointDegree (𝓜.el f)) ≤ 2 * g :=
    Finset.sup_le fun f _ => jointDegree_le_of_boundedPoly (hel f)
  have hf : fixedCostPointDegreeBound 𝓜 ≤ 2 * g + 2 := by
    have := jointDegree_le_of_boundedPoly hW
    have := jointDegree_derivative_le_of_boundedPoly hW
    have := hdl.1
    simp only [fixedCostPointDegreeBound]
    omega
  simp only [deformationBound]
  omega

private theorem six_mul_add_six_le {a : ℕ} {G G' : ℕ → ℕ} (hG : Step a G G') (g : ℕ) :
    6 * g + 6 ≤ G' g := by
  obtain ⟨⟨hmono, hfair⟩, hit⟩ := hG
  have hcube : ∀ b, (b + 2) ^ 3 ≤ G b := fun b => by
    refine le_trans ?_ (hfair b)
    have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
    calc (b + 2) ^ 3 ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
  have hle : ∀ b, b ≤ G b := fun b =>
    (le_trans (by omega) (Nat.le_self_pow (by norm_num) (b + 2))).trans (hcube b)
  have hit1 : G^[1] g ≤ G^[9] g := hmono.monotone_iterate_of_le_map (hle g) (by norm_num)
  have hpoly : 6 * g + 6 ≤ (g + 2) ^ 3 := by
    ring_nf; nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  calc 6 * g + 6 ≤ (g + 2) ^ 3 := hpoly
    _ ≤ G g := hcube g
    _ = G^[1] g := rfl
    _ ≤ G^[9] g := hit1
    _ ≤ G' g := hit g

theorem PolynomialLeaves.deform_holds : Leaf DeformationWith := by
  intro a G G' hG γ Φ B _ _ _ s 𝓜 I g hH hC hB
  exact ⟨deformationBound 𝓜, (deformationBound_le hB).trans (six_mul_add_six_le hG g),
    deformation_deformationBound fixedPoint RootLift.rootLift 𝓜 I hH hC⟩

end AbcNumberFields.V.Four
