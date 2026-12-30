module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.SectionFormula
public import AbcConjecture.NumberFields.Vojta.Taylor.CoefficientForms

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Four
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.Gate AbcNumberFields.V.Taylor
open AbcNumberFields.V.Taylor.ClassTaylor AbcNumberFields.V.Taylor.TaylorExpansion
open AbcNumberFields.SharpDiscriminant.Core (Model Eqn)
open AbcFoundations.JetTheory (Kb)

section Classes
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : Classes Φ η ψ ζ)

private theorem monoVal_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (v : Φ → R) (u : η → Rˣ)
    (μ : Φ × (η → ℤ)) :
    monoVal (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) μ = φ (monoVal v u μ) := by
  simp only [monoVal, map_mul]
  congr 1
  have h := Units.coe_map (φ : R →* R') (∏ j, u j ^ μ.2 j)
  rw [MonoidHom.coe_coe] at h
  rw [← h, map_prod]
  simp only [map_zpow]

private theorem monoVal_mul {R : Type} [CommRing R] (v w : Φ → R) (u : η → Rˣ) (μ : Φ × (η → ℤ)) :
    monoVal (v * w) u μ = monoVal v u μ * monoVal w 1 μ := by
  simp only [monoVal, Pi.mul_apply, Pi.one_apply, one_zpow, Finset.prod_const_one, Units.val_one, mul_one]
  ring

private theorem gainTop_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ) (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) :
    𝒞.gainTop b D (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f = φ (𝒞.gainTop b D v u f) := by
  simp only [Classes.gainTop, Classes.gain, monoVal_map, map_mul, map_pow]

private theorem gainTop_mul {R : Type} [CommRing R] (b D : ℕ) (v w : Φ → R) (u : η → Rˣ) (f : ψ × Φ) :
    𝒞.gainTop b D (v * w) u f = 𝒞.gainTop b D v u f * 𝒞.gainTop b D w 1 f := by
  simp only [Classes.gainTop, Classes.gain, monoVal_mul, Pi.mul_apply]
  ring

private theorem gainTop_add {R : Type} [CommRing R] (b D D' : ℕ) (v : Φ → R) (u : η → Rˣ) (f : ψ × Φ) :
    𝒞.gainTop b (D + D') v u f = 𝒞.gainTop b D v u f * v f.2 ^ D' := by
  simp only [Classes.gainTop, pow_add]
  ring

private theorem entryTop_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ) (v : Φ → R)
    (u : η → Rˣ) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    𝒞.entryTop inv (fun g => φ (v g)) (fun j => Units.map (φ : R →* R') (u j)) f i =
      φ (𝒞.entryTop inv v u f i) := by
  rcases i with i | (_ | g)
  · simp only [Classes.entryTop, Sum.elim_inl, Classes.entry]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, monoVal_map]
  · simp [Classes.entryTop]
  · simp [Classes.entryTop]

private theorem entryTop_mul {R : Type} [CommRing R] (inv : Φ → Φ) (v w : Φ → R) (u : η → Rˣ) (f : ψ × Φ)
    (i : ζ ⊕ Option Φ) :
    𝒞.entryTop inv (v * w) u f i = 𝒞.entryTop inv v u f i * 𝒞.entryTop inv w 1 f i := by
  rcases i with i | (_ | g)
  · simp only [Classes.entryTop, Sum.elim_inl, Classes.entry]
    cases 𝒞.z f.1 i with
    | none => simp
    | some μ => simp only [Option.elim, monoVal_mul]
  · simp only [Classes.entryTop, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring
  · simp only [Classes.entryTop, Sum.elim_inr, Option.elim, Pi.mul_apply]
    ring

private theorem entryTop_inFiltration {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : WittJetsTheory.Fil S} {m : ℕ}
    (inv : Φ → Φ) {w : Φ → WittVector p S} (hw : ∀ g, WittJetsTheory.ComponentsInFiltration Ψ 0 m (w g)) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    WittJetsTheory.ComponentsInFiltration Ψ 0 m (𝒞.entryTop inv w 1 f i) := by
  rcases i with i | (_ | g)
  · simp only [Classes.entryTop, Sum.elim_inl, Classes.entry]
    cases 𝒞.z f.1 i with
    | none => exact fun j _ => by simp only [Option.elim, WittVector.zero_coeff]; exact zero_mem _
    | some μ =>
      simpa [monoVal] using hw μ.1
  · simpa [Classes.entryTop] using hw (inv f.2)
  · simpa [Classes.entryTop] using (hw g).mul (hw (inv f.2))

private theorem gainTop_inFiltration {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Ψ : WittJetsTheory.Fil S} {m : ℕ}
    {w : Φ → WittVector p S} (hw : ∀ g, WittJetsTheory.ComponentsInFiltration Ψ 0 m (w g)) (b D : ℕ) (f : ψ × Φ) :
    WittJetsTheory.ComponentsInFiltration Ψ 0 m (𝒞.gainTop b D w 1 f) := by
  simp only [Classes.gainTop, Classes.gain, monoVal, Pi.one_apply, one_zpow, Finset.prod_const_one, Units.val_one,
    mul_one]
  exact (((hw _).pow b).mul ((hw _).pow D)).of_eq (by ring)
end Classes


private abbrev EpsilonPoly (p : ℕ) [Fact p.Prime] (Φ : Type) (s n : ℕ) : Type :=
  O (O (Kb p) fun _ : Φ => n) fun _ : Fin s => n

private abbrev EpsilonMiddle (p : ℕ) [Fact p.Prime] (Φ ι : Type) (s n : ℕ) : Type :=
  O (O (O (Kb p) fun _ : Φ => n) fun _ : ι => n) fun _ : Fin s => n

section Universal
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n : ℕ}

private def liftFactor (ι : Type) (ρ : Pt p Φ (EpsilonPoly p Φ s n)) :
    Pt p Φ (EpsilonMiddle p Φ ι s n) :=
  fun f => 1 + WittVector.map (MvPolynomial.map C) (ρ f)

variable (p Φ s n) in
private def middlePoint (ι : Type) : Pt p ι (EpsilonMiddle p Φ ι s n) :=
  Pt.map C (uni p (fun _ : ι => n) (O (Kb p) fun _ : Φ => n))

private theorem liftFactor_inFiltration (hn : 0 < n) {N : ℝ} {ρ : Pt p Φ (EpsilonPoly p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weightedDegreeLE p _ (Kb p) 1 (N * deg p 1 J)) (f : Φ) :
    WittJetsTheory.ComponentsInFiltration (taylorFil (K := Kb p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 0 (n - 1) (liftFactor ι ρ f) :=
  WittJetsTheory.ComponentsInFiltration.one.add fun j hj => by
    rw [WittVector.map_coeff, zero_mul]
    exact map_C_mem (hρ f j (by omega))

private theorem middlePoint_inFiltration (hn : 0 < n) (N : ℝ) (i : ι) :
    WittJetsTheory.ComponentsInFiltration (taylorFil (K := Kb p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 1 (n - 1) (middlePoint p Φ s n ι i) :=
  fun j hj => by
    rw [middlePoint, Pt.map, WittVector.map_coeff, WittTaylor.uni_coeff_mkVar (by omega : j < n), one_mul]
    exact C_X_mem _

private theorem ev_mem_taylorFil (hn : 0 < n) (N : ℝ)
    {z : Pt p ι (EpsilonMiddle p Φ ι s n)}
    (hz : ∀ i, WittJetsTheory.ComponentsInFiltration (taylorFil (K := Kb p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N) 1 (n - 1) (z i))
    {k : ℕ} {R : O (Kb p) fun _ : ι => n} (hR : R ∈ weightedDegreeLE p _ (Kb p) 1 k) :
    ev (Kb p) _ z R ∈
      (taylorFil (K := Kb p) (Φ := Φ) (ι := ι) (κ := Fin s) p n N).F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  refine WittJetsTheory.Fil.aeval_le _ taylorFil_mono taylorFil_alg (fun v => (p : ℤ) ^ v.1.2) _ _ R (fun v _ => ?_)
    fun a ha => ?_
  · have := hz v.1.1 v.1.2 (by have h := v.2; change _ < n at h; omega)
    rw [one_mul] at this
    exact this
  · have := (deg_le_iff p hn a k).1 (mem_dLe.1 hR a ha)
    change levelWeight p a ≤ _
    exact_mod_cast this

variable (p Φ n) in
private def collapse : (O (O (Kb p) fun _ : Φ => n) fun _ : Φ => n) →ₐ[Kb p] O (Kb p) fun _ : Φ => n :=
  aevalTower (AlgHom.id (Kb p) _) X

private theorem collapse_monomial (a : Mon fun _ : Φ => n) (r : O (Kb p) fun _ : Φ => n) :
    collapse p Φ n (monomial a r) = r * monomial a 1 := by
  change eval₂ (AlgHom.id (Kb p) (O (Kb p) fun _ : Φ => n)).toRingHom X (monomial a r) = _
  rw [eval₂_monomial, monomial_eq, C_1, one_mul]
  rfl

private theorem collapse_mem (hn : 0 < n) {c : ℝ} {k : ℕ} (H : O (O (Kb p) fun _ : Φ => n) fun _ : Φ => n)
    (hH : ∀ a, H.coeff a ∈ weightedDegreeLE p _ (Kb p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < levelWeight p a → H.coeff a = 0)) :
    collapse p Φ n H ∈ weightedDegreeLE p _ (Kb p) 1 (c + k) := by
  classical
  rw [H.as_sum, map_sum]
  refine sum_mem fun a ha => ?_
  have hk : deg p 1 a ≤ k := by
    rw [deg_le_iff p hn]
    by_contra h'
    exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
  have h1 : (monomial a 1 : O (Kb p) fun _ : Φ => n) ∈ weightedDegreeLE p _ (Kb p) 1 k := by
    rw [mem_dLe]
    intro b hb
    simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
    rw [hb]
    exact hk
  rw [collapse_monomial]
  exact dLe_mul (hH a).1 h1

variable (p s n) in
private def taylorCoeff (ρ : Pt p Φ (EpsilonPoly p Φ s n)) (J : Mon fun _ : Fin s => n)
    (P : O (Kb p) fun _ : Φ => n) : O (Kb p) fun _ : Φ => n :=
  collapse p Φ n ((ev (Kb p) _ (middlePoint p Φ s n Φ * liftFactor Φ ρ) P).coeff J)

private theorem taylorCoeff_mem (hn : 0 < n) {N : ℕ} {ρ : Pt p Φ (EpsilonPoly p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weightedDegreeLE p _ (Kb p) 1 (N * deg p 1 J)) {t : ℕ}
    (J : Mon fun _ : Fin s => n) (hJ : deg p 1 J ≤ t) {k : ℕ} {P : O (Kb p) fun _ : Φ => n}
    (hP : P ∈ weightedDegreeLE p _ (Kb p) 1 k) : taylorCoeff p s n ρ J P ∈ weightedDegreeLE p _ (Kb p) 1 (((N * t : ℕ) : ℝ) + k) := by
  have hW := ev_mem_taylorFil hn (N : ℝ)
    (fun f => ((middlePoint_inFiltration (s := s) hn (N : ℝ) f).mul (liftFactor_inFiltration (ι := Φ) hn hρ f)).of_eq (by ring)) hP
  refine collapse_mem hn _ fun a => ⟨?_, (hW J a).2⟩
  exact mem_dLe.2 fun b hb => ((mem_dLe.1 (hW J a).1) b hb).trans (by
    push_cast
    exact mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg N))

variable (p s n) in
private def sectionUniv {η ψ ζ : Type} [Fintype η] (𝒞 : Classes Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ)
    (ρ : Pt p Φ (EpsilonPoly p Φ s n)) (f : ψ × Φ)
    (R : O (Kb p) fun _ : ζ ⊕ Option Φ => n) :
    EpsilonMiddle p Φ (ζ ⊕ Option Φ) s n :=
  (𝒞.gainTop b E (liftFactor (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) *
    ev (Kb p) _ (middlePoint p Φ s n (ζ ⊕ Option Φ) * 𝒞.entryTop inv (liftFactor (ζ ⊕ Option Φ) ρ) 1 f) R

private theorem sectionUniv_mem (hn : 0 < n) {N : ℝ} {ρ : Pt p Φ (EpsilonPoly p Φ s n)}
    (hρ : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weightedDegreeLE p _ (Kb p) 1 (N * deg p 1 J)) {η ψ ζ : Type}
    [Fintype η] (𝒞 : Classes Φ η ψ ζ) (inv : Φ → Φ) (b E : ℕ) (f : ψ × Φ) {k : ℕ}
    {R : O (Kb p) fun _ : ζ ⊕ Option Φ => n} (hR : R ∈ weightedDegreeLE p _ (Kb p) 1 k) :
    sectionUniv p s n 𝒞 inv b E ρ f R ∈
      (taylorFil (K := Kb p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p n N).F ((k : ℤ) * (p : ℤ) ^ (n - 1)) := by
  set Ψ := taylorFil (K := Kb p) (Φ := Φ) (ι := ζ ⊕ Option Φ) (κ := Fin s) p n N
  have hw : ∀ g, WittJetsTheory.ComponentsInFiltration Ψ 0 (n - 1) (liftFactor (ζ ⊕ Option Φ) ρ g) := liftFactor_inFiltration hn hρ
  have hbar : (𝒞.gainTop b E (liftFactor (ζ ⊕ Option Φ) ρ) 1 f).coeff 0 ^ p ^ (n - 1) ∈ Ψ.F 0 :=
    pow_mem_zero Ψ (by simpa using gainTop_inFiltration 𝒞 hw b E f 0 (Nat.zero_le _)) _
  have hev := ev_mem_taylorFil hn N (z := middlePoint p Φ s n (ζ ⊕ Option Φ) *
    𝒞.entryTop inv (liftFactor (ζ ⊕ Option Φ) ρ) 1 f)
    (fun i => ((middlePoint_inFiltration hn N i).mul (entryTop_inFiltration 𝒞 inv hw f i)).of_eq (by ring)) hR
  unfold sectionUniv
  simpa only [zero_add] using Ψ.mul hbar hev
end Universal

section Trunc
variable {p : ℕ} [Fact p.Prime] {Φ ι : Type} {s n t : ℕ} {S : Type} [CommRing S] [Algebra (Kb p) S]

variable (n) in
private def middleEval (v : Pt p Φ S) (y : Pt p ι S) :
    (O (O (Kb p) fun _ : Φ => n) fun _ : ι => n) →ₐ[Kb p] S :=
  aevalTower (ev (Kb p) _ v) fun x => (y x.1.1).coeff x.1.2

variable (s t) in
private def truncEvalAt (v : Pt p Φ S) (y : Pt p ι S) :
    (EpsilonMiddle p Φ ι s n) →ₐ[Kb p] TruncRing p S s n t :=
  (Ideal.Quotient.mkₐ (Kb p) _).comp (mapAlgHom (middleEval n v y))

private theorem truncEvalAt_apply (v : Pt p Φ S) (y : Pt p ι S)
    (P : EpsilonMiddle p Φ ι s n) :
    truncEvalAt s t v y P = Ideal.Quotient.mk (truncIdeal p S s n t)
      (MvPolynomial.map (middleEval n v y : (O (O (Kb p) fun _ : Φ => n) fun _ : ι => n) →+* S) P) := rfl

private theorem truncEvalAt_map_C (v : Pt p Φ S) (y : Pt p ι S) (P : EpsilonPoly p Φ s n) :
    truncEvalAt s t v y (MvPolynomial.map C P) =
      eval₂Hom (ev (Kb p) _ fun f => WittVector.map (algebraMap S (TruncRing p S s n t)) (v f)).toRingHom
        (fun x : Var (fun _ : Fin s => n) => (truncPoint p S s n t x.1.1).coeff x.1.2) P := by
  have h : (truncEvalAt (ι := ι) s t v y).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev (Kb p) _ fun f => WittVector.map (algebraMap S (TruncRing p S s n t)) (v f)).toRingHom
        (fun x : Var (fun _ : Fin s => n) => (truncPoint p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [truncEvalAt, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, middleEval, aevalTower_C,
        Ideal.Quotient.mkₐ_eq_mk, mk_C]
      exact (map_ev (IsScalarTower.toAlgHom (Kb p) S (TruncRing p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [truncEvalAt, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk, truncPoint, Pt.map,
        WittVector.map_coeff, WittTaylor.uni_coeff]
  exact DFunLike.congr_fun h P

private theorem map_truncEvalAt_liftFactor (v : Pt p Φ S) (y : Pt p ι S)
    (ρ : Pt p Φ (EpsilonPoly p Φ s n)) (f : Φ) :
    WittVector.map (truncEvalAt s t v y).toRingHom (liftFactor ι ρ f) =
      deformFactor ρ (fun g => truncMap p S s n t (v g)) (truncPoint p S s n t) f := by
  rw [liftFactor, map_add, map_one, deformFactor]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact truncEvalAt_map_C v y _

private theorem truncate_truncEvalAt_middlePoint (v : Pt p Φ S) (y : Pt p ι S) (i : ι) :
    WittVector.truncate n (WittVector.map (truncEvalAt s t v y).toRingHom (middlePoint p Φ s n ι i)) =
      WittVector.truncate n (truncMap p S s n t (y i)) := by
  refine WittTaylor.truncate_eq_iff.2 fun j hj => ?_
  rw [WittVector.map_coeff, truncMap, WittVector.map_coeff, middlePoint, Pt.map, WittVector.map_coeff,
    WittTaylor.uni_coeff_mkVar (dep := fun _ : ι => n) hj, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    truncEvalAt, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, middleEval, aevalTower_X,
    Ideal.Quotient.mkₐ_eq_mk, mk_C]
  rfl

private theorem ev_deformedStability {ρ : Pt p Φ (EpsilonPoly p Φ s n)} (v : Pt p Φ S)
    {v' : Pt p Φ (TruncRing p S s n t)}
    (hv' : ∀ g, Eqn n (v' g) (truncMap p S s n t (v g) *
      deformFactor ρ (fun g => truncMap p S s n t (v g)) (truncPoint p S s n t) g))
    (P : O (Kb p) fun _ : Φ => n) :
    ev (Kb p) _ v' P = truncEvalAt s t v v (ev (Kb p) _ (middlePoint p Φ s n Φ * liftFactor Φ ρ) P) := by
  rw [map_ev]
  refine DFunLike.congr_fun (ev_congr fun g => ?_) P
  rw [WittTaylor.truncate_eq_iff.2 (hv' g)]
  simp only [Pt.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
  rw [truncate_truncEvalAt_middlePoint, map_truncEvalAt_liftFactor]

private theorem middleEval_eq_ev_collapse (v : Pt p Φ S) (H : O (O (Kb p) fun _ : Φ => n) fun _ : Φ => n) :
    middleEval n v v H = ev (Kb p) _ v (collapse p Φ n H) := by
  have h : middleEval n v v = (ev (Kb p) _ v).comp (collapse p Φ n) := by
    refine AlgHom.coe_ringHom_injective (MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_)
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, middleEval, collapse, aevalTower_C, AlgHom.id_apply]
    · simp only [RingHom.coe_coe, AlgHom.comp_apply, middleEval, collapse, aevalTower_X, ev_X]
  exact DFunLike.congr_fun h H

private theorem formValue_deformedStability (hn : 0 < n) {η ψ ζ : Type} [Fintype η] (𝒞 : Classes Φ η ψ ζ) (inv : Φ → Φ)
    (b E : ℕ) {ρ : Pt p Φ (EpsilonPoly p Φ s n)} (v : Pt p Φ S)
    (u : η → (WittVector p S)ˣ) {v' : Pt p Φ (TruncRing p S s n t)}
    (hv' : ∀ g, Eqn n (v' g) (truncMap p S s n t (v g) *
      deformFactor ρ (fun g => truncMap p S s n t (v g)) (truncPoint p S s n t) g))
    (f : ψ × Φ) (R : O (Kb p) fun _ : ζ ⊕ Option Φ => n) :
    formValue (𝒞.gainTop b E v'
        (fun j => Units.map (truncMap p S s n t : WittVector p S →* WittVector p (TruncRing p S s n t)) (u j)) f) R
        (𝒞.entryTop inv v'
          (fun j => Units.map (truncMap p S s n t : WittVector p S →* WittVector p (TruncRing p S s n t)) (u j)) f) =
      algebraMap S (TruncRing p S s n t) ((𝒞.gainTop b E v u f).coeff 0 ^ p ^ (n - 1)) *
        truncEvalAt s t v (𝒞.entryTop inv v u f) (sectionUniv p s n 𝒞 inv b E ρ f R) := by
  set Ψ := truncEvalAt s t v (𝒞.entryTop inv v u f) with hΨ
  set w := deformFactor ρ (fun g => truncMap p S s n t (v g)) (truncPoint p S s n t) with hwdef
  set u' := fun j =>
    Units.map (truncMap p S s n t : WittVector p S →* WittVector p (TruncRing p S s n t)) (u j) with hu'
  have hw : (fun g => WittVector.map Ψ.toRingHom (liftFactor (ζ ⊕ Option Φ) ρ g)) = w :=
    funext fun g => map_truncEvalAt_liftFactor v _ ρ g
  have h1 : (fun j => Units.map (WittVector.map (p := p) Ψ.toRingHom :
      WittVector p (EpsilonMiddle p Φ (ζ ⊕ Option Φ) s n) →*
        WittVector p (TruncRing p S s n t)) ((1 : η → _) j)) = 1 :=
    funext fun j => by simp
  have hg : (𝒞.gainTop b E v' u' f).coeff 0 =
      algebraMap S _ ((𝒞.gainTop b E v u f).coeff 0) *
        Ψ ((𝒞.gainTop b E (liftFactor (ζ ⊕ Option Φ) ρ) 1 f).coeff 0) := by
    have e : (𝒞.gainTop b E v' u' f).coeff 0 =
        (𝒞.gainTop b E ((fun g => truncMap p S s n t (v g)) * w) u' f).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply]
      rw [← gainTop_map, ← gainTop_map]
      refine congrArg (fun x => 𝒞.gainTop b E x _ f) (funext fun g => ?_)
      simp only [WittVector.constantCoeff_apply]
      exact hv' g 0 hn
    rw [e, gainTop_mul, WittVector.mul_coeff_zero, hu', gainTop_map, truncMap, WittVector.map_coeff, ← hw, ← h1,
      gainTop_map, WittVector.map_coeff]
    rfl
  have he : ev (Kb p) _ (𝒞.entryTop inv v' u' f) R =
      Ψ (ev (Kb p) _ (middlePoint p Φ s n (ζ ⊕ Option Φ) * 𝒞.entryTop inv (liftFactor (ζ ⊕ Option Φ) ρ) 1 f) R) := by
    rw [map_ev]
    refine DFunLike.congr_fun (ev_congr fun i => ?_) R
    have e1 : WittVector.truncate n (𝒞.entryTop inv v' u' f i) =
        WittVector.truncate n (𝒞.entryTop inv ((fun g => truncMap p S s n t (v g)) * w) u' f i) := by
      rw [← entryTop_map, ← entryTop_map]
      refine congrArg (fun x => 𝒞.entryTop inv x _ f i) (funext fun g => ?_)
      exact WittTaylor.truncate_eq_iff.2 (hv' g)
    rw [e1, entryTop_mul, map_mul, hu', entryTop_map]
    simp only [Pt.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [truncate_truncEvalAt_middlePoint]
    congr 1
    all_goals first | rfl | rw [entryTop_map] | rw [← hw, ← h1, entryTop_map]
  rw [formValue, hg, he, sectionUniv, map_mul, map_pow, mul_pow, map_pow]
  ring
end Trunc

section Clear
variable {p : ℕ} [Fact p.Prime] {Φ : Type} {n : ℕ}

variable (p n) in
private def pullLast (ζ : Type) : O (Kb p) (fun _ : Option Φ => n) →ₐ[Kb p] O (Kb p) fun _ : ζ ⊕ Option Φ => n :=
  ev (Kb p) _ fun o => uni p (fun _ : ζ ⊕ Option Φ => n) (Kb p) (Sum.inr o)

private theorem ev_pullLast {ζ S : Type} [CommRing S] [Algebra (Kb p) S] (z : Pt p (ζ ⊕ Option Φ) S)
    (X : O (Kb p) fun _ : Option Φ => n) :
    ev (Kb p) _ z (pullLast p n ζ X) = ev (Kb p) _ (fun o => z (Sum.inr o)) X := by
  have h : (ev (Kb p) _ z).comp (pullLast p n ζ) = ev (Kb p) _ (fun o => z (Sum.inr o)) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, pullLast, ev_X]
    rw [WittTaylor.uni_coeff_mkVar (dep := fun _ : ζ ⊕ Option Φ => n) (l := Sum.inr v.1.1) v.2, ev_X]
    rfl
  exact DFunLike.congr_fun h X

private theorem pullLast_mem {ζ : Type} (hn : 0 < n) {X : O (Kb p) fun _ : Option Φ => n} {c : ℝ}
    (hX : X ∈ weightedDegreeLE p _ (Kb p) 1 c) : pullLast p n ζ X ∈ weightedDegreeLE p _ (Kb p) 1 c := by
  have h : aeval (fun v : Var (fun _ : Option Φ => n) =>
      (uni p (fun _ : ζ ⊕ Option Φ => n) (Kb p) (Sum.inr v.1.1)).coeff v.1.2) X ∈
      (WittJetsTheory.filLe (Kb p) fun v : Var (fun _ : ζ ⊕ Option Φ => n) => (p : ℤ) ^ v.1.2).F ⌊c * (p : ℝ) ^ (n - 1)⌋ := by
    refine WittJetsTheory.Fil.aeval_le _ (WittJetsTheory.filLe_mono _)
      (fun a => by rw [MvPolynomial.algebraMap_eq]; exact WittJetsTheory.C_mem_filLe _ a)
      (fun v : Var (fun _ : Option Φ => n) => (p : ℤ) ^ v.1.2) _ _ X (fun v _ => ?_) fun a ha => ?_
    · rw [WittTaylor.uni_coeff_mkVar v.2]
      exact WittJetsTheory.X_mem_filLe _ _
    · exact Int.le_floor.2 (by exact_mod_cast (deg_le_iff p hn a c).1 (mem_dLe.1 hX a ha))
  have e : pullLast p n ζ X = aeval (fun v : Var (fun _ : Option Φ => n) =>
      (uni p (fun _ : ζ ⊕ Option Φ => n) (Kb p) (Sum.inr v.1.1)).coeff v.1.2) X := rfl
  rw [e, mem_dLe]
  intro b hb
  rw [deg_le_iff p hn]
  exact (Int.cast_le.2 (h b hb)).trans (Int.floor_le _)

private theorem exists_cleared_entries [Finite Φ] (clear : ClearRing) (hn : 0 < n) {η ψ ζ : Type} [Fintype η]
    (𝒞 : Classes Φ η ψ ζ) (inv : Φ → Φ) (f : ψ × Φ) (c k : ℕ)
    (H : O (O (Kb p) fun _ : Φ => n) fun _ : ζ ⊕ Option Φ => n)
    (hH : ∀ a, H.coeff a ∈ weightedDegreeLE p _ (Kb p) 1 c ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < levelWeight p a → H.coeff a = 0)) :
    ∃ R' : O (Kb p) (fun _ : ζ ⊕ Option Φ => n), R' ∈ weightedDegreeLE p _ (Kb p) 1 (k + n * c : ℕ) ∧
      ∀ (S : Type) [CommRing S] [Algebra (Kb p) S] (v : Pt p Φ S) (u : η → (WittVector p S)ˣ),
        ev (Kb p) _ (𝒞.entryTop inv v u f) R' = ((v (inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * c) *
          middleEval n v (𝒞.entryTop inv v u f) H := by
  classical
  have := Fintype.ofFinite Φ
  have hc := fun (h : O (Kb p) fun _ : Φ => n) (hh : h ∈ weightedDegreeLE p _ (Kb p) 1 c) => clear p (Kb p) Φ n c h hn hh
  choose Rc hRdeg hRev using hc
  refine ⟨∑ a ∈ H.support, monomial a 1 * pullLast p n ζ (Rc (H.coeff a) (hH a).1), sum_mem fun a ha => ?_, ?_⟩
  · have hk : deg p 1 a ≤ k := by
      rw [deg_le_iff p hn]
      by_contra h'
      exact mem_support_iff.1 ha ((hH a).2 (by exact_mod_cast not_le.1 h'))
    have h1 : (monomial a 1 : O (Kb p) fun _ : ζ ⊕ Option Φ => n) ∈ weightedDegreeLE p _ (Kb p) 1 k := by
      rw [mem_dLe]
      intro b hb
      simp only [support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at hb
      rw [hb]
      exact hk
    have h2 := pullLast_mem (ζ := ζ) hn (c := ((n * c : ℕ) : ℝ))
      (mem_dLe.2 fun b hb => le_of_eq (mem_dEq.1 (hRdeg (H.coeff a) (hH a).1) b hb))
    simpa using dLe_mul h1 h2
  · intro S _ _ v u
    have hm : ∀ (a : Mon fun _ : ζ ⊕ Option Φ => n) (r : O (Kb p) fun _ : Φ => n),
        middleEval n v (𝒞.entryTop inv v u f) (monomial a r) =
          ev (Kb p) _ v r * ev (Kb p) _ (𝒞.entryTop inv v u f) (monomial a 1) := fun a r => by
      change eval₂ (ev (Kb p) (fun _ : Φ => n) v).toRingHom (fun x : Var (fun _ : ζ ⊕ Option Φ => n) =>
        (𝒞.entryTop inv v u f x.1.1).coeff x.1.2) (monomial a r) = _
      simp only [eval₂_monomial, ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [map_sum]
    conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun o : Option Φ => 𝒞.entryTop inv v u f (Sum.inr o)) = fun o => o.elim 1 v * v (inv f.2) := rfl
    rw [map_mul, ev_pullLast, e, hRev _ _ S (v (inv f.2)) v, hm]
    ring
end Clear

private theorem mul_mul_le_of_step_for_cost {a : ℕ} {G G' : ℕ → ℕ} (h : Step a G G') {g n t N : ℕ} (hN : N ≤ G g) :
    n * N * t ≤ G' (g + n + t) := by
  obtain ⟨⟨hmono, hfair⟩, hit⟩ := h
  have hsq : ∀ y, y * y ≤ G y := fun y => by
    have h1 : y * y ≤ (a + y + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (a + y + 2) ^ 2 ≤ (a + y + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) (le_trans (by norm_num : 2 ≤ 10 ^ 2) (Nat.pow_le_pow_left (by omega) 2))
    exact h1.trans (h2.trans (hfair y))
  have hid : id ≤ G := fun y => (Nat.le_mul_self y).trans (hsq y)
  have h1 : n * t ≤ G (g + n + t) :=
    (Nat.mul_le_mul (by omega : n ≤ g + n + t) (by omega : t ≤ g + n + t)).trans (hsq _)
  have h2 : N ≤ G (g + n + t) := hN.trans (hmono (by omega))
  have h4 : G (G (g + n + t)) ≤ G^[9] (g + n + t) := by
    rw [show G^[9] (g + n + t) = G^[7] (G^[2] (g + n + t)) by rw [← Function.iterate_add_apply]]
    exact Function.id_le_iterate_of_id_le hid 7 (G^[2] (g + n + t))
  calc n * N * t = (n * t) * N := by ring
    _ ≤ G (g + n + t) * G (g + n + t) := Nat.mul_le_mul h1 h2
    _ ≤ G (G (g + n + t)) := hsq _
    _ ≤ G^[9] (g + n + t) := h4
    _ ≤ G' (g + n + t) := hit _

section Shift
variable {p : ℕ} [Fact p.Prime] {s n t : ℕ} {S : Type} [CommRing S] [Algebra (Kb p) S]

private theorem ev_shift (T : Pt p (Fin s) S) (N : O (Kb p) fun _ : Fin s => n) :
    ev (Kb p) _ ((fun i => truncMap p S s n t (T i)) + truncPoint p S s n t) N =
      Ideal.Quotient.mk _ (ev (Kb p) _ (Pt.map C T + uni p _ S) N) := by
  have e : (fun i => truncMap p S s n t (T i)) + truncPoint p S s n t =
      Pt.map (Ideal.Quotient.mkₐ (Kb p) (truncIdeal p S s n t) :
        (O S fun _ : Fin s => n) →+* TruncRing p S s n t) (Pt.map C T + uni p _ S) := by
    rw [Pt.map_add]
    congr 1
  rw [e, ← map_ev, Ideal.Quotient.mkₐ_eq_mk]

private theorem coeff_ev_shift (T : Pt p (Fin s) S) (N : O (Kb p) fun _ : Fin s => n) (J : Mon fun _ : Fin s => n) :
    (ev (Kb p) _ (Pt.map C T + uni p _ S) N).coeff J = ev (Kb p) _ T (D p _ J N) := by
  classical
  rw [taylor (Pt.map C T) (uni p _ S) N (s := insert J (cop p _ (Kb p) N).support)
    (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
  · rw [ev_uni_map, map_monomial, map_one, ev_map_C, coeff_C_mul, coeff_monomial]
    simp
  · intro I _ hI
    rw [ev_uni_map, map_monomial, map_one, ev_map_C, coeff_C_mul, coeff_monomial]
    simp [hI]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h
end Shift

theorem sectionTaylorOf_holds : SectionTaylorOf := by
  intro clear a G G' hstep deform γ Φ _ _ s 𝓜 I n t g hvalid hn
  obtain ⟨hold, hcomp, hbd⟩ := hvalid
  obtain ⟨N, hNG, hN⟩ := deform γ Φ Unit s 𝓜 I g hold hcomp hbd
  refine ⟨n * N * t, mul_mul_le_of_step_for_cost hstep hNG, fun p _ c hc => ?_⟩
  obtain ⟨ρ, hρ, hdef⟩ := hN p (Kb p) n (t + 1) c hn hc
  have hρ' : ∀ f, ∀ j < n, ∀ J, ((ρ f).coeff j).coeff J ∈ weightedDegreeLE p _ (Kb p) 1 ((N : ℝ) * deg p 1 J) :=
    fun f j hj J => (hρ f j hj).2 J
  have deformAt : ∀ (S : Type) [CommRing S] [Algebra (Kb p) S] (T : Pt p (Fin s) S) (Θ : WittVector p S)
      (v : Pt p Φ S), WittPoint 𝓜 p c T Θ v → ∃ (Θ' : WittVector p (TruncRing p S s n t))
        (v' : Pt p Φ (TruncRing p S s n t)),
        WittPoint 𝓜 p c ((fun i => truncMap p S s n t (T i)) + truncPoint p S s n t) Θ' v' ∧
        ∀ g, Eqn n (v' g) (truncMap p S s n t (v g) *
          deformFactor ρ (fun g => truncMap p S s n t (v g)) (truncPoint p S s n t) g) := by
    intro S _ _ T Θ v hpt
    have hc' : ∀ g, truncMap p S s n t (WittVector.map (algebraMap (Kb p) S) (c g)) =
        WittVector.map (algebraMap (Kb p) (TruncRing p S s n t)) (c g) := fun g => by
      ext j
      simp only [truncMap, WittVector.map_coeff]
      exact (IsScalarTower.algebraMap_apply (Kb p) S (TruncRing p S s n t) _).symm
    have hpt1 := isPoint_map 𝓜 (truncMap p S s n t) hpt
    simp only [hc'] at hpt1
    have hεv : ∀ J' : Mon fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ deg p 1 J' →
        ev (Kb p) _ (truncPoint p S s n t) (monomial J' 1) = 0 := fun J' hJ' => by
      rw [ev_truncPoint, map_monomial, map_one]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
    exact hdef (TruncRing p S s n t) (fun i => truncMap p S s n t (T i))
      (truncPoint p S s n t) (truncMap p S s n t Θ) (fun f => truncMap p S s n t (v f)) hpt1 hεv
  refine ⟨fun J P => taylorCoeff p s n ρ J P, fun J hJ => ⟨fun k P hP => ?_, ?_, ?_⟩⟩
  · have h := taylorCoeff_mem hn hρ' J hJ hP
    refine mem_dLe.2 fun b hb => ((mem_dLe.1 h) b hb).trans ?_
    have hle : N * t ≤ n * N * t := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hn
    push_cast
    have hle' : ((N * t : ℕ) : ℝ) ≤ ((n * N * t : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hle'
    linarith
  · intro η ψ ζ _ _ 𝒞 b E k P hP f
    obtain ⟨R, hR, hRf⟩ := hP f
    have hY := sectionUniv_mem (s := s) hn hρ' 𝒞 𝓜.inv b E f hR
    have hH : ∀ a, ((sectionUniv p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a ∈
        weightedDegreeLE p _ (Kb p) 1 ((N * t : ℕ) : ℝ) ∧ ((k : ℤ) * (p : ℤ) ^ (n - 1) < levelWeight p a →
          ((sectionUniv p s n 𝒞 𝓜.inv b E ρ f R).coeff J).coeff a = 0) :=
      fun a => ⟨mem_dLe.2 fun b hb => ((mem_dLe.1 (hY J a).1) b hb).trans (by
        push_cast
        exact mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg N)), (hY J a).2⟩
    obtain ⟨R', hR'deg, hR'ev⟩ := exists_cleared_entries clear hn 𝒞 𝓜.inv f (N * t) k _ hH
    refine ⟨R', by rwa [← Nat.mul_assoc] at hR'deg, ?_⟩
    intro S _ _ T Θ v u hpt
    obtain ⟨Θ', v', hpt', hv'⟩ := deformAt S T Θ v hpt
    have hform := hRf (TruncRing p S s n t) _ Θ' v'
      (fun j => Units.map (truncMap p S s n t : WittVector p S →* WittVector p (TruncRing p S s n t)) (u j)) hpt'
    rw [ev_deformedStability v hv', formValue_deformedStability hn 𝒞 𝓜.inv b E v u hv' f R, truncEvalAt_apply,
      truncEvalAt_apply, ← mk_C, ← map_mul] at hform
    have hcoeff := coeff_eq_of_mk_eq hform hJ
    rw [coeff_map, coeff_C_mul, coeff_map, RingHom.coe_coe, RingHom.coe_coe, middleEval_eq_ev_collapse] at hcoeff
    have hh := (hold (WittVector p S) _ T Θ v (satisfies_map _ hc) hpt.1 hpt.2.1 hpt.2.2).2.1 f.2
    have hinv : (v f.2).coeff 0 * (v (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
    have hpow : (v f.2 ^ (n * N * t)).coeff 0 = (v f.2).coeff 0 ^ (n * N * t) := by
      simp only [← WittVector.constantCoeff_apply, map_pow]
    have hab : ((v f.2).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
        ((v (𝓜.inv f.2)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
      rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow, hinv, one_pow]
    change ev (Kb p) _ v (collapse p Φ n _) = _
    rw [hcoeff, formValue, hR'ev S v u, gainTop_add, WittVector.mul_coeff_zero, hpow]
    linear_combination (-((𝒞.gainTop b E v u f).coeff 0 ^ p ^ (n - 1) *
      middleEval n v (𝒞.entryTop 𝓜.inv v u f) ((sectionUniv p s n 𝒞 𝓜.inv b E ρ f R).coeff J))) * hab
  · intro Nn P P' hprod S _ _ T Θ v hpt
    obtain ⟨Θ', v', hpt', hv'⟩ := deformAt S T Θ v hpt
    have h := hprod _ _ Θ' v' hpt'
    rw [ev_deformedStability v hv', ev_deformedStability v hv', ← map_mul, ev_shift, truncEvalAt_apply] at h
    have hcoeff := coeff_eq_of_mk_eq h hJ
    rw [coeff_ev_shift, coeff_map, coeff_mul, map_sum] at hcoeff
    rw [hcoeff]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, RingHom.coe_coe, middleEval_eq_ev_collapse, middleEval_eq_ev_collapse]
    rfl

end AbcNumberFields.V.Four
