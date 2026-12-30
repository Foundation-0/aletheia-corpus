module
public import AbcConjecture.NumberFields.Vojta.Taylor.TaylorExpansion

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Taylor
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.V.Types
open AbcNumberFields.SharpDiscriminant.Core (Model Eqn)

namespace ClassTaylor
open TaylorExpansion

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : Model γ s Φ B)

theorem isPoint_map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S} {T : Fin s → S} {Θ : S}
    {v : Φ → S} (h : IsPoint 𝓜 c T Θ v) :
    IsPoint 𝓜 (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, evalAt (fun g => f (c g)) (fun i => f (T i)) P = f (evalAt c T P) := fun P => by
    rw [evalAt, evalAt, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, evalRoot (fun g => f (c g)) (fun i => f (T i)) (f Θ) a = f (evalRoot c T Θ a) := fun a => by
    rw [evalRoot, evalRoot, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero], fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem satisfies_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → R} (h : Satisfies I c) : Satisfies I fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _


end Main

section Trunc
variable (p : ℕ) [Fact p.Prime]

theorem ev_uni_map {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ} (Q : O K dep) :
    ev K dep (uni p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (uni p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [ev_X, WittTaylor.uni_coeff (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem ev_map_C {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ} (z : Pt p ι S)
    (Q : O K dep) : ev K dep (Pt.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (map_ev (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def truncIdeal : Ideal (O S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ deg p 1 J})

abbrev TruncRing : Type := O S (fun _ : Fin s => n) ⧸ truncIdeal p S s n t

def truncPoint : Pt p (Fin s) (TruncRing p S s n t) := Pt.map (Ideal.Quotient.mk _) (uni p _ S)

def truncMap : WittVector p S →+* WittVector p (TruncRing p S s n t) := WittVector.map (algebraMap S _)

variable {p S s n t}

theorem ev_truncPoint {K : Type} [CommRing K] [Algebra K S] (Q : O K fun _ : Fin s => n) :
    ev K _ (truncPoint p S s n t) Q = Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← ev_uni_map p]
  exact (map_ev (Ideal.Quotient.mkₐ K (truncIdeal p S s n t)) (uni p _ S) Q).symm

theorem mk_C (x : S) : Ideal.Quotient.mk (truncIdeal p S s n t) (C x) = algebraMap S (TruncRing p S s n t) x := rfl

theorem coeff_eq_of_mk_eq {P P' : O S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (truncIdeal p S s n t) P = Ideal.Quotient.mk _ P') {J : Mon fun _ : Fin s => n}
    (hJ : deg p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, truncIdeal, mem_ideal_span_monomial_image] at h
  by_contra hne
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 hne)
  have : deg p 1 J' ≤ deg p 1 J := by
    rw [← add_tsub_cancel_of_le hle, deg_add]
    exact le_add_of_nonneg_right (deg_nonneg (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ deg p 1 J' := hJ'
  linarith
end Trunc

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : Model γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {n t : ℕ}
variable {K : Type} [CommRing K] [Algebra K S] (κ : Class Φ B s)

variable (n) in
def towerEval (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ) :
    O (O K fun _ : Φ => n) (fun _ : Tower Φ s => n) →ₐ[K] S :=
  aevalTower (ev K _ v) fun x => (κ.tower 𝓜 v u x.1.1).coeff x.1.2

variable (t) in
def truncEval (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ) :
    (O (O (O K fun _ : Φ => n) fun _ : Tower Φ s => n) fun _ : Fin s => n) →ₐ[K] TruncRing p S s n t :=
  (Ideal.Quotient.mkₐ K _).comp (mapAlgHom (towerEval 𝓜 n κ v u))

theorem truncEval_map_C (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ) (P : O (O K fun _ : Φ => n) fun _ : Fin s => n) :
    truncEval 𝓜 t κ v u (MvPolynomial.map C P) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (TruncRing p S s n t)) (v f)).toRingHom
        (fun x : Var (fun _ : Fin s => n) => (truncPoint p S s n t x.1.1).coeff x.1.2) P := by
  have h : (truncEval (K := K) (n := n) 𝓜 t κ v u).toRingHom.comp (MvPolynomial.map C) =
      eval₂Hom (ev K _ fun f => WittVector.map (algebraMap S (TruncRing p S s n t)) (v f)).toRingHom
        (fun x : Var (fun _ : Fin s => n) => (truncPoint p S s n t x.1.1).coeff x.1.2) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun x => ?_
    · simp only [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [truncEval, AlgHom.comp_apply, mapAlgHom_apply, map_C, RingHom.coe_coe, towerEval, aevalTower_C,
        Ideal.Quotient.mkₐ_eq_mk, mk_C]
      exact (map_ev (IsScalarTower.toAlgHom K S (TruncRing p S s n t)) v r)
    · simp only [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [truncEval, AlgHom.comp_apply, mapAlgHom_apply, map_X, Ideal.Quotient.mkₐ_eq_mk, truncPoint, Pt.map,
        WittVector.map_coeff, WittTaylor.uni_coeff]
  exact DFunLike.congr_fun h P

def deformFactor {A : Type} [CommRing A] [Algebra K A] (ρ : Pt p Φ (O (O K fun _ : Φ => n) fun _ : Fin s => n))
    (w : Pt p Φ A) (ε : Pt p (Fin s) A) : Pt p Φ A := fun f =>
  1 + WittVector.map (eval₂Hom (ev K _ w).toRingHom fun x : Var (fun _ : Fin s => n) => (ε x.1.1).coeff x.1.2) (ρ f)

theorem map_truncEval_onePlus (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ)
    (ρ : Pt p Φ (O (O K fun _ : Φ => n) fun _ : Fin s => n)) (f : Φ) :
    WittVector.map (truncEval (K := K) (n := n) 𝓜 t κ v u).toRingHom (onePlus p n ρ f) =
      deformFactor ρ (fun g => truncMap p S s n t (v g)) (truncPoint p S s n t) f := by
  rw [onePlus, map_add, map_one, deformFactor]
  congr 1
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact truncEval_map_C 𝓜 κ v u _

theorem truncate_truncEval_towerPoint (v : Pt p Φ S) (u : Bool → (WittVector p S)ˣ) (i : Tower Φ s) :
    WittVector.truncate n (WittVector.map (truncEval (K := K) (n := n) 𝓜 t κ v u).toRingHom
      (towerPoint p n i)) = WittVector.truncate n (truncMap p S s n t (κ.tower 𝓜 v u i)) := by
  refine WittTaylor.truncate_eq_iff.2 fun j hj => ?_
  rw [WittVector.map_coeff, truncMap, WittVector.map_coeff, towerPoint, Pt.map, WittVector.map_coeff,
    WittTaylor.uni_coeff_mkVar (dep := fun _ : Tower Φ s => n) hj, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, truncEval, AlgHom.comp_apply,
    mapAlgHom_apply, map_C, RingHom.coe_coe, towerEval, aevalTower_X, Ideal.Quotient.mkₐ_eq_mk, mk_C]
  rfl
end Main

end ClassTaylor

open ClassTaylor TaylorExpansion in
theorem classTaylorOf : ClassTaylorOf := by
  intro deform clear γ Φ B _ s 𝓜 I hold hcomp n t hn
  obtain ⟨N, hN⟩ := deform γ Φ B s 𝓜 I hold hcomp
  refine ⟨n * N * t, fun p _ c hc κ l E k Q R hR hF J hJ => ?_⟩
  obtain ⟨ρ, hρ, hdef⟩ := hN p (JetTheory.Kb p) n (t + 1) c hn hc
  have hG := taylorUniv_mem 𝓜 (κ := κ) hn (N : ℝ) ρ (fun f j hj J => (hρ f j hj).2 J) l E k R hR
  have hH : ∀ a, ((taylorUniv p 𝓜 κ n l E ρ R).coeff J).coeff a ∈ weightedDegreeLE p _ (JetTheory.Kb p) 1 ((N * t : ℕ) : ℝ) ∧
      ((k : ℤ) * (p : ℤ) ^ (n - 1) < levelWeight p a → ((taylorUniv p 𝓜 κ n l E ρ R).coeff J).coeff a = 0) :=
    fun a => ⟨mem_dLe.2 fun b hb => ((mem_dLe.1 (hG J a).1) b hb).trans (by
      push_cast
      exact mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg N)), (hG J a).2⟩
  obtain ⟨R', hR'deg, hR'ev⟩ := exists_cleared (𝓜 := 𝓜) (κ := κ) clear hn (N * t) k _ hH
  refine ⟨R', by rwa [← Nat.mul_assoc] at hR'deg, ?_⟩
  intro S _ _ T Θ v u c' h1 h2 h3
  have hc' : ∀ g, truncMap p S s n t (c' g) =
      WittVector.map (algebraMap (JetTheory.Kb p) (TruncRing p S s n t)) (c g) := fun g => by
    ext j
    simp only [truncMap, c', WittVector.map_coeff]
    exact (IsScalarTower.algebraMap_apply (JetTheory.Kb p) S (TruncRing p S s n t) _).symm
  have hpt := isPoint_map 𝓜 (truncMap p S s n t) (c := c') ⟨h1, h2, h3⟩
  simp only [hc'] at hpt
  have hεv : ∀ J' : Mon fun _ : Fin s => n, ((t + 1 : ℕ) : ℝ) ≤ deg p 1 J' →
      ev (JetTheory.Kb p) _ (truncPoint p S s n t) (monomial J' 1) = 0 := fun J' hJ' => by
    rw [ev_truncPoint, map_monomial, map_one]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨J', by push_cast at hJ'; exact hJ', rfl⟩)
  obtain ⟨Θ', v', hpt', hv'⟩ := hdef (TruncRing p S s n t) (fun i => truncMap p S s n t (T i))
    (truncPoint p S s n t) (truncMap p S s n t Θ) (fun f => truncMap p S s n t (v f)) hpt hεv
  have hform := hF (TruncRing p S s n t) ((fun i => truncMap p S s n t (T i)) + truncPoint p S s n t) Θ' v'
    (fun b => Units.map (truncMap p S s n t) (u b)) hpt'.1 hpt'.2.1 hpt'.2.2
  have hv'' : ∀ f, Eqn n (v' f) (((fun f => truncMap p S s n t (v f)) *
      deformFactor ρ (fun f => truncMap p S s n t (v f)) (truncPoint p S s n t)) f) := hv'
  have hg0 : (κ.gain 𝓜 l E v' (fun b => Units.map (truncMap p S s n t) (u b))).coeff 0 =
      algebraMap S _ ((κ.gain 𝓜 l E v u).coeff 0) *
        (κ.gain 𝓜 l E (deformFactor ρ (fun f => truncMap p S s n t (v f)) (truncPoint p S s n t)) 1).coeff 0 := by
    have e : (κ.gain 𝓜 l E v' (fun b => Units.map (truncMap p S s n t) (u b))).coeff 0 =
        (κ.gain 𝓜 l E ((fun f => truncMap p S s n t (v f)) *
          deformFactor ρ (fun f => truncMap p S s n t (v f)) (truncPoint p S s n t))
            (fun b => Units.map (truncMap p S s n t) (u b))).coeff 0 := by
      rw [gain_coeff_zero, gain_coeff_zero, hv'' _ 0 hn, hv'' _ 0 hn]
    rw [e, gain_mul, gain_map, WittVector.mul_coeff_zero, truncMap, WittVector.map_coeff]
  have htow : ev (JetTheory.Kb p) _ (κ.tower 𝓜 v' (fun b => Units.map (truncMap p S s n t) (u b))) R =
      ev (JetTheory.Kb p) _ (fun i => truncMap p S s n t (κ.tower 𝓜 v u i) *
        κ.tower 𝓜 (deformFactor ρ (fun f => truncMap p S s n t (v f)) (truncPoint p S s n t)) 1 i) R := by
    have h := ev_congr (K := JetTheory.Kb p) (dep := fun _ : Tower Φ s => n)
      (fun i => tower_truncate 𝓜 κ n (fun b => Units.map (truncMap p S s n t) (u b))
        (fun g => WittTaylor.truncate_eq_iff.2 (hv'' g)) i)
    rw [h, tower_mul, show κ.tower 𝓜 (fun f => truncMap p S s n t (v f)) (fun b => Units.map (truncMap p S s n t) (u b))
      = fun i => truncMap p S s n t (κ.tower 𝓜 v u i) from funext (tower_map 𝓜 κ _ v u)]
    rfl
  have hχG : truncEval 𝓜 t κ v u (taylorUniv p 𝓜 κ n l E ρ R) =
      (κ.gain 𝓜 l E (deformFactor ρ (fun f => truncMap p S s n t (v f)) (truncPoint p S s n t)) 1).coeff 0 ^
          p ^ (n - 1) * ev (JetTheory.Kb p) _ (fun i => truncMap p S s n t (κ.tower 𝓜 v u i) *
        κ.tower 𝓜 (deformFactor ρ (fun f => truncMap p S s n t (v f)) (truncPoint p S s n t)) 1 i) R := by
    have hw : (fun f => WittVector.map (truncEval (K := JetTheory.Kb p) (n := n) 𝓜 t κ v u).toRingHom (onePlus p n ρ f)) =
        deformFactor ρ (fun f => truncMap p S s n t (v f)) (truncPoint p S s n t) :=
      funext fun f => map_truncEval_onePlus 𝓜 κ v u ρ f
    have h1u : (fun b => Units.map (WittVector.map (p := p) (truncEval (K := JetTheory.Kb p) (n := n) 𝓜 t κ v u).toRingHom :
        WittVector p (O (O (O (JetTheory.Kb p) fun _ : Φ => n) fun _ : Tower Φ s => n) fun _ : Fin s => n) →*
          WittVector p (TruncRing p S s n t))
        ((1 : Bool → (WittVector p (O (O (O (JetTheory.Kb p) fun _ : Φ => n) fun _ : Tower Φ s => n)
          fun _ : Fin s => n))ˣ) b)) = 1 := funext fun b => by simp
    have e1 : truncEval 𝓜 t κ v u ((κ.gain 𝓜 l E (onePlus p n ρ) 1).coeff 0) =
        (WittVector.map (truncEval (K := JetTheory.Kb p) (n := n) 𝓜 t κ v u).toRingHom (κ.gain 𝓜 l E (onePlus p n ρ) 1)).coeff 0 :=
      (WittVector.map_coeff _ _ _).symm
    rw [taylorUniv, map_mul, map_pow, e1, ← gain_map, hw, h1u, map_ev]
    congr 1
    refine DFunLike.congr_fun (ev_congr (K := JetTheory.Kb p) (dep := fun _ : Tower Φ s => n) fun i => ?_) R
    simp only [Pt.map, Pi.mul_apply, map_mul, ← AlgHom.toRingHom_eq_coe]
    rw [truncate_truncEval_towerPoint, ← tower_map 𝓜 κ (WittVector.map (p := p)
      (truncEval (K := JetTheory.Kb p) (n := n) 𝓜 t κ v u).toRingHom) (onePlus p n ρ) 1 i, hw, h1u]
  have hL : ev (JetTheory.Kb p) _ ((fun i => truncMap p S s n t (T i)) + truncPoint p S s n t) Q =
      Ideal.Quotient.mk _ (ev (JetTheory.Kb p) _ (Pt.map C T + uni p _ S) Q) := by
    have e : (fun i => truncMap p S s n t (T i)) + truncPoint p S s n t =
        Pt.map (Ideal.Quotient.mkₐ (JetTheory.Kb p) (truncIdeal p S s n t) :
          (O S fun _ : Fin s => n) →+* TruncRing p S s n t)
          (Pt.map C T + uni p _ S) := by
      rw [Pt.map_add]
      congr 1
    rw [e, ← map_ev, Ideal.Quotient.mkₐ_eq_mk]
  have hLJ : (ev (JetTheory.Kb p) _ (Pt.map C T + uni p _ S) Q).coeff J = ev (JetTheory.Kb p) _ T (D p _ J Q) := by
    classical
    rw [taylor (Pt.map C T) (uni p _ S) Q (s := insert J (cop p _ (JetTheory.Kb p) Q).support)
      (Finset.subset_insert _ _), coeff_sum, Finset.sum_eq_single J]
    · rw [ev_uni_map, map_monomial, map_one, ev_map_C, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
    · intro I _ hI
      rw [ev_uni_map, map_monomial, map_one, ev_map_C, coeff_C_mul, coeff_monomial, if_neg hI, mul_zero]
    · intro h
      exact absurd (Finset.mem_insert_self _ _) h
  have hmk : Ideal.Quotient.mk (truncIdeal p S s n t) (ev (JetTheory.Kb p) _ (Pt.map C T + uni p _ S) Q) =
      Ideal.Quotient.mk _ (C ((κ.gain 𝓜 l E v u).coeff 0 ^ p ^ (n - 1)) *
        MvPolynomial.map (towerEval (K := JetTheory.Kb p) 𝓜 n κ v u :
          (O (O (JetTheory.Kb p) fun _ : Φ => n) fun _ : Tower Φ s => n) →+* S) (taylorUniv p 𝓜 κ n l E ρ R)) := by
    rw [← hL, hform, hg0, htow, map_mul, mk_C, map_pow, mul_pow, mul_assoc]
    congr 1
    rw [← hχG]
    rfl
  have hcoeff : ev (JetTheory.Kb p) _ T (D p _ J Q) = (κ.gain 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) *
      aevalTower (ev (JetTheory.Kb p) _ v) (fun x => (κ.tower 𝓜 v u x.1.1).coeff x.1.2)
        ((taylorUniv p 𝓜 κ n l E ρ R).coeff J) := by
    have := coeff_eq_of_mk_eq hmk hJ
    rw [hLJ, coeff_C_mul, coeff_map] at this
    exact this
  have hh := (hold (WittVector p S) c' T Θ v (satisfies_map _ hc) h1 h2 h3).2.1 κ.top
  have hinv : (v κ.top).coeff 0 * (v (𝓜.inv κ.top)).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, hh, WittVector.one_coeff_zero]
  have hpow : (v κ.top ^ (n * N * t)).coeff 0 = (v κ.top).coeff 0 ^ (n * N * t) := by
    simp only [← WittVector.constantCoeff_apply, map_pow]
  have hab : ((v κ.top).coeff 0 ^ (n * N * t)) ^ p ^ (n - 1) *
      ((v (𝓜.inv κ.top)).coeff 0 ^ p ^ (n - 1)) ^ (n * (N * t)) = 1 := by
    rw [← Nat.mul_assoc, ← pow_mul, ← pow_mul, mul_comm (n * N * t) (p ^ (n - 1)), ← mul_pow, hinv, one_pow]
  rw [hcoeff, hR'ev S v u, gain_add, WittVector.mul_coeff_zero, hpow]
  linear_combination (-((κ.gain 𝓜 l E v u).coeff 0 ^ p ^ (n - 1) * aevalTower (ev (JetTheory.Kb p) _ v)
    (fun x => (κ.tower 𝓜 v u x.1.1).coeff x.1.2) ((taylorUniv p 𝓜 κ n l E ρ R).coeff J))) * hab

end AbcNumberFields.V.Taylor
