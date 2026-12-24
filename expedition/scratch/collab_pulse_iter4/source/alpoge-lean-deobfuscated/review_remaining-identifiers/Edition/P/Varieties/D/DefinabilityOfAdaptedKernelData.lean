/- Reading edition
Shows that adapted-kernel data built from symmetric determinant products and partial
derivative conditions is uniformly definable across parametrized families of polynomial
systems.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Hypersurfaces.D.DefinabilityApiReexports

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.E
open MvPolynomial Complexes.FirstOrder3 Complexes.IndexedDefinability SmoothHypersurfaces2.Vojta SmoothHypersurfaces2.Vojta.DefinabilityApi
namespace TangentPluckerForms
abbrev PluckerIndex (N p a : ℕ) : Type := Fin N × (Fin a → Fin p → Fin N)
section
variable {N p a : ℕ} {J : Type} (e : ℕ) (G : J → Poly2 N ℂ) (q : PluckerIndex N p a → Poly2 N ℂ) (x : Fin N → ℂ) (w : Fin p × Fin N → ℂ)
def pluckerPairing (u u' : PluckerIndex N p a) : ℂ := x u'.1 ^ e * (∏ t, (Matrix.of fun i j => w (i, u'.2 t j)).det) * eval x (q u)
def PluckerSymmetry : Prop := (∀ v : Fin p × J, ∑ m, eval x (pderiv m (G v.2)) * w (v.1, m) = 0) → ∀ v : PluckerIndex N p a × PluckerIndex N p a, pluckerPairing e q x w v.1 v.2 = pluckerPairing e q x w v.2 v.1
def PluckerPointCondition : Prop := CoordinateFamily G x → (¬ ∀ u, eval x (q u) = 0) ∧ ∀ w, PluckerSymmetry e G q x w
def IsHomogeneousPluckerSystem (D : ℕ) : Prop := (∀ u, (q u).IsHomogeneous D) ∧ ∀ x, PluckerPointCondition e G q x
end
theorem hasTangentPluckerForms_iff {N : ℕ} {J : Type} (n a b e : ℕ) (G : J → Poly2 N ℂ) : HasTangentPluckerForms n a b e G ↔
    ∃ q : PluckerIndex N (n + 1) a → Poly2 N ℂ, (∀ u, (q u).totalDegree ≤ e + a * (n + 1) + b) ∧ IsHomogeneousPluckerSystem e G q (e + a * (n + 1) + b) :=
  ⟨fun ⟨γ, h1, h2⟩ => ⟨fun u => γ u.1 u.2, fun _ => (h1 _ _).totalDegree_le, fun _ => h1 _ _, fun x p => ⟨fun z => (h2 x p).1.elim fun l ⟨S, s⟩ => s (z (l, S)),
    fun w t v => (h2 x p).2 (fun i m => w (i, m)) (fun i j => t (i, j)) v.1.1 v.2.1 v.1.2 v.2.2⟩⟩,
  fun ⟨q, _, h1, h2⟩ => ⟨fun l S => q (l, S), fun _ _ => h1 _, fun x p => ⟨(not_forall.1 (h2 x p).1).elim fun u s => ⟨u.1, u.2, s⟩,
    fun w t l l' S S' => (h2 x p).2 (fun u => w u.1 u.2) (fun u => t u.1 u.2) ((l, S), (l', S'))⟩⟩⟩
structure PluckerData (Γ : EncodedContext) {J : Γ.α → Type} [∀ z, NatCoded (J z)] {N p a : Γ.α → ℕ} (e : Γ.α → ℕ) (G : ∀ z, J z → Poly2 (N z) ℂ) (q : ∀ z, PluckerIndex (N z) (p z) (a z) → Poly2 (N z) ℂ) : Prop where
  t : IsPrimrecBoundedIndex Γ J
  N : bigN Γ N
  p : bigN Γ p
  a : bigN Γ a
  e : bigN Γ e
  G : HasScaledHomogeneousFamily Γ G
  q : HasScaledHomogeneousFamily Γ q
variable (K : GaloisBasis) (M : FormulaClosureProperties) {Γ Δ : EncodedContext} {σ : Δ.α → Γ.α} {J : Γ.α → Type} [∀ z, NatCoded (J z)] {N p a e : Γ.α → ℕ} {G : ∀ z, J z → Poly2 (N z) ℂ}
  {q : ∀ z, PluckerIndex (N z) (p z) (a z) → Poly2 (N z) ℂ} {x : ∀ z, Fin (N z) → ℂ} {w : ∀ z, Fin (p z) × Fin (N z) → ℂ}
include K
theorem polyFamily_eval_index_of_mor (m : HomogeneousSelfMap Γ Δ σ) (h : HasScaledHomogeneousFamily Γ G) {j : ∀ b, J (σ b)} (hj : Datum2 Δ j) : IsDefinablePolynomialFamily Δ fun b => G (σ b) (j b) := (isPolynomial_pullback K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
theorem polyFamily_restrict_of_mor (m : HomogeneousSelfMap Γ Δ σ) (h : HasScaledHomogeneousFamily Γ G) : HasScaledHomogeneousFamily Δ fun b => G (σ b) := (polyFamily_eval_index_of_mor K (morphism_comp K m (index_projection_morphism K Δ fun b => J (σ b))) h (isIndex_snd K Δ fun b => J (σ b)) :)
theorem polyFamily_eval_index (h : HasScaledHomogeneousFamily Γ G) {j : ∀ b, J b} (hj : Datum2 Γ j) : IsDefinablePolynomialFamily Γ fun b => G b (j b) := (polyFamily_eval_index_of_mor K (K.mor Γ J).1 h hj :)
theorem boxIndex_finiteType (hN : bigN Γ N) (hp : bigN Γ p) (ha : bigN Γ a) : IsPrimrecBoundedIndex Γ fun z => PluckerIndex (N z) (p z) (a z) := lift6 K (sort_fin2 K hN) (isType_fin_arrow K (isType_fin_arrow K (sort_fin2 K hN) hp) ha)
theorem PluckerData.pluckerData_comp (h : PluckerData Γ e G q) (m : HomogeneousSelfMap Γ Δ σ) : PluckerData Δ (fun b => e (σ b)) (fun b => G (σ b)) fun b => q (σ b) :=
  ⟨hOrth3 K m h.t, is_nat_comp K m h.N, is_nat_comp K m h.p, is_nat_comp K m h.a, is_nat_comp K m h.e, (polyFamily_restrict_of_mor K m h.G :), (polyFamily_restrict_of_mor K m h.q :)⟩
theorem isFormula_jacobian_kernel (h : PluckerData Γ e G q) (hx : Vec2 Γ x) (hw : Vec2 Γ w) {v : ∀ z, Fin (p z) × J z} (hWitness : Datum2 Γ v) : IsFormula Γ fun z => ∑ m, eval (x z) (pderiv m (G z (v z).2)) * w z ((v z).1, m) = 0 := by
  have g : IsDefinablePolynomialFamily Γ fun z => G z (v z).2 := polyFamily_eval_index K h.G (isIndex_prod_components K hWitness).2
  have r : Vec2 Γ fun z m => w z ((v z).1, m) := is_vector_fixed_row K hw (isIndex_prod_components K hWitness).1
  have s : Vec2 Γ fun z m => eval (x z) (pderiv m (G z (v z).2)) := isVector_of_coords K fun _ _ m _ hi => by
    have y := sort_fin2 K (is_nat_comp K m h.N)
    have g' := isPolynomial_pullback K m g
    have x' := isVector_pullback K m hx
    have d := isPolynomial_pderiv K y g' hi
    exact (definable_eval K y d x' :)
  exact eq K (K.termClosure_of_core.2.2.2 Γ _ (sort_fin2 K h.N) (fun z m => eval (x z) (pderiv m (G z (v z).2)) * w z ((v z).1, m)) (segmentProfile K s r)).1 (definable_zero2 K Γ)
include M
theorem admissible_minor_det (hp : bigN Γ p) (hw : Vec2 Γ w) {S : ∀ z, Fin (p z) → Fin (N z)} (hS : Datum2 Γ S) : AdmissibleSubspaceSequence Γ fun z => (Matrix.of fun i j => w z (i, S z j)).det :=
  M.2.2.2 Γ p (fun z u => w z (u.1, S z u.2)) hp (isVector_of_coords K fun _ _ m _ hu => (definable_comp_apply2 K m hw (hCofWeight K (isIndex_prod_components K hu).1 (isIndex_fin_apply K (hSizeBound17 K m hS) (isIndex_prod_components K hu).2)) :))
theorem sd (h : PluckerData Γ e G q) (hx : Vec2 Γ x) (hw : Vec2 Γ w) {u u' : ∀ z, PluckerIndex (N z) (p z) (a z)} (hu : Datum2 Γ u) (hu' : Datum2 Γ u') : AdmissibleSubspaceSequence Γ fun z => pluckerPairing (e z) (q z) (x z) (w z) (u z) (u' z) := by
  have r : Datum2 Γ fun z => (u' z).2 := (isIndex_prod_components K hu').2
  have s : Vec2 Γ fun z t => (Matrix.of fun i j => w z (i, (u' z).2 t j)).det := isVector_of_coords K fun _ _ m _ ht => (admissible_minor_det K M (is_nat_comp K m h.p) (isVector_pullback K m hw) (isIndex_fin_apply K (hSizeBound17 K m r) ht) :)
  exact segmentProfile K (segmentProfile K (scale2 K (definable_apply K hx (isIndex_prod_components K hu').1) h.e) (K.termClosure_of_core.2.2.2 Γ _ (sort_fin2 K h.a) _ s).2.1) (definable_eval K (sort_fin2 K h.N) (polyFamily_eval_index K h.q hu) hx)
variable [∀ z, Fintype (J z)]
theorem isFormula_pluckerSymmetry (h : PluckerData Γ e G q) (hx : Vec2 Γ x) (hw : Vec2 Γ w) : IsFormula Γ fun z => PluckerSymmetry (e z) (G z) (q z) (x z) (w z) := by
  have y := boxIndex_finiteType K h.N h.p h.a
  have s : IsFormula Γ fun z => ∀ v : Fin (p z) × J z, ∑ m, eval (x z) (pderiv m (G z v.2)) * w z (v.1, m) = 0 :=
    hActive K (lift6 K (sort_fin2 K h.p) h.t) fun _ _ m _ hWitness => (isFormula_jacobian_kernel K (h.pluckerData_comp K m) (isVector_pullback K m hx) (isVector_pullback K m hw) hWitness :)
  have r : IsFormula Γ fun z => ∀ v : PluckerIndex (N z) (p z) (a z) × PluckerIndex (N z) (p z) (a z), pluckerPairing (e z) (q z) (x z) (w z) v.1 v.2 = pluckerPairing (e z) (q z) (x z) (w z) v.2 v.1 :=
    hActive K (lift6 K y y) fun _ _ m _ hWitness => (eq K (sd K M (h.pluckerData_comp K m) (isVector_pullback K m hx) (isVector_pullback K m hw) (isIndex_prod_components K hWitness).1 (isIndex_prod_components K hWitness).2)
      (sd K M (h.pluckerData_comp K m) (isVector_pullback K m hx) (isVector_pullback K m hw) (isIndex_prod_components K hWitness).2 (isIndex_prod_components K hWitness).1) :)
  exact isFormula_imp K s r
theorem isFormula_pluckerPointCondition (pf : PolynomialClosureLaws) (h : PluckerData Γ e G q) (hx : Vec2 Γ x) : IsFormula Γ fun z => PluckerPointCondition (e z) (G z) (q z) (x z) := by
  have s : IsFormula Γ fun z => ∀ u, eval (x z) (q z u) = 0 :=
    hActive K (boxIndex_finiteType K h.N h.p h.a) fun Δ _ m _ hu => (eq K (definable_eval K (sort_fin2 K (is_nat_comp K m h.N)) (polyFamily_eval_index_of_mor K m h.q hu) (isVector_pullback K m hx)) (definable_zero2 K Δ) :)
  have r : IsFormula Γ fun z => ∀ w, PluckerSymmetry (e z) (G z) (q z) (x z) w := is_formula_forall_vector K (lift6 K (sort_fin2 K h.p) (sort_fin2 K h.N)) fun _ _ m _ hw => (isFormula_pluckerSymmetry K M (h.pluckerData_comp K m) (isVector_pullback K m hx) hw :)
  have c : IsFormula Γ fun z => CoordinateFamily (G z) (x z) := mem_hom_iff_intertwines K (sort_fin2 K h.N) (S := fun z => {x | CoordinateFamily (G z) x}) (pf.2 Γ J h.t N G h.N h.G).1 hx
  exact isFormula_imp K c (isFormula_and2 K (isFormula_not2 K s) r)
theorem isFormula_pluckerSystem (hLocalData12 : CoefficientLaws) (pf : PolynomialClosureLaws) (h : PluckerData Γ e G q) {D : Γ.α → ℕ} (hD : bigN Γ D) : IsFormula Γ fun z => IsHomogeneousPluckerSystem (e z) (G z) (q z) (D z) := by
  have s : IsFormula Γ fun z => ∀ u, (q z u).IsHomogeneous (D z) := hActive K (boxIndex_finiteType K h.N h.p h.a) fun Δ _ m _ hu =>
    have k := hLocalData12.1 Δ _ (sort_fin2 K (is_nat_comp K m h.N))
    ((k.2 _ _ _ (k.1 (fun _ _ => 0) (definable_zero2 K _)) (polyFamily_eval_index_of_mor K m h.q hu) (is_nat_comp K m hD)).2.2.1 :)
  have r : IsFormula Γ fun z => ∀ x, PluckerPointCondition (e z) (G z) (q z) x := is_formula_forall_vector K (sort_fin2 K h.N) fun _ _ m _ hx => (isFormula_pluckerPointCondition K M pf (h.pluckerData_comp K m) hx :)
  exact isFormula_and2 K s r
end TangentPluckerForms
open TangentPluckerForms in
theorem adapted_kernel_definable : DefinabilityToolkit → CoefficientLaws → PolynomialClosureLaws → AdaptedKernelDefinable := fun f hLocalData12 pf Γ J _ _ t N G hN hG n a b e hn ha hb he => by
  have K := f.toGaloisBasis
  have hp : bigN Γ fun z => n z + 1 := isNat_add2 K hn (constants6 1)
  have hD : bigN Γ fun z => e z + a z * (n z + 1) + b z := isNat_add2 K (isNat_add2 K he (isNat_mul2 K ha hp)) hb
  exact isFormula_congr (hLocalData12.2.2 Γ _ (boxIndex_finiteType K hN hp ha) N _ (fun z q => IsHomogeneousPluckerSystem (e z) (G z) q (e z + a z * (n z + 1) + b z)) hN hD fun _ _ q m hq =>
    (isFormula_pluckerSystem K f.more hLocalData12 pf ⟨hOrth3 K m t, is_nat_comp K m hN, is_nat_comp K m hp, is_nat_comp K m ha, is_nat_comp K m he, (polyFamily_restrict_of_mor K m hG :), hq⟩ (is_nat_comp K m hD) :)) fun z => hasTangentPluckerForms_iff _ _ _ _ _
end ProjectiveVarieties2.E
