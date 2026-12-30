module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.Fibre.ModelStatements

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Fibre
open MvPolynomial Matrix AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities
open AbcNumberFields.V.EffSharp.Adjunction (subst RelativeLift)
open AbcNumberFields.V.EffSharp (IsLocal)

namespace GenericPoint

def jacobian {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) : Matrix {l // l ∉ T} {l // l ∉ T} F :=
  Matrix.of fun i j => aeval x (pderiv (j : ι) (ρ i))

theorem sum_eq_sum_off {ι K : Type} [Fintype ι] [DecidableEq ι] [CommRing K] (T : Finset ι) (v a : ι → K)
    (hv : ∀ l ∈ T, v l = 0) : ∑ l, v l * a l = ∑ l : {l // l ∉ T}, v l * a l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T), Finset.sum_eq_zero (fun l _ => by rw [hv l l.2, zero_mul]),
    zero_add]

theorem etaleAt_iff {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) :
    EtaleAt T ρ x ↔ (∀ i ∉ T, aeval x (ρ i) = 0) ∧ (jacobian T ρ x).det ≠ 0 := by
  have key : ∀ v : ι → F, (∀ l ∈ T, v l = 0) → ∀ i : {l // l ∉ T},
      ∑ l, v l * aeval x (pderiv l (ρ i)) = (jacobian T ρ x *ᵥ fun l => v l) i := by
    intro v hv i
    rw [sum_eq_sum_off T v _ hv]
    simp only [jacobian, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine and_congr_right fun _ => ⟨fun h hdet => ?_, fun hdet v hv hrows => ?_⟩
  · obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    set v : ι → F := fun l => if hl : l ∈ T then 0 else w ⟨l, hl⟩
    have hvT : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have hvw : (fun l : {l // l ∉ T} => v l) = w := funext fun l => by simp [v, l.2]
    have hv : v = 0 := h v hvT fun i hi => by rw [key v hvT ⟨i, hi⟩, hvw, hw]; rfl
    exact hw0 (funext fun j => by simpa [v, j.2] using congrFun hv j)
  · have hw : (jacobian T ρ x *ᵥ fun l => v l) = 0 := funext fun i => by rw [← key v hv i]; exact hrows i i.2
    have hw0 : (fun l : {l // l ∉ T} => v l) = 0 := by
      by_contra hne
      exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hne, hw⟩)
    funext l
    by_cases hl : l ∈ T
    · exact hv l hl
    · exact congrFun hw0 ⟨l, hl⟩

theorem aeval_subst {π ι K : Type} [CommRing K] (p : π → K) (x : ι → K) (f : MvPolynomial (π ⊕ ι) ℤ) :
    aeval x (subst p f) = aeval (Sum.elim p x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => simp only [subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf => simp only [subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem subst_algebraMap {π ι F K : Type} [CommRing F] [CommRing K] [Algebra F K] (c : π → F)
    (f : MvPolynomial (π ⊕ ι) ℤ) : subst (algebraMap F K ∘ c) f = map (algebraMap F K) (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => simp only [subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf => simp only [subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem aeval_mem_val {F K ι : Type} [Field F] [Field K] [Algebra F K] (z : Point K F) (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (P : MvPolynomial ι F) :
    aeval x' P ∈ z.A ∧ z.val (aeval x' P) = aeval x P := by
  have hval : ∀ a : z.A, z.val a = z.φ a := fun a => by simp [Point.val]
  let ev : MvPolynomial ι F →+* z.A :=
    eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hc f).1) fun l => ⟨x' l, (hx' l).1⟩
  have h1 : z.A.subtype.comp ev = (aeval x').toRingHom := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp [ev]
  have h2 : z.φ.comp ev = (aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro f
      rw [RingHom.comp_apply, ← hval]
      simpa [ev] using (hc f).2
    · intro l
      rw [RingHom.comp_apply, ← hval]
      simpa [ev] using (hx' l).2
  have e1 : (ev P : K) = aeval x' P := DFunLike.congr_fun h1 P
  have e2 : z.φ (ev P) = aeval x P := DFunLike.congr_fun h2 P
  rw [← e1, hval, e2]
  exact ⟨(ev P).2, rfl⟩

def identity (F : Type) [Field F] : Point F F := ⟨⊤, (⊤ : Subring F).subtype⟩

theorem val_identity {F : Type} [Field F] (f : F) : (identity F).val f = f := by
  unfold Point.val
  split_ifs with h
  · rfl
  · exact (h (Subring.mem_top f)).elim

theorem closure_identity (F : Type) [Field F] : Subfield.closure ((identity F).A : Set F) = ⊤ := by
  simp [identity]

theorem etaleAt_lift {F K γ ι : Type} [Fintype ι] [DecidableEq ι] [Field F] [Field K] [Algebra F K] (z : Point K F)
    {T : Finset ι} (c : γ → F) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l)
    (hzero : ∀ i ∉ T, aeval (Sum.elim (algebraMap F K ∘ c) x') (ρ i) = 0)
    (hx : EtaleAt T (fun i => subst c (ρ i)) x) :
    EtaleAt T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' := by
  rw [etaleAt_iff] at hx ⊢
  refine ⟨fun i hi => by rw [aeval_subst]; exact hzero i hi, fun h => hx.2 ?_⟩
  let Q : Matrix {l // l ∉ T} {l // l ∉ T} (MvPolynomial ι F) :=
    Matrix.of fun i j => pderiv (j : ι) (subst c (ρ i))
  have hJ' : jacobian T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' = (aeval x').mapMatrix Q := by
    ext i j
    simp [jacobian, Q, subst_algebraMap, pderiv_map, aeval_map_algebraMap]
  have hJ : jacobian T (fun i => subst c (ρ i)) x = (aeval x).mapMatrix Q := by
    ext i j
    simp [jacobian, Q]
  rw [hJ', ← AlgHom.map_det] at h
  rw [hJ, ← AlgHom.map_det, ← (aeval_mem_val z x x' hc hx' Q.det).2, h]
  simp only [Point.val, zero_mem, dite_true]
  exact z.φ.map_zero

end GenericPoint

theorem genericPointOver : GenericPointOver := by
  intro hlift F γ ι s _ _ _ c e ρ x hx
  classical
  have hcomp : (GenericPoint.identity F).val ∘ c = c := funext fun k => GenericPoint.val_identity (c k)
  obtain ⟨K, fieldK, algebraK, x', z, hloc, hconst, hcoord, hzero, hind, -⟩ :=
    hlift F F γ ι (GenericPoint.identity F) c (Finset.univ.map e) ρ x (fun _ => Subring.mem_top _)
      (GenericPoint.closure_identity F) (by rwa [hcomp])
  have hconst' : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f := fun f => by
    simpa [GenericPoint.val_identity] using hconst f (Subring.mem_top _)
  have hetale := GenericPoint.etaleAt_lift z c ρ x x' hconst' hcoord hzero hx
  let g : Fin s → Finset.univ.map e := fun k => ⟨e k, Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
  have hind' := hind.comp g fun a b hab => e.injective (congrArg Subtype.val hab)
  have hfun : (fun t : Finset.univ.map e => x' t) ∘ g = x' ∘ e := rfl
  rw [hfun] at hind'
  exact ⟨K, fieldK, algebraK, x', z, hloc, hconst', hcoord, hetale, hind'⟩

end AbcNumberFields.Extra.Towers.Fibre
