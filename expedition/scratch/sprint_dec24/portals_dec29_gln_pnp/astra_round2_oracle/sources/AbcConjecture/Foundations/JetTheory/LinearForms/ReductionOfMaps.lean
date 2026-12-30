module

public import Mathlib

@[expose] public section

open Filter Finsupp
open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LinearForms

section Reduction
variable {R K : Type} [CommRing R] [CommRing K] (φ : R →+* K)

def bar (a : ℕ →₀ R) : ℕ →₀ K := a.mapRange φ φ.map_zero
def reduceEnd (f : Module.End R (ℕ →₀ R)) : Module.End K (ℕ →₀ K) :=
  linearCombination K fun l => bar φ (f (single l 1))

theorem bar_add (a b : ℕ →₀ R) : bar φ (a + b) = bar φ a + bar φ b := by ext; simp [bar]
theorem bar_smul (c : R) (a : ℕ →₀ R) : bar φ (c • a) = φ c • bar φ a := by ext; simp [bar]
theorem bar_single (l : ℕ) (c : R) : bar φ (single l c) = single l (φ c) := mapRange_single
theorem reduceEnd_single (f : Module.End R (ℕ →₀ R)) (l : ℕ) : reduceEnd φ f (single l 1) = bar φ (f (single l 1)) := by
  simp [reduceEnd]
theorem reduceEnd_bar (f : Module.End R (ℕ →₀ R)) (a : ℕ →₀ R) : reduceEnd φ f (bar φ a) = bar φ (f a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [bar]
  | add a b ha hb => rw [bar_add, map_add, ha, hb, map_add, bar_add]
  | single l c =>
    rw [bar_single, ← smul_single_one, map_smul, reduceEnd_single, ← smul_single_one l c, map_smul, bar_smul]
theorem reduceEnd_one : reduceEnd φ 1 = 1 := by
  ext l : 2
  simp [reduceEnd_single, bar_single]
theorem reduceEnd_mul (f f' : Module.End R (ℕ →₀ R)) : reduceEnd φ (f * f') = reduceEnd φ f * reduceEnd φ f' := by
  ext l : 2
  simp [reduceEnd_single, reduceEnd_bar]
theorem reduceEnd_comp_eq_id {f f' : Module.End R (ℕ →₀ R)} (h : f ∘ₗ f' = LinearMap.id) :
    reduceEnd φ f ∘ₗ reduceEnd φ f' = LinearMap.id :=
  (reduceEnd_mul φ f f').symm.trans ((congrArg (reduceEnd φ) h).trans (reduceEnd_one φ))
def reduceLinearEquiv (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K) :=
  LinearEquiv.ofLinearMap (reduceEnd φ g.toLinearMap) (reduceEnd φ g.symm.toLinearMap)
    (reduceEnd_comp_eq_id φ g.comp_symm) (reduceEnd_comp_eq_id φ g.symm_comp)
theorem reduceLinearEquiv_apply (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) (a : ℕ →₀ K) : reduceLinearEquiv φ g a = reduceEnd φ g.toLinearMap a := rfl

structure Thick where
  sec : K → R
  sec_zero : sec 0 = 0
  sec_one : sec 1 = 1
  map_sec : ∀ c, φ (sec c) = c
  π : R
  nil : IsNilpotent π
  dvd : ∀ x, φ x = 0 → π ∣ x

variable {φ} (T : Thick φ)
def Thick.lift (a : ℕ →₀ K) : ℕ →₀ R := a.mapRange T.sec T.sec_zero
theorem Thick.bar_lift (a : ℕ →₀ K) : bar φ (T.lift a) = a := by ext; simp [bar, Thick.lift, T.map_sec]
theorem Thick.lift_single (l : ℕ) : T.lift (single l 1) = single l 1 := by simp [Thick.lift, T.sec_one]
theorem Thick.support_lift (a : ℕ →₀ K) : (T.lift a).support ⊆ a.support := support_mapRange

theorem Thick.exists_smul {a : ℕ →₀ R} (h : bar φ a = 0) : ∃ b, a = T.π • b := by
  have dvd : ∀ l, ∃ c, a l = T.π * c := fun l => T.dvd _ (by simpa [bar] using DFunLike.congr_fun h l)
  choose c hc using dvd
  classical
  refine ⟨onFinset a.support (fun l => if l ∈ a.support then c l else 0) fun l hl => by_contra fun h =>
    hl (ite_eq_right h), Finsupp.ext fun l => ?_⟩
  rw [Finsupp.smul_apply, onFinset_apply]
  split_ifs with hl
  · exact hc l
  · rw [smul_zero, notMem_support_iff.1 hl]

include T in
theorem Thick.isUnit_of_one {f : Module.End R (ℕ →₀ R)} (h : reduceEnd φ f = 1) : IsUnit f := by
  have step : ∀ a, ∃ b, (f - 1) a = T.π • b := fun a => T.exists_smul <| by
    have := reduceEnd_bar φ f a
    rw [h] at this
    ext l
    simpa [bar, sub_eq_zero] using (DFunLike.congr_fun this l).symm
  have pow : ∀ k a, ∃ b, ((f - 1) ^ k) a = T.π ^ k • b := fun k a => by
    induction k with
    | zero => exact ⟨a, by simp⟩
    | succ k ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨c, hc⟩ := step b
      exact ⟨c, by rw [pow_succ', Module.End.mul_apply, hb, map_smul, hc, smul_smul, pow_succ]⟩
  obtain ⟨k, hk⟩ := T.nil
  have nil : IsNilpotent (f - 1) := ⟨k, LinearMap.ext fun a => by
    obtain ⟨b, hb⟩ := pow k a
    rw [hb, hk, zero_smul, LinearMap.zero_apply]⟩
  simpa using nil.isUnit_add_one

include T in
theorem Thick.exists_equiv (h : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K)) (v : ℕ → ℕ →₀ R) (hv : ∀ l, bar φ (v l) = h (single l 1)) :
    ∃ g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R), reduceLinearEquiv φ g = h ∧ ∀ l, g (single l 1) = v l := by
  let f : Module.End R (ℕ →₀ R) := linearCombination R v
  let f' : Module.End R (ℕ →₀ R) := linearCombination R fun l => T.lift (h.symm (single l 1))
  have hf : reduceEnd φ f = h.toLinearMap := by
    ext l : 2
    simp [reduceEnd_single, f, hv]
  have hf' : reduceEnd φ f' = h.symm.toLinearMap := by
    ext l : 2
    simp [reduceEnd_single, f', T.bar_lift]
  have right : IsUnit (f * f') := T.isUnit_of_one (by rw [reduceEnd_mul, hf, hf']; ext; simp)
  have left : IsUnit (f' * f) := T.isUnit_of_one (by rw [reduceEnd_mul, hf, hf']; ext; simp)
  rw [Module.End.isUnit_iff] at right left
  have bij : Function.Bijective f := ⟨.of_comp (f := f') left.1, .of_comp (g := f') right.2⟩
  refine ⟨LinearEquiv.ofBijective f bij, LinearEquiv.toLinearMap_injective hf, fun l => by simp [f]⟩
end Reduction

theorem exists_frame_field {K σ : Type} [Field K] [Finite σ] (a : σ → ℕ →₀ K) (h : LinearIndependent K a)
    (i : σ ↪ ℕ) : ∃ g : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K), (∀ᶠ n in atTop, g (single n 1) = single n 1) ∧
      ∀ l, g (single (i l) 1) = a l := by
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, ∀ l, (a l).support ⊆ s ∧ i l ∈ s := by
    cases nonempty_fintype σ
    refine ⟨Finset.univ.biUnion fun l => insert (i l) (a l).support, fun l => ⟨fun k hk => ?_, ?_⟩⟩
    · exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, Finset.mem_insert_of_mem hk⟩
    · exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, Finset.mem_insert_self _ _⟩
  let V := supported K K (s : Set ℕ)
  let C := supported K K (s : Set ℕ)ᶜ
  have compl : IsCompl V C := ⟨disjoint_supported_supported disjoint_compl_right, by
    rw [codisjoint_iff, ← supported_union, Set.union_compl_self, supported_univ]⟩
  let v : σ → V := fun l => ⟨single (i l) 1, single_mem_supported K 1 (hs l).2⟩
  let w : σ → V := fun l => ⟨a l, (hs l).1⟩
  have hv : LinearIndependent K v :=
    .of_comp V.subtype ((linearIndependent_single_one K ℕ).comp i i.injective)
  have hw : LinearIndependent K w := .of_comp V.subtype h
  have : FiniteDimensional K (Submodule.span K (Set.range v)) := .span_of_finite _ (Set.finite_range v)
  obtain ⟨g₀, hg₀⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((Module.Basis.span hv).equiv (Module.Basis.span hw) (Equiv.refl σ))
  have move : ∀ l, g₀ (v l) = w l := fun l => by
    have := hg₀ (Module.Basis.span hv l)
    rw [Module.Basis.equiv_apply, Module.Basis.span_apply, Module.Basis.span_apply] at this
    exact this.symm
  let E := V.prodEquivOfIsCompl C compl
  refine ⟨E.symm ≪≫ₗ g₀.prodCongr (.refl K C) ≪≫ₗ E, ?_, fun l => ?_⟩
  · filter_upwards [s.eventually_cofinite_notMem.filter_mono Nat.cofinite_eq_atTop.ge] with n hn
    have := Submodule.prodEquivOfIsCompl_symm_apply_right V C compl ⟨single n 1, single_mem_supported K 1 hn⟩
    simp only [LinearEquiv.trans_apply, E]
    rw [this]
    simp
  · have := Submodule.prodEquivOfIsCompl_symm_apply_left V C compl (v l)
    simp only [LinearEquiv.trans_apply, E]
    rw [this]
    simp [move, w]

end AbcFoundations.JetTheory.LinearForms
