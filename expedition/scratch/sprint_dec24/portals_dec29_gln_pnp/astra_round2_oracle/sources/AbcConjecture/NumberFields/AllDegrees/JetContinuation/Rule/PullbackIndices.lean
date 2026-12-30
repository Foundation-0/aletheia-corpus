import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.Statement

open scoped BigOperators
open Filter
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations.JetTheory (FinitaryGLRing Unif NameSampleSpace FinitaryGLZModPow eA AA)

namespace NameMapExtends

variable {R : Type} [CommRing R] {A : Type} [Fintype A]

def shearMap (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  LinearMap.id + ∑ k, (f k).smulRight (a k)

theorem shearMap_apply (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) :
    shearMap a f x = x + ∑ k, f k x • a k := by
  simp [shearMap]

theorem shearMap_shearMap {a b : A → (ℕ →₀ R)} {f : A → Module.Dual R (ℕ →₀ R)} (h : ∀ j k, f j (b k) = 0)
    (x : ℕ →₀ R) : shearMap a f (shearMap b f x) = shearMap (a + b) f x := by
  simp only [shearMap_apply, map_add, map_sum, map_smul, h, zero_smul, Finset.sum_const_zero, add_zero, Pi.add_apply,
    smul_add, Finset.sum_add_distrib]
  abel

theorem shearMap_zero (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) : shearMap 0 f x = x := by
  simp [shearMap_apply]

def shear (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0) :
    (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) :=
  LinearEquiv.ofLinearMap (shearMap a f) (shearMap (-a) f)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, shearMap_shearMap (fun j k => by simp [h]), add_neg_cancel, shearMap_zero]; rfl)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, shearMap_shearMap h, neg_add_cancel, shearMap_zero]; rfl)

def shearGL (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) : FinitaryGLRing R :=
  ⟨shear a f h, hf.mono fun n hn => by simp [shear, shearMap_apply, hn]⟩

theorem shearGL_apply (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (x : ℕ →₀ R) :
    (shearGL a f h hf).1 x = x + ∑ k, f k x • a k :=
  shearMap_apply a f x

theorem shearGL_zero (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (ha : ∀ k, a k 0 = 0) (x : ℕ →₀ R) :
    (shearGL a f h hf).1 x 0 = x 0 := by
  rw [shearGL_apply]
  simp [ha]

theorem exists_fresh [DecidableEq A] (v : A → (ℕ →₀ R)) (ψ : A → Module.Dual R (ℕ →₀ R)) (c : A → ℕ)
    (hc : Function.Injective c) (hc0 : ∀ k, c k ≠ 0) (hv0 : ∀ k, v k 0 = 0)
    (hψ0 : ∀ j, ψ j (Finsupp.single 0 1) = 0) (hvc : ∀ j k, v j (c k) = 0)
    (hψc : ∀ j k, ψ j (Finsupp.single (c k) 1) = 0) (hd : ∀ j k, ψ j (v k) = if j = k then 1 else 0)
    (hfin : ∀ᶠ n in atTop, ∀ k, ψ k (Finsupp.single n 1) = 0) :
    ∃ g : FinitaryGLRing R, (∀ x, g.1 x 0 = x 0) ∧ g.1 (Finsupp.single 0 1) = Finsupp.single 0 1 ∧
      ∀ k, g.1 (Finsupp.single (c k) 1) = v k := by
  let f : A → Module.Dual R (ℕ →₀ R) := fun k => Finsupp.lapply (c k)
  have h1 : ∀ j k, f j (v k) = 0 := fun j k => by simp [f, hvc]
  have hf1 : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0 :=
    eventually_all.2 fun k => (eventually_ne_atTop (c k)).mono fun n hn => by
      simp [f, Ne.symm hn]
  have h2 : ∀ j k, ψ j ((fun k => -Finsupp.single (c k) (1 : R)) k) = 0 := fun j k => by simp [hψc]
  let E₁ := shearGL v f h1 hf1
  let E₂ := shearGL (fun k => -Finsupp.single (c k) (1 : R)) ψ h2 hfin
  have hmul : ∀ x, (E₂ * E₁).1 x = E₂.1 (E₁.1 x) := fun x => rfl
  refine ⟨E₂ * E₁, fun x => ?_, ?_, fun k => ?_⟩
  · rw [hmul, shearGL_zero _ _ _ _ (fun k => by simp [hc0 k]),
      shearGL_zero _ _ _ _ hv0]
  · rw [hmul, shearGL_apply, shearGL_apply]
    simp [f, hψ0, hc0]
  · rw [hmul, shearGL_apply, shearGL_apply]
    simp [f, Finsupp.single_apply, hc.eq_iff, hψc, hd]

theorem exists_eq_of_unif {Γ : Type} [Fintype Γ] {E : NameSampleSpace → Γ} (h : Unif E) (c : Γ) : ∃ ω, E ω = c := by
  by_contra hne
  push Not at hne
  have hs : {ω | E ω = c} = ∅ := Set.eq_empty_of_forall_notMem fun ω => hne ω
  have hpos : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨c⟩)
  have h2 := h.2 c
  simp only [AbcFoundations.JetTheory.pr, hs, MeasureTheory.measureReal_empty] at h2
  exact one_div_ne_zero hpos.ne' h2.symm

theorem nameOf_pos_le (A : Type) [Fintype A] (k : A) : 0 < nameOf A k ∧ nameOf A k ≤ Fintype.card A := by
  have := (Fintype.equivFin A k).isLt
  change 0 < (Fintype.equivFin A k : ℕ) + 1 ∧ (Fintype.equivFin A k : ℕ) + 1 ≤ Fintype.card A
  omega

theorem mem_hyp_iff {p m : ℕ} (x : AA p m) : x ∈ AbcFoundations.WittJets.hyp (1 : FinitaryGLZModPow p m) 0 ↔ x 0 = 0 := by
  have : AbcFoundations.WittJets.hyp (1 : FinitaryGLZModPow p m) 0 = Finsupp.supported _ _ ({0}ᶜ : Set ℕ) := by
    rw [Finsupp.supported_eq_span_single]
    rfl
  rw [this, Finsupp.mem_supported]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨fun h => by_contra fun h0 => h 0 h0 rfl, fun h0 l hl hl0 => hl (hl0 ▸ h0)⟩

end NameMapExtends

theorem nameMapExtends_holds : NameMapExtends := by
  intro p _ m A A' _ _ _ _ Z L _ hLZ
  classical
  have hy : ∀ j : A, ∃ y : A' → ZMod (p ^ (m + 1)),
      ∀ k, ∑ β, (L k β : ZMod (p ^ (m + 1))) * y β = if k = j then 1 else 0 := fun j => by
    obtain ⟨ω, hω⟩ := NameMapExtends.exists_eq_of_unif hLZ (fun k => if k = j then 1 else 0)
    exact ⟨fun β => Z β ω, fun k => congrFun hω k⟩
  choose y hy using hy
  let c : A → ℕ := fun k => nameOf A k + (Fintype.card A + Fintype.card A')
  have hc : Function.Injective c := fun a b h => (nameOf A).injective (by simpa [c] using h)
  have hA := NameMapExtends.nameOf_pos_le A
  have hA' := NameMapExtends.nameOf_pos_le A'
  have hcA : ∀ j k, nameOf A j ≠ c k := fun j k => by obtain ⟨-, h⟩ := hA j; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  have hcA' : ∀ β k, nameOf A' β ≠ c k := fun β k => by obtain ⟨-, h⟩ := hA' β; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  obtain ⟨S, hS0, hSe, hS⟩ := NameMapExtends.exists_fresh (R := ZMod (p ^ (m + 1)))
    (fun k => Finsupp.single (nameOf A k) 1) (fun j => Finsupp.lapply (nameOf A j)) c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => by simp [(hA k).1.ne'])
    (fun j => by simp [(hA j).1.ne]) (fun j k => by simp [hcA j k]) (fun j k => by simp [Ne.symm (hcA j k)])
    (fun j k => by simp [Finsupp.single_apply, (nameOf A).injective.eq_iff, eq_comm])
    ((eventually_gt_atTop (Fintype.card A)).mono fun n hn k => by
      obtain ⟨-, h⟩ := hA k; simp [Finsupp.single_apply]; omega)
  let v : A → (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun k => ∑ β, (L k β : ZMod (p ^ (m + 1))) • Finsupp.single (nameOf A' β) 1
  let ψ : A → Module.Dual (ZMod (p ^ (m + 1))) (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun j => ∑ β, y j β • Finsupp.lapply (nameOf A' β)
  have hv : ∀ k l, (∀ β, nameOf A' β ≠ l) → v k l = 0 := fun k l hl => by
    simp [v, hl]
  have hψ : ∀ j x, ψ j x = ∑ β, y j β * x (nameOf A' β) := fun j x => by simp [ψ]
  have hvn : ∀ k β, v k (nameOf A' β) = L k β := fun k β => by
    simp [v, Finsupp.single_apply, (nameOf A').injective.eq_iff]
  have hA'0 : ∀ β, nameOf A' β ≠ 0 := fun β => (hA' β).1.ne'
  obtain ⟨T, hT0, hTe, hT⟩ := NameMapExtends.exists_fresh v ψ c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => hv k 0 hA'0)
    (fun j => by simp [hψ, hA'0])
    (fun j k => hv j _ fun β => hcA' β k)
    (fun j k => by simp [hψ, fun β => Ne.symm (hcA' β k)])
    (fun j k => by
      rw [hψ]
      simp only [hvn, mul_comm (y j _)]
      rw [hy j k]
      by_cases h : j = k
      · subst h; simp
      · simp [h, Ne.symm h])
    ((eventually_gt_atTop (Fintype.card A')).mono fun n hn k => by
      have : ∀ β, n ≠ nameOf A' β := fun β => by obtain ⟨-, h⟩ := hA' β; omega
      simp [hψ, this])
  have hSi : ∀ k, S.1.symm (Finsupp.single (nameOf A k) 1) = Finsupp.single (c k) 1 := fun k =>
    (LinearEquiv.symm_apply_eq _).2 (hS k).symm
  have hSi0 : ∀ x, S.1.symm x 0 = x 0 := fun x => by
    conv_rhs => rw [← LinearEquiv.apply_symm_apply S.1 x]
    exact (hS0 _).symm
  have hg : ∀ x, (T * S⁻¹).1 x = T.1 (S.1.symm x) := fun x => rfl
  have hg0 : ∀ x, (T * S⁻¹).1 x 0 = x 0 := fun x => by rw [hg, hT0, hSi0]
  refine ⟨T * S⁻¹, ?_, ?_, fun k => ?_⟩
  · refine (hg _).trans ?_
    rw [(LinearEquiv.symm_apply_eq _).2 hSe.symm, hTe]
  · ext x
    simp only [AbcFoundations.WittJets.mv, Submodule.mem_map, NameMapExtends.mem_hyp_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hg0 z).trans hz
    · intro hx
      refine ⟨(T * S⁻¹).1.symm x, ?_, LinearEquiv.apply_symm_apply (T * S⁻¹).1 x⟩
      rw [← hg0, LinearEquiv.apply_symm_apply]
      exact hx
  · refine (hg _).trans ?_
    rw [hSi, hT]

end AbcNumberFields.DegreeFree.Continued
