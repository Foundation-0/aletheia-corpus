module

public import AbcConjecture.Foundations.JetTheory.Bands.FinitaryGroup

@[expose] public section

open Filter
namespace AbcFoundations.JetTheory.FrameMeans

section Plane
variable {k V X : Type*} [Field k] [AddCommGroup V] [Module k V] {P : Submodule k V} {B : V → V → X}
  (symm : ∀ u v, B u v = B v u) (scale : ∀ (c : k) u v, c ≠ 0 → B (c • u) v = B u v)
  (shear : ∀ u ∈ P, ∀ v ∈ P, LinearIndependent k ![u, v] → B (u + v) v = B u v)
include symm scale shear

theorem plane_left {u v : V} (hu : u ∈ P) (hv : v ∈ P) (h : LinearIndependent k ![u, v]) {a : k} (ha : a ≠ 0)
    (b : k) : B (a • u + b • v) v = B u v := by
  obtain rfl | hb := eq_or_ne b 0
  · rw [zero_smul, add_zero, scale a u v ha]
  have h' : LinearIndependent k ![a • u, b • v] := (LinearIndependent.pair_smul_smul_iff ha.isUnit hb.isUnit).2 h
  have := shear _ (P.smul_mem a hu) _ (P.smul_mem b hv) h'
  rwa [symm _ (b • v), scale b v _ hb, symm _ (b • v), scale b v _ hb, symm v, symm v, scale a u v ha] at this

theorem plane_of_ne {u v : V} (hu : u ∈ P) (hv : v ∈ P) (h : LinearIndependent k ![u, v]) {a b c d : k}
    (ha : a ≠ 0) (det : a * d ≠ b * c) : B (a • u + b • v) (c • u + d • v) = B u v := by
  have h' : LinearIndependent k ![v, a • u + b • v] := by
    have := LinearIndependent.pair_add_smul_add_smul_iff (a := 0) (b := 1) (c := a) (d := b) |>.2
      ⟨h, by simpa using ha.symm⟩
    simpa using this
  have e : c • u + d • v = ((a * d - b * c) / a) • v + (c / a) • (a • u + b • v) := by
    match_scalars <;> (field_simp; try ring)
  rw [← plane_left symm scale shear hu hv h ha b, symm _ v, symm, e]
  exact plane_left symm scale shear hv (P.add_mem (P.smul_mem a hu) (P.smul_mem b hv)) h'
    (div_ne_zero (sub_ne_zero.2 det) ha) _

theorem plane_eq {u v u' v' : V} (hu : u ∈ P) (hv : v ∈ P) (h : LinearIndependent k ![u, v])
    (hs : Submodule.span k {u, v} = Submodule.span k {u', v'}) : B u v = B u' v' := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 (hs.ge (Submodule.subset_span (Set.mem_insert u' _)))
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 (hs.ge (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨a', b', e₁⟩ := Submodule.mem_span_pair.1 (hs.le (Submodule.subset_span (Set.mem_insert u _)))
  obtain ⟨c', d', e₂⟩ := Submodule.mem_span_pair.1 (hs.le (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨h₁, h₂⟩ := h.eq_of_pair (s := a' * a + b' * c) (t := a' * b + b' * d) (s' := 1) (t' := 0)
    (by rw [one_smul, zero_smul, add_zero]; refine Eq.trans ?_ e₁; module)
  obtain ⟨h₃, h₄⟩ := h.eq_of_pair (s := c' * a + d' * c) (t := c' * b + d' * d) (s' := 0) (t' := 1)
    (by rw [one_smul, zero_smul, zero_add]; refine Eq.trans ?_ e₂; module)
  have det : a * d ≠ b * c := fun e => one_ne_zero (α := k) (by
    linear_combination (a' * d' - b' * c') * e - (c' * b + d' * d) * h₁ - h₄ + (c' * a + d' * c) * h₂)
  obtain rfl | ha := eq_or_ne a 0
  · have hb : b ≠ 0 := fun e => det (by simp [e])
    rw [add_comm _ (b • v), add_comm _ (d • v), symm u v,
      plane_of_ne symm scale shear hv hu (LinearIndependent.pair_symm_iff.1 h) hb det.symm]
  · rw [plane_of_ne symm scale shear hu hv h ha det]
end Plane

variable {p : ℕ} [Fact p.Prime] {u v : Vec p} {φ ψ : Form p}

structure Fr (u v : Vec p) (φ ψ : Form p) : Prop where
  fin₁ : FinForm p φ
  fin₂ : FinForm p ψ
  ne₁ : φ u ≠ 0
  ne₂ : ψ v ≠ 0
  eq₁ : φ v = 0
  eq₂ : ψ u = 0

theorem Fr.symm (h : Fr u v φ ψ) : Fr v u ψ φ := ⟨h.fin₂, h.fin₁, h.ne₂, h.ne₁, h.eq₂, h.eq₁⟩

theorem fr_e {i j : ℕ} (h : i ≠ j) : Fr (e p i) (e p j) (eStar p i) (eStar p j) :=
  ⟨finForm_eStar i, finForm_eStar j, by simp, by simp, by simp [h], by simp [h.symm]⟩

theorem fr_node {s t : OnePoint (ZMod p)} (h : s ≠ t) : Fr (vecAt s) (vecAt t) (formAt t) (formAt s) :=
  ⟨finForm_formAt t, finForm_formAt s, mt formAt_vecAt.1 h.symm, mt formAt_vecAt.1 h, formAt_vecAt.2 rfl,
    formAt_vecAt.2 rfl⟩

theorem span_shear {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (x y : V) (c : k) :
    Submodule.span k {x, y} = Submodule.span k {x + c • y, y} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) <;>
    rintro _ (rfl | rfl) <;> refine Submodule.mem_span_pair.2 ?_
  exacts [⟨1, -c, by module⟩, ⟨0, 1, by module⟩, ⟨1, c, by module⟩, ⟨0, 1, by module⟩]

theorem span_vecAt (c : ZMod p) :
    Submodule.span (ZMod p) {e p 0, e p 1} = Submodule.span (ZMod p) {vecAt c, vecAt OnePoint.infty} :=
  span_shear _ _ c

theorem span_formAt (c : ZMod p) :
    Submodule.span (ZMod p) {eStar p 0, eStar p 1} = Submodule.span (ZMod p) {formAt OnePoint.infty, formAt c} := by
  have e : formAt c = -(eStar p 1 + -c • eStar p 0) := by
    change c • eStar p 0 - eStar p 1 = _
    module
  rw [Set.pair_comm, span_shear _ _ (-c), Set.pair_comm, e, Submodule.span_insert, Submodule.span_insert,
    ← Set.neg_singleton, Submodule.span_neg]
  rfl

theorem Fr.exists_g (h : Fr u v φ ψ) (h₁ : φ u = 1) (h₂ : ψ v = 1) : ∃ g : FinitaryGL p, g.1 (e p 0) = u ∧
    g.1 (e p 1) = v ∧ coact g (eStar p 0) = φ ∧ coact g (eStar p 1) = ψ := by
  obtain ⟨g, hg⟩ := FinitaryGL.exists_frame ![u, v] ![φ, ψ] (Fin.forall_fin_two.2 ⟨h.fin₁, h.fin₂⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h.eq₁, h.eq₂])
  exact ⟨g, (hg 0).1, (hg 1).1, (hg 0).2, (hg 1).2⟩

theorem exists_fr_of_vecs (h : LinearIndependent (ZMod p) ![u, v]) : ∃ φ ψ, Fr u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨φ, fin, dual⟩ := exists_dual_forms _ h
  have h₁ : φ 0 u = 1 := dual 0 0
  have h₂ : φ 1 v = 1 := dual 1 1
  exact ⟨φ 0, φ 1, ⟨fin 0, fin 1, h₁ ▸ one_ne_zero, h₂ ▸ one_ne_zero, dual 0 1, dual 1 0⟩, h₁, h₂⟩

theorem exists_fr_of_forms (hφ : FinForm p φ) (hψ : FinForm p ψ) (h : LinearIndependent (ZMod p) ![φ, ψ]) :
    ∃ u v, Fr u v φ ψ ∧ φ u = 1 ∧ ψ v = 1 := by
  obtain ⟨v, dual⟩ := exists_dual_vecs _ h
  have h₁ : φ (v 0) = 1 := dual 0 0
  have h₂ : ψ (v 1) = 1 := dual 1 1
  exact ⟨v 0, v 1, ⟨hφ, hψ, h₁ ▸ one_ne_zero, h₂ ▸ one_ne_zero, dual 0 1, dual 1 0⟩, h₁, h₂⟩

theorem indep_of_map {k V : Type*} [Field k] [AddCommGroup V] [Module k V] (l : V →ₗ[k] k) {x y : V}
    (hx : l x ≠ 0) (hy : y ≠ 0) (h : l y = 0) : LinearIndependent k ![x, y] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have hs : s = 0 := by simpa [h, hx] using congrArg l e
  exact ⟨hs, by simpa [hs, hy] using e⟩

theorem Fr.indep (h : Fr u v φ ψ) : LinearIndependent (ZMod p) ![u, v] :=
  indep_of_map φ h.ne₁ (fun e => h.ne₂ (by simp [e])) h.eq₁

theorem Fr.indep' (h : Fr u v φ ψ) : LinearIndependent (ZMod p) ![φ, ψ] :=
  indep_of_map (LinearMap.applyₗ u) h.ne₁ h.fin₂.1 h.eq₂

theorem exists_fr_of_vec (hφ : FinForm p φ) (hu : φ u ≠ 0) (hv : v ≠ 0) (h : φ v = 0) : ∃ ψ, Fr u v φ ψ := by
  obtain ⟨_, ψ, fr, -⟩ := exists_fr_of_vecs (indep_of_map φ hu hv h)
  exact ⟨ψ, hφ, fr.fin₂, hu, fr.ne₂, h, fr.eq₂⟩

theorem exists_fr_of_form (hφ : FinForm p φ) (hu : φ u ≠ 0) (hψ : FinForm p ψ) (h : ψ u = 0) :
    ∃ v, Fr u v φ ψ := by
  obtain ⟨_, v, fr, -⟩ := exists_fr_of_forms hφ hψ (indep_of_map (LinearMap.applyₗ u) hu hψ.1 h)
  exact ⟨v, hφ, hψ, hu, fr.ne₂, fr.eq₁, h⟩

theorem exists_fr_of_pair (hφ : FinForm p φ) (hu : φ u ≠ 0) : ∃ v ψ, Fr u v φ ψ := by
  obtain ⟨n, hn⟩ := hφ.2.exists
  exact ⟨e p n, exists_fr_of_vec hφ hu (e_ne_zero n) hn⟩

theorem exists_vec_ne (hφ : FinForm p φ) : ∃ u, φ u ≠ 0 := DFunLike.ne_iff.1 hφ.1

theorem exists_fr_of_ne (hu : u ≠ 0) : ∃ v φ ψ, Fr u v φ ψ := by
  obtain ⟨n, hn⟩ := DFunLike.ne_iff.1 hu
  obtain ⟨v, ψ, h⟩ := exists_fr_of_pair (u := u) (finForm_eStar n) hn
  exact ⟨v, _, ψ, h⟩

theorem exists_fr_of_fin (hφ : FinForm p φ) : ∃ u v ψ, Fr u v φ ψ :=
  (exists_vec_ne hφ).imp fun _ hu => exists_fr_of_pair hφ hu

theorem exists_fr_of_zero (hφ : FinForm p φ) (hv : v ≠ 0) (h : φ v = 0) : ∃ u ψ, Fr u v φ ψ :=
  (exists_vec_ne hφ).imp fun _ hu => exists_fr_of_vec hφ hu hv h

def finForms (p : ℕ) [Fact p.Prime] : Submodule (ZMod p) (Form p) where
  carrier := {φ | ∀ᶠ n in atTop, φ (e p n) = 0}
  add_mem' hφ hψ := (hφ.and hψ).mono fun n h => by rw [LinearMap.add_apply, h.1, h.2, add_zero]
  zero_mem' := .of_forall fun _ => rfl
  smul_mem' c _ hφ := hφ.mono fun n h => by rw [LinearMap.smul_apply, h, smul_zero]

theorem exists_far {χ : Form p} (hχ : χ = 0 ∨ FinForm p χ) (hψ : FinForm p ψ) (h : ψ v ≠ 0) :
    ∃ N, ∀ n ≥ N, χ (e p n) = 0 ∧ ∃ ψ', FinForm p ψ' ∧ ψ' v ≠ 0 ∧ ψ' (e p n) ≠ 0 := by
  have h₁ : ∀ᶠ n in atTop, χ (e p n) = 0 := hχ.elim (fun e => e ▸ .of_forall fun _ => rfl) And.right
  have h₂ : ∀ᶠ n in atTop, v n = 0 := by
    simpa only [Nat.cofinite_eq_atTop, Finsupp.mem_support_iff, not_not, Finset.mem_coe] using
      v.support.finite_toSet.eventually_cofinite_notMem
  refine eventually_atTop.1 ?_
  filter_upwards [h₁, h₂, hψ.2] with n hn hv hψn
  have ne : (ψ + eStar p n) v ≠ 0 := by rwa [LinearMap.add_apply, eStar, Finsupp.lapply_apply, hv, add_zero]
  exact ⟨hn, ψ + eStar p n, ⟨fun e => ne (by simp [e]), (finForms p).add_mem hψ.2 (finForm_eStar n).2⟩, ne,
    by simp [hψn]⟩

end AbcFoundations.JetTheory.FrameMeans
