/- Reading edition
Encodes pairs of finite coordinate vectors by natural numbers and proves computability of
digit extraction, list operations, lifted congruence tests, and symplectic pairings.
-/

import P.Periods.T.ThetaCertificateSearchCriteria
import P.AdditionalResults.D.DecidableGaloisConjugacyOfLists

namespace PeriodLatticeRealization.ComputableFormRepresentationBound

open Transcendence.K Matrix AbelianVarietyGalois Computable2.tailComplementSum

def torsionIndexEquiv (g r : ℕ) : LayeredIndex (Fin g) r ≃ Fin (r ^ g * r ^ g) :=
  (finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv

def digit3 (r c i : ℕ) : ℕ := c / r ^ i % r

def lift (g r c : ℕ) : (Fin g → ℤ) × (Fin g → ℤ) := (fun i => digit3 r (c / r ^ g) i, fun i => digit3 r (c % r ^ g) i)

theorem digit_fin_function_equiv {d m : ℕ} (μ : Fin d → Fin m) (j : Fin d) : digit3 m (finFunctionFinEquiv μ) j = μ j := by
  rw [digit3, ← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply]

theorem up_eq_lift2 {g r : ℕ} (b : LayeredIndex (Fin g) r) : PiIExponential.up b = lift g r (torsionIndexEquiv g r b) := by
  have := finProdFinEquiv.symm_apply_apply (finFunctionFinEquiv b.1, finFunctionFinEquiv b.2)
  have u : (torsionIndexEquiv g r b : ℕ) / r ^ g = finFunctionFinEquiv b.1 := congrArg (·.1.1) this
  have v : (torsionIndexEquiv g r b : ℕ) % r ^ g = finFunctionFinEquiv b.2 := congrArg (·.2.1) this
  simp only [lift, u, v, digit_fin_function_equiv, PiIExponential.up]

variable {ι A : Type} {t : ℕ} (e : ι ≃ Fin t)

theorem forall_equiv_iff_forall_range {p : ℕ → Prop} : (∀ b, p (e b)) ↔ ∀ c ∈ List.range t, p c :=
  (e.surjective.forall (p := fun c => p c)).symm.trans (by simp [Fin.forall_iff])

theorem exists_equiv_iff_exists_range {p : ℕ → Prop} : (∃ b, p (e b)) ↔ ∃ c ∈ List.range t, p c :=
  (e.surjective.exists (p := fun c => p c)).symm.trans (by simp [Fin.exists_iff])

theorem getD_map_range (f : ℕ → A) (d : A) (c : Fin t) : ((List.range t).map f).getD c d = f c := by simp

theorem exists_list_realizing {B : Type} {l : List A} {ρ : A → B} {w : ι → B} (d : A) (h : ∀ b, ∃ a ∈ l, ρ a = w b) :
    ∃ u ∈ Computable2.ComputableAlg.listsOfLength l t, (fun b => ρ (u.getD (e b) d)) = w := by
  choose f m o using h
  exact ⟨List.ofFn fun c => f (e.symm c),
    Computable2.ComputableAlg.mem_listsOfLength_iff.2 ⟨List.length_ofFn, List.forall_mem_ofFn_iff.2 fun _ => m _⟩, funext fun b => by simp [o]⟩

noncomputable def realize2 (w : List AlgNumbers) (b : ι) : AlgNumbers := w.getD (e b) 0

theorem mem_span_comp_iff {v : Fin t → AlgNumbers} {S : Set (List AlgNumbers)} :
    v ∘ e ∈ Submodule.span AlgNumbers (realize2 e '' S) ↔ v ∈ Submodule.span AlgNumbers (listCoordinate t '' S) := by
  rw [← Submodule.apply_mem_span_image_iff_mem_span (f := (LinearEquiv.funCongrLeft AlgNumbers AlgNumbers e).toLinearMap)
    (LinearEquiv.injective _), Set.image_image]
  rfl

theorem orthogonal_eq_span_reindex_iff [Fintype ι] {L : List (List AlgNumbers)} {S : Set (List AlgNumbers)} :
    (∀ v, (∀ r ∈ L, v ⬝ᵥ realize2 e r = 0) ↔ v ∈ Submodule.span AlgNumbers (realize2 e '' S)) ↔
      ∀ v, (∀ r ∈ L, v ⬝ᵥ listCoordinate t r = 0) ↔ v ∈ Submodule.span AlgNumbers (listCoordinate t '' S) :=
  (e.injective.surjective_comp_right).forall.trans (forall_congr' fun v => iff_congr
    (forall₂_congr fun r _ => Eq.congr_left (comp_equiv_dotProduct_comp_equiv v (listCoordinate t r) e)) (mem_span_comp_iff e))

variable {α : Type} [Primcodable α] {g r s x y : α → ℕ}

section
variable {β σ : Type} [Primcodable β] [Primcodable σ] {l : α → List β} {p : α × β → Prop}

theorem computablePred_forall_mem_list (hp : ComputablePred p) (hl : Computable l) : ComputablePred fun a => ∀ b ∈ l a, p (a, b) :=
  pred_forall_mem_list (r := fun a b => p (a, b)) hp hl

theorem computable_list_filter [DecidablePred p] (hl : Computable l) (hp : ComputablePred p) :
    Computable fun a => (l a).filter fun b => p (a, b) := list_filter hl (h := fun a b => decide (p (a, b))) hp.decide

theorem computable_list_map4 {f : α × β → σ} (hl : Computable l) (hf : Computable f) :
    Computable fun a => (l a).map fun b => f (a, b) := map hl (h := fun a b => f (a, b)) hf

theorem computable_list_flatMap {f : α × β → List σ} (hl : Computable l) (hf : Computable f) :
    Computable fun a => (l a).flatMap fun b => f (a, b) := list_flat_map hl (h := fun a b => f (a, b)) hf

end

@[fun_prop] theorem computable_digit2 (hr : Computable r) (hx : Computable x) (hy : Computable y) :
    Computable fun a => digit3 (r a) (x a) (y a) := nat_mod2 (isBetweenAt_of_affine hx (pow hr hy)) hr

theorem computable_torsion_index_range (hg : Computable g) (hr : Computable r) :
    Computable fun a => List.range (r a ^ g a * r a ^ g a) := computable_list_range4 (mul (pow hr hg) (pow hr hg))

variable (hg : Computable g) (hr : Computable r) (hs : Computable s) (hx : Computable x) (hy : Computable y)
include hg hr hs hx hy

theorem computablePred_lift_scaled_congruent {c q : α → ℕ} (hc : Computable c) (hq : Computable q) :
    ComputablePred fun a => ∃ t, lift (g a) (r a) (x a) = c a • (lift (g a) (s a) (y a) + q a • t) := by
  have k {u v : α → ℕ} (hu : Computable u) (hWitness : Computable v) := pred_forall_mem_list (r := fun a i => ((c a * q a : ℕ) : ℤ) ∣
    digit3 (r a) (u a) i - c a * digit3 (s a) (v a) i) (computablePred_int_dvd (by fun_prop) (by fun_prop)) (computable_list_range4 hg)
  refine (pred_and (k (isBetweenAt_of_affine hx (pow hr hg)) (isBetweenAt_of_affine hy (pow hs hg))) (k (nat_mod2 hx (pow hr hg)) (nat_mod2 hy (pow hs hg)))).of_eq
    fun a => ?_
  simp only [← forall_equiv_iff_forall_range (Equiv.refl (Fin (g a)))]
  simp [dvd_def, Classical.skolem, sub_eq_iff_eq_add', lift, Prod.ext_iff, funext_iff, mul_assoc]

theorem computable_lift_symplectic_pairing : Computable fun a => (lift (g a) (r a) (x a)).1 ⬝ᵥ (lift (g a) (s a) (y a)).2 -
    (lift (g a) (r a) (x a)).2 ⬝ᵥ (lift (g a) (s a) (y a)).1 := by
  have k {u v : α → ℕ} (hu : Computable u) (hWitness : Computable v) :
      Computable fun a => ∑ i : Fin (g a), (digit3 (r a) (u a) i : ℤ) * digit3 (s a) (v a) i :=
    (computable_int_list_sum (map (computable_list_range4 hg) (h := fun a i => (digit3 (r a) (u a) i : ℤ) * digit3 (s a) (v a) i) (by fun_prop))).of_eq
      fun a => Finset.sum_range _
  exact computable_int_sub (k (isBetweenAt_of_affine hx (pow hr hg)) (nat_mod2 hy (pow hs hg))) (k (nat_mod2 hx (pow hr hg)) (isBetweenAt_of_affine hy (pow hs hg)))

end PeriodLatticeRealization.ComputableFormRepresentationBound
