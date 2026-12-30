module

public import AbcConjecture.Foundations.Tiling.PlacedValues.BoundingSchemes
public import AbcConjecture.Foundations.Tiling.PlacedValues.Defs

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.PlacedValues
variable {V M P : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype M]
  [DecidableEq M] {T : (∀ v, X v) → ℚ} {S : Finset V} {c : ∀ v, X v → M}

theorem res_toldAt (hS : S.Nonempty) (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    Res T (toldAt S q c T) := by
  obtain ⟨u₀, hu₀⟩ := hS
  let G : M → (∀ v, X v) → ℚ := fun m x => if ∀ u ∈ S, c u (x u) = m then T x else 0
  have h : T = fun x => ∑ m, 1 * G m x := by
    funext x
    rw [sum_eq_single (c u₀ (x u₀)) (fun m _ hm => ?_) fun h => (h (mem_univ _)).elim, one_mul]
    · by_cases hx : T x = 0
      · simp only [G, hx, ite_self]
      · exact (ite_eq_left fun u hu => hc _ hx u hu u₀ hu₀).symm
    · rw [one_mul]
      exact ite_eq_right fun h => hm (h u₀ hu₀).symm
  have h' : Res T (attachIndex q G) := h ▸ Res.restriction_localSum q (fun _ _ => 1) G
  exact h'

omit [∀ v, Fintype (X v)] [Fintype M] in
theorem power_labelTransferAt_apply (q : V) (n : ℕ) (z : ∀ v, Fin n → X v × M) : pw n (toldAt S q c T) z =
    toldAt S q (fun v a i => c v (a i)) (pw n T) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  simp only [toldAt, pw, Fintype.prod_ite_zero, funext_iff]
  exact ite_congr (propext ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩) (fun _ => rfl) fun _ => rfl

omit [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V] [Fintype M] [DecidableEq M] in
theorem labels_power_eq (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {n : ℕ} {x : ∀ v, Fin n → X v}
    (hx : pw n T x ≠ 0) : ∀ u ∈ S, ∀ v ∈ S, (fun i => c u (x u i)) = fun i => c v (x v i) :=
  fun u hu v hv => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v hv

variable (F : PFun P)

theorem weightedValue_label_transfer_le (h0 : T ≠ 0) (y : V → P) (wt : ∀ v, X v → ℝ) (hS : S.Nonempty)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    (toIntegralFunctional F y).letterWeightedValue (toldAt S q c T) (fun v a => wt v a.1) ≤ (toIntegralFunctional F y).letterWeightedValue T wt +
      ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  refine IntegralFunctional.letterWeightedValue_le_of_parts _ ((res_toldAt hS hc q).ne_zero h0) _ fun n τ hτ => ?_
  set b : V → ℝ := fun v => ∑ a : X v × M, wt v a.1 * τ v a
  have hres : Res (part (fun _ a => a) (toldAt S q c T) n τ)
      (toldAt S q (fun v a i => c v (a i)) (cut T wt n b)) := by
    refine res_of_proj (fun v a => HasType a (τ v)) (fun _ a => (fun i => (a i).1, fun i => (a i).2))
      (fun z hz => ?_) fun z hz => (part_support hz).1
    have hz' : ∀ v, ∑ i, wt v (z v i).1 = b v := fun v => (hz v).sum_eq fun a => wt v a.1
    rw [part_eq, ite_eq_left hz, power_labelTransferAt_apply]
    simp only [toldAt, cut, hz', implies_true, ite_true]
  have hcut : cut T wt n b ≠ 0 := fun h1 => hres.ne_zero hτ (by
    funext z
    simp only [h1, toldAt, Pi.zero_apply, ite_self])
  have h1 := (toIntegralFunctional F y).val_cut_add_sum_le_mul_weightedValue h0 wt hcut
  have h2 := (F.res hres y).trans (F.party_val_label_extension_le (cut T wt n b) y S hS (fun v a i => c v (a i))
    (fun x hx => labels_power_eq hc (ite_ne_right_iff.1 hx).2) q)
  have h3 : typeWt (fun v (a : X v × M) => wt v a.1) τ = ∑ v, b v := rfl
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  simp only [zfun_val_eq_val_at] at h1 ⊢
  linarith

end AbcFoundations.Tiling.PlacedValues
