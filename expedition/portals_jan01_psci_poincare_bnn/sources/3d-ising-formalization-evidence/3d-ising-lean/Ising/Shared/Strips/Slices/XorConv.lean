import Ising.Shared.Strips.Slices.StripLayers

/-!
# The transfer step of a strip as a sequence of single-bond updates
-/

namespace Ising3D

/-- Adding one bond to a table indexed by sets of sites:
`h ↦ (S ↦ h S + w_b * h (S ∆ {ends of b}))`. -/
def bondOpSet (w : Fin 3 → ℤ) (b : Bond) (h : Finset Site → ℤ) : Finset Site → ℤ :=
  fun S ↦ h S + w b.2 * h (symmDiff S {b.1, b.1 + unitVec b.2})

/-- Adding the bonds of a list one by one sums over all subsets of the list, each shifting the
argument by its set of odd sites. -/
theorem foldl_bondOpSet_eq_sum (w : Fin 3 → ℤ) (bs : List Bond) (hbs : bs.Nodup)
    (h : Finset Site → ℤ) (S : Finset Site) :
    (bs.foldl (fun h b ↦ bondOpSet w b h) h) S =
      ∑ B ∈ bs.toFinset.powerset, (∏ b ∈ B, w b.2) * h (symmDiff S (oddSites B)) := by
  induction bs generalizing h S with
  | nil =>
    have h0 : oddSites (∅ : Finset Bond) = ∅ := by simp [oddSites, sitesOf]
    simp only [List.foldl_nil, List.toFinset_nil, Finset.powerset_empty, Finset.sum_singleton,
      Finset.prod_empty, one_mul, h0]
    exact congrArg h (symmDiff_bot S).symm
  | cons b bs ih =>
    obtain ⟨hb, hbs⟩ := List.nodup_cons.mp hbs
    have hb' : b ∉ bs.toFinset := fun hm ↦ hb (List.mem_toFinset.mp hm)
    rw [List.foldl_cons, ih hbs, List.toFinset_cons, Finset.sum_powerset_insert hb',
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hbB : b ∉ B := fun hm ↦ hb' (Finset.mem_powerset.mp hB hm)
    rw [Finset.prod_insert hbB, oddSites_insert B b hbB, ← symmDiff_assoc]
    simp only [bondOpSet]
    ring

/-- One step of the strip recursion, evaluated at a point `w`: weight `w 0` for every vertical
bond, then the bonds of the cross-section one by one. -/
theorem eval_stripVec_succ_eq_foldl (W W' : ℕ) (w : Fin 3 → ℤ) (bs : List Bond)
    (hbs : bs.Nodup) (hbs' : bs.toFinset = bonds (crossSection W W')) (L : ℕ)
    (S' : Finset Site) (hS' : S' ⊆ crossSection W W') :
    MvPolynomial.eval w (stripVec W W' (L + 1) S') =
      (bs.foldl (fun h b ↦ bondOpSet w b h)
        (fun S ↦ w 0 ^ S.card * MvPolynomial.eval w (stripVec W W' L S))) S' := by
  rw [foldl_bondOpSet_eq_sum w bs hbs, hbs', stripVec]
  simp only [transferKernel, sourcePoly, map_sum, map_mul, map_prod, map_pow,
    MvPolynomial.eval_X]
  simp only [Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hodd : oddSites B ⊆ crossSection W W' := fun x hx ↦
    subset_bonds_iff.mp (Finset.mem_powerset.mp hB) x (Finset.mem_filter.mp hx).1
  have hmem : symmDiff S' (oddSites B) ∈ (crossSection W W').powerset :=
    Finset.mem_powerset.mpr (Finset.symmDiff_subset_union.trans (Finset.union_subset hS' hodd))
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · have hc : oddSites B = symmDiff (symmDiff S' (oddSites B)) S' := by
      rw [symmDiff_comm S' (oddSites B), symmDiff_symmDiff_cancel_right]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc), mul_assoc]
  · intro S _ hne
    have hc : ¬ oddSites B = symmDiff S S' := by
      intro h
      apply hne
      rw [h, symmDiff_comm S S', symmDiff_symmDiff_cancel_left]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc), zero_mul, zero_mul]

end Ising3D
