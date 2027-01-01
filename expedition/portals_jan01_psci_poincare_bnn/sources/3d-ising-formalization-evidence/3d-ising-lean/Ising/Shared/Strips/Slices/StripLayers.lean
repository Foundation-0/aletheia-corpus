import Ising.Shared.Strips.Slices.StripDefs
import Ising.Shared.Lattice.Currents.SourceRecursion
import Ising.Shared.Lattice.Series.HalfSeriesMul
import Ising.Shared.Foundations.ShiftInvariance
import Ising.Shared.Lattice.Series.HtLogBridge
import Ising.Shared.Lattice.Clusters.BoxFormula
import Ising.Shared.HighField.LatticeGas.GasClusterDisjoint

/-!
# The high-temperature polynomial of a strip by the transfer recursion
-/

namespace Ising3D

/-- Membership in a box `[a] × [b] × [c]`, coordinate by coordinate. -/
theorem mem_box_three_iff {a b c : ℕ} {x : Site} :
    x ∈ box ![a, b, c] ↔
      (0 ≤ x 0 ∧ x 0 < a) ∧ (0 ≤ x 1 ∧ x 1 < b) ∧ (0 ≤ x 2 ∧ x 2 < c) := by
  rw [mem_box]
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun h d ↦ ?_⟩
  fin_cases d
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- Membership in the set of `0`-bonds based at the translates by `a` of the sites of `T`. -/
theorem mem_image_add_dir_iff {T : Finset Site} {a x : Site} {d : Fin 3} :
    (x, d) ∈ T.image (fun ω ↦ (ω + a, (0 : Fin 3))) ↔ x - a ∈ T ∧ d = 0 := by
  simp only [Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨ω, hω, rfl, rfl⟩
    simpa using hω
  · rintro ⟨h, rfl⟩
    exact ⟨x - a, h, sub_add_cancel x a, rfl⟩

/-- Membership in the translate by `a` of a bond set. -/
theorem mem_image_shiftBond_iff {G : Finset Bond} {a x : Site} {d : Fin 3} :
    (x, d) ∈ G.image (fun b ↦ (b.1 + a, b.2)) ↔ (x - a, d) ∈ G := by
  simp only [Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨b, hb, rfl, rfl⟩
    simpa using hb
  · intro h
    exact ⟨(x - a, d), h, sub_add_cancel x a, rfl⟩

/-- The odd sites of a disjoint union of bond sets are the symmetric difference of the odd
sites of the two parts. -/
theorem oddSites_union_of_disjoint {E₁ E₂ : Finset Bond} (h : Disjoint E₁ E₂) :
    oddSites (E₁ ∪ E₂) = symmDiff (oddSites E₁) (oddSites E₂) := by
  ext x
  rw [Finset.mem_symmDiff, mem_oddSites, mem_oddSites, mem_oddSites,
    bondDegree_union_of_disjoint h, Nat.odd_add, ← Nat.not_odd_iff_even]
  tauto

/-- The odd sites of a translate are the translates of the odd sites. -/
theorem oddSites_shift (a : Site) (E : Finset Bond) :
    oddSites (shift a E) = (oddSites E).image (· + a) := by
  ext x
  rw [mem_oddSites, bondDegree_shift, Finset.mem_image]
  constructor
  · intro h
    exact ⟨x - a, (mem_oddSites E _).mpr h, sub_add_cancel x a⟩
  · rintro ⟨y, hy, rfl⟩
    rwa [add_sub_cancel_right, ← mem_oddSites]

/-- The degree of `y` in the set of `d`-bonds based at the sites of `T`. -/
theorem bondDegree_image_dir (T : Finset Site) (d : Fin 3) (y : Site) :
    bondDegree (T.image fun x ↦ (x, d)) y =
      (if y ∈ T then 1 else 0) + if y - unitVec d ∈ T then 1 else 0 := by
  have hinj : Function.Injective fun x : Site ↦ (x, d) := fun x x' h ↦ (Prod.mk.inj h).1
  unfold bondDegree
  rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
  simp only
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  · congr 1
    · rw [Finset.filter_eq', apply_ite Finset.card, Finset.card_singleton, Finset.card_empty]
    · rw [Finset.filter_congr (q := fun x ↦ x = y - unitVec d) fun x _ ↦ eq_sub_iff_add_eq.symm,
        Finset.filter_eq', apply_ite Finset.card, Finset.card_singleton, Finset.card_empty]
  · rw [Finset.disjoint_filter]
    rintro x - rfl h
    have h0 := congrFun (add_eq_left.mp h) d
    simp [unitVec] at h0

/-- The odd sites of the set of `d`-bonds based at the sites of `T`. -/
theorem oddSites_image_dir (T : Finset Site) (d : Fin 3) :
    oddSites (T.image fun x ↦ (x, d)) = symmDiff T (T.image (· + unitVec d)) := by
  ext y
  have hy : y ∈ T.image (· + unitVec d) ↔ y - unitVec d ∈ T := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro h
      exact ⟨y - unitVec d, h, sub_add_cancel y _⟩
  rw [mem_oddSites, bondDegree_image_dir, Finset.mem_symmDiff, hy]
  by_cases h1 : y ∈ T <;> by_cases h2 : y - unitVec d ∈ T <;> simp [h1, h2]

/-- The bonds of a strip of length `L + 2`: those of the strip of length `L + 1`, the
longitudinal bonds from layer `L` to layer `L + 1`, and the bonds inside layer `L + 1`. -/
theorem bonds_box_succ_succ (W W' L : ℕ) :
    bonds (box ![L + 1 + 1, W, W']) = bonds (box ![L + 1, W, W']) ∪
      ((crossSection W W').image (fun ω ↦ (ω + (L : ℤ) • unitVec 0, (0 : Fin 3))) ∪
        (bonds (crossSection W W')).image fun b ↦ (b.1 + ((L : ℤ) + 1) • unitVec 0, b.2)) := by
  ext ⟨x, d⟩
  simp only [Finset.mem_union, mem_image_add_dir_iff, mem_image_shiftBond_iff, bonds,
    Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, crossSection,
    mem_box_three_iff]
  fin_cases d <;> simp [unitVec] <;> omega

/-- The three parts of the bonds of a strip of length `L + 2` are pairwise disjoint. -/
theorem disjoint_strip_parts (W W' L : ℕ) :
    Disjoint (bonds (box ![L + 1, W, W']))
        ((crossSection W W').image (fun ω ↦ (ω + (L : ℤ) • unitVec 0, (0 : Fin 3))) ∪
          (bonds (crossSection W W')).image fun b ↦ (b.1 + ((L : ℤ) + 1) • unitVec 0, b.2)) ∧
      Disjoint ((crossSection W W').image (fun ω ↦ (ω + (L : ℤ) • unitVec 0, (0 : Fin 3))))
        ((bonds (crossSection W W')).image fun b ↦ (b.1 + ((L : ℤ) + 1) • unitVec 0, b.2)) := by
  constructor <;> rw [Finset.disjoint_left] <;> rintro ⟨x, d⟩ h₁ h₂ <;>
    simp only [Finset.mem_union, mem_image_add_dir_iff, mem_image_shiftBond_iff, bonds,
      Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true, crossSection,
      mem_box_three_iff] at h₁ h₂ <;>
    fin_cases d <;> simp [unitVec] at h₁ h₂ <;> omega

/-- The parts of a bond set of the strip of length `L + 2` built from `E₁`, `S₀`, `B` are
pairwise disjoint. -/
theorem disjoint_strip_parts_of_subset {W W' L : ℕ} {E₁ B : Finset Bond} {S₀ : Finset Site}
    (hE₁ : E₁ ⊆ bonds (box ![L + 1, W, W'])) (hS₀ : S₀ ⊆ crossSection W W')
    (hB : B ⊆ bonds (crossSection W W')) :
    Disjoint E₁ (S₀.image (fun ω ↦ (ω + (L : ℤ) • unitVec 0, (0 : Fin 3))) ∪
        B.image fun b ↦ (b.1 + ((L : ℤ) + 1) • unitVec 0, b.2)) ∧
      Disjoint (S₀.image (fun ω ↦ (ω + (L : ℤ) • unitVec 0, (0 : Fin 3))))
        (B.image fun b ↦ (b.1 + ((L : ℤ) + 1) • unitVec 0, b.2)) := by
  obtain ⟨hd₁, hd₂⟩ := disjoint_strip_parts W W' L
  have h₂ := Finset.image_subset_image
    (f := fun ω ↦ (ω + (L : ℤ) • unitVec 0, (0 : Fin 3))) hS₀
  have h₃ := Finset.image_subset_image
    (f := fun b : Bond ↦ (b.1 + ((L : ℤ) + 1) • unitVec 0, b.2)) hB
  exact ⟨hd₁.mono hE₁ (Finset.union_subset_union h₂ h₃), hd₂.mono h₂ h₃⟩

/-- A translate of a site of the cross-section by `c` layers lies in layer `c`. -/
theorem apply_zero_add_smul_unitVec {W W' : ℕ} {ω : Site} (hω : ω ∈ crossSection W W')
    (c : ℤ) : (ω + c • unitVec 0) 0 = c := by
  rw [crossSection, mem_box_three_iff] at hω
  simp [unitVec]
  omega

/-- If `U` avoids a region containing `Y` and `Z`, then `U ∆ Y = Z` iff `U = ∅` and `Y = Z`. -/
theorem symmDiff_eq_iff_of_layers {U Y Z : Finset Site} (p : Site → Prop)
    (hU : ∀ x ∈ U, ¬p x) (hY : ∀ x ∈ Y, p x) (hZ : ∀ x ∈ Z, p x) :
    symmDiff U Y = Z ↔ U = ∅ ∧ Y = Z := by
  constructor
  · intro h
    have hU0 : U = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hxY : x ∉ Y := fun hxY ↦ hU x hx (hY x hxY)
      have hxZ : x ∈ Z := h ▸ Finset.mem_symmDiff.mpr (Or.inl ⟨hx, hxY⟩)
      exact hU x hx (hZ x hxZ)
    refine ⟨hU0, ?_⟩
    rw [← h, hU0, ← Finset.bot_eq_empty, bot_symmDiff]
  · rintro ⟨rfl, rfl⟩
    simp

/-- The odd sites of a bond set of the strip of length `L + 2`, split into its part `E₁` in the
strip of length `L + 1`, the longitudinal bonds above `S₀` from layer `L` to layer `L + 1`, and
the bonds `B` of layer `L + 1`, are the copy of `S'` in layer `L + 1` iff the odd sites of
`E₁` are the copy of `S₀` in layer `L` and those of `B` are `S₀ ∆ S'`. -/
theorem oddSites_strip_union_iff {W W' L : ℕ} {E₁ B : Finset Bond} {S₀ S' : Finset Site}
    (hE₁ : E₁ ⊆ bonds (box ![L + 1, W, W'])) (hS₀ : S₀ ⊆ crossSection W W')
    (hB : B ⊆ bonds (crossSection W W')) (hS' : S' ⊆ crossSection W W') :
    oddSites (E₁ ∪ (S₀.image (fun ω ↦ (ω + (L : ℤ) • unitVec 0, (0 : Fin 3))) ∪
        B.image fun b ↦ (b.1 + ((L : ℤ) + 1) • unitVec 0, b.2))) =
        S'.image (fun x ↦ x + ((L : ℤ) + 1) • unitVec 0) ↔
      oddSites E₁ = S₀.image (fun x ↦ x + (L : ℤ) • unitVec 0) ∧
        oddSites B = symmDiff S₀ S' := by
  obtain ⟨he₁, he₂⟩ := disjoint_strip_parts_of_subset hE₁ hS₀ hB
  have hτ : Function.Injective fun x : Site ↦ x + ((L : ℤ) + 1) • unitVec 0 :=
    fun x y h ↦ add_right_cancel h
  have h₂ : S₀.image (fun ω ↦ (ω + (L : ℤ) • unitVec 0, (0 : Fin 3))) =
      (S₀.image (· + (L : ℤ) • unitVec 0)).image (fun x ↦ (x, 0)) := by
    rw [Finset.image_image]
    rfl
  have h₂' : (S₀.image (· + (L : ℤ) • unitVec 0)).image (· + unitVec 0) =
      S₀.image (fun x ↦ x + ((L : ℤ) + 1) • unitVec 0) := by
    rw [Finset.image_image]
    congr 1
    funext x
    simp [add_smul, add_assoc]
  have h₃ : B.image (fun b ↦ (b.1 + ((L : ℤ) + 1) • unitVec 0, b.2)) =
      shift (((L : ℤ) + 1) • unitVec 0) B := rfl
  have hBΩ : oddSites B ⊆ crossSection W W' := fun x hx ↦
    subset_bonds_iff.mp hB x (Finset.mem_filter.mp hx).1
  rw [oddSites_union_of_disjoint he₁, oddSites_union_of_disjoint he₂, h₂, oddSites_image_dir,
    h₂', h₃, oddSites_shift, symmDiff_assoc, ← Finset.image_symmDiff _ _ hτ, ← symmDiff_assoc,
    symmDiff_eq_iff_of_layers (fun x ↦ x 0 = (L : ℤ) + 1), Finset.symmDiff_eq_empty,
    (Finset.image_injective hτ).eq_iff]
  · refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← h, symmDiff_symmDiff_cancel_left]
    · rw [h, symmDiff_symmDiff_cancel_left]
  · intro x hx
    rcases Finset.mem_symmDiff.mp hx with ⟨hx, -⟩ | ⟨hx, -⟩
    · have := (mem_box_three_iff.mp
        (subset_bonds_iff.mp hE₁ x (Finset.mem_filter.mp hx).1)).1.2
      omega
    · obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
      simp only [apply_zero_add_smul_unitVec (hS₀ hω)]
      omega
  · intro x hx
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
    have hω' : ω ∈ crossSection W W' := by
      rcases Finset.mem_symmDiff.mp hω with ⟨h, -⟩ | ⟨h, -⟩
      · exact hS₀ h
      · exact hBΩ h
    exact apply_zero_add_smul_unitVec hω' _
  · intro x hx
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hx
    exact apply_zero_add_smul_unitVec (hS' hω) _

/-- A sum over the subsets of `A ∪ (s.image g ∪ t.image h)` (pairwise disjoint parts, `g` and
`h` injective) as an iterated sum over the subsets of `A`, `s` and `t`. -/
theorem sum_powerset_union_image_image {α β γ M : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] [AddCommMonoid M] (A : Finset α) (s : Finset β) (t : Finset γ)
    {g : β → α} {h : γ → α} (hg : Function.Injective g) (hh : Function.Injective h)
    (h₁ : Disjoint A (s.image g ∪ t.image h)) (h₂ : Disjoint (s.image g) (t.image h))
    (F : Finset α → M) :
    ∑ E ∈ (A ∪ (s.image g ∪ t.image h)).powerset, F E =
      ∑ E ∈ A.powerset, ∑ S ∈ s.powerset, ∑ B ∈ t.powerset,
        F (E ∪ (S.image g ∪ B.image h)) := by
  rw [sum_powerset_union_eq_sum_product _ _ h₁, Finset.sum_product]
  refine Finset.sum_congr rfl fun E _ ↦ ?_
  rw [sum_powerset_union_eq_sum_product _ _ h₂, Finset.sum_product, Finset.powerset_image,
    Finset.sum_image fun x _ y _ hxy ↦ Finset.image_injective hg hxy]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.powerset_image, Finset.sum_image fun x _ y _ hxy ↦ Finset.image_injective hh hxy]

/-- The summand of the strip of length `L + 2` with odd sites the copy of `S'` in the last
layer, split along the parts `E₁`, `S₀`, `B`. -/
theorem strip_summand_eq {W W' L : ℕ} {E₁ B : Finset Bond} {S₀ S' : Finset Site}
    (hE₁ : E₁ ⊆ bonds (box ![L + 1, W, W'])) (hS₀ : S₀ ⊆ crossSection W W')
    (hB : B ⊆ bonds (crossSection W W')) (hS' : S' ⊆ crossSection W W') :
    (if oddSites (E₁ ∪ (S₀.image (fun ω ↦ (ω + (L : ℤ) • unitVec 0, (0 : Fin 3))) ∪
        B.image fun b ↦ (b.1 + ((L : ℤ) + 1) • unitVec 0, b.2))) =
        S'.image (fun x ↦ x + ((L : ℤ) + 1) • unitVec 0) then
      ∏ b ∈ E₁ ∪ (S₀.image (fun ω ↦ (ω + (L : ℤ) • unitVec 0, (0 : Fin 3))) ∪
        B.image fun b ↦ (b.1 + ((L : ℤ) + 1) • unitVec 0, b.2)),
        (MvPolynomial.X b.2 : MvPolynomial (Fin 3) ℤ) else 0) =
      (if oddSites E₁ = S₀.image (fun x ↦ x + (L : ℤ) • unitVec 0) then
        ∏ b ∈ E₁, (MvPolynomial.X b.2 : MvPolynomial (Fin 3) ℤ) else 0) *
        (MvPolynomial.X 0 ^ S₀.card *
          if oddSites B = symmDiff S₀ S' then ∏ b ∈ B, MvPolynomial.X b.2 else 0) := by
  obtain ⟨he₁, he₂⟩ := disjoint_strip_parts_of_subset hE₁ hS₀ hB
  have hprod : ∏ b ∈ E₁ ∪ (S₀.image (fun ω ↦ (ω + (L : ℤ) • unitVec 0, (0 : Fin 3))) ∪
        B.image fun b ↦ (b.1 + ((L : ℤ) + 1) • unitVec 0, b.2)),
        (MvPolynomial.X b.2 : MvPolynomial (Fin 3) ℤ) =
      (∏ b ∈ E₁, MvPolynomial.X b.2) * (MvPolynomial.X 0 ^ S₀.card *
        ∏ b ∈ B, MvPolynomial.X b.2) := by
    rw [Finset.prod_union he₁, Finset.prod_union he₂,
      Finset.prod_image fun x _ y _ hxy ↦ add_right_cancel (Prod.mk.inj hxy).1,
      Finset.prod_image fun x _ y _ hxy ↦ shiftBond_injective _ hxy]
    simp
  rw [hprod]
  simp only [oddSites_strip_union_iff hE₁ hS₀ hB hS']
  split_ifs <;> first | rfl | (exfalso; tauto) | simp

/-- Layer by layer: the generating polynomial of the bond sets of the strip of length `L + 1`
with odd sites the copy of `S` in the last layer is the strip vector. -/
theorem sum_strip_oddSites_eq_stripVec (W W' L : ℕ) (S : Finset Site)
    (hS : S ⊆ crossSection W W') :
    ∑ E ∈ (bonds (box ![L + 1, W, W'])).powerset.filter
        (fun E ↦ oddSites E = S.image fun x ↦ x + (L : ℤ) • unitVec 0),
      ∏ b ∈ E, (MvPolynomial.X b.2 : MvPolynomial (Fin 3) ℤ) = stripVec W W' (L + 1) S := by
  induction L generalizing S with
  | zero =>
    have himg : (S.image fun x ↦ x + ((0 : ℕ) : ℤ) • unitVec 0) = S := by simp
    have hR : stripVec W W' (0 + 1) S = sourcePoly W W' S := by
      rw [stripVec, Finset.sum_eq_single ∅]
      · have h0 : symmDiff (∅ : Finset Site) S = S := bot_symmDiff S
        simp [transferKernel, stripVec, h0]
      · intro S₀ _ h
        simp [stripVec, h]
      · intro h
        exact absurd (Finset.empty_mem_powerset _) h
    rw [himg, hR, sourcePoly]
    rfl
  | succ L ih =>
    obtain ⟨hd₁, hd₂⟩ := disjoint_strip_parts W W' L
    have hcast : ((L + 1 : ℕ) : ℤ) = (L : ℤ) + 1 := by push_cast; ring
    rw [hcast, bonds_box_succ_succ, Finset.sum_filter,
      sum_powerset_union_image_image _ _ _
        (fun x y hxy ↦ add_right_cancel (Prod.mk.inj hxy).1) (shiftBond_injective _) hd₁ hd₂,
      stripVec]
    calc _ = ∑ E₁ ∈ (bonds (box ![L + 1, W, W'])).powerset,
          ∑ S₀ ∈ (crossSection W W').powerset, ∑ B ∈ (bonds (crossSection W W')).powerset,
            (if oddSites E₁ = S₀.image (fun x ↦ x + (L : ℤ) • unitVec 0) then
              ∏ b ∈ E₁, (MvPolynomial.X b.2 : MvPolynomial (Fin 3) ℤ) else 0) *
              (MvPolynomial.X 0 ^ S₀.card *
                if oddSites B = symmDiff S₀ S then ∏ b ∈ B, MvPolynomial.X b.2 else 0) := by
          refine Finset.sum_congr rfl fun E₁ hE₁ ↦ Finset.sum_congr rfl fun S₀ hS₀ ↦
            Finset.sum_congr rfl fun B hB ↦ ?_
          exact strip_summand_eq (Finset.mem_powerset.mp hE₁) (Finset.mem_powerset.mp hS₀)
            (Finset.mem_powerset.mp hB) hS
      _ = ∑ S₀ ∈ (crossSection W W').powerset,
          stripVec W W' (L + 1) S₀ * (MvPolynomial.X 0 ^ S₀.card *
            sourcePoly W W' (symmDiff S₀ S)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S₀ hS₀ ↦ ?_
          rw [← ih S₀ (Finset.mem_powerset.mp hS₀), Finset.sum_filter, Finset.sum_mul,
            sourcePoly, Finset.sum_filter]
          simp only [Finset.mul_sum]
      _ = _ := by
          refine Finset.sum_congr rfl fun S₀ _ ↦ ?_
          rw [transferKernel]
          ring

/-- The high-temperature polynomial of a strip is the `∅`-component of the strip vector. -/
theorem htPolynomial_box_eq_stripVec (L W W' : ℕ) :
    htPolynomial (box ![L, W, W']) = stripVec W W' L ∅ := by
  cases L with
  | zero =>
    have hbox : box ![0, W, W'] = ∅ := by
      ext x
      simp only [mem_box_three_iff, Finset.notMem_empty, iff_false]
      omega
    simp [hbox, htPolynomial, evenSubgraphs, bonds, stripVec]
  | succ L =>
    rw [← sum_strip_oddSites_eq_stripVec W W' L ∅ (Finset.empty_subset _), Finset.image_empty,
      htPolynomial, evenSubgraphs]
    refine Finset.sum_congr (Finset.filter_congr fun E hE ↦ ?_) fun _ _ ↦ rfl
    rw [forall_even_bondDegree_iff (Finset.mem_powerset.mp hE),
      Finset.eq_empty_iff_forall_notMem]
    simp only [mem_oddSites, Nat.not_odd_iff_even]
    rfl

end Ising3D
