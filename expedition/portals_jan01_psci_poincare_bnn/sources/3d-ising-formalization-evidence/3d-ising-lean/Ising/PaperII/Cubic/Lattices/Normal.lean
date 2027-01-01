import Ising.PaperII.Cubic.Lattices.Phi
import Ising.PaperII.Cubic.Lattices.Span

/-!
# Normal representatives of translation classes, finiteness, and class sums (stage AB)

`manuscript/cubic_ising_ams.tex`, tex 248-253 (finitely many classes) and tex 255-266.

A nonzero multiplicity is *normal* if the minimal coordinate of its support vertices is `0` in
every direction. Every translation class of nonzero multiplicities contains exactly one normal
multiplicity (`cubAB_normalize`, `cubAB_normal_eq_of_mk_eq`). A normal connected multiplicity
with `|ν| = N` lives in the box `[0, N]^d` (spans are at most `N`, `cubAB_span_le_alpha`).

* `cubAB_finite_classes`: for every `N` there are finitely many translation classes of
  (nonempty) connected multiplicities with `|ν| = N` (tex 248-253).
* `cubAB_finsum_classes`: a sum over the classes of nonempty connected even multiplicities with
  `α([ν]) = α`, weighted by any function of the spans, is the finite sum over the normal
  multiplicities `cubAB_normReps d α` in the box `[0, |α|]^d`.
* `cubAB_coeff_Phi`: `[t^α] Φ_d = Σ_{ρ ∈ normReps α} λ(ρ)`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-- The lower corner `(min_{V(ν)} v_i)_i` of the support of `ν`. -/
def cubAB_corner {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) : Fin d → ℤ := fun i ↦ cubAB_lo ν i

/-- `ν` is normal: the minimal coordinate of its support vertices is `0` in every direction. -/
def cubAB_IsNormal {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) : Prop := ∀ i, cubAB_lo ν i = 0

/-- The normal translate `τ_{-corner(ν)} ν` of `ν`. -/
def cubAB_normalize {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) : cubAB_Bond d →₀ ℕ :=
  cubAB_translate (-cubAB_corner ν) ν

open Classical in
/-- The normal multiplicities with directional degrees `α` supported in the box `[0, |α|]^d`:
one representative for each translation class of connected multiplicities with these degrees. -/
def cubAB_normReps (d : ℕ) (α : Fin d →₀ ℕ) : Finset (cubAB_Bond d →₀ ℕ) :=
  ((cubAB_boxBonds d fun _ ↦ α.degree + 1).finsuppAntidiag α.degree).filter
    fun ρ ↦ cubAB_IsNormal ρ ∧ cubAB_alpha ρ = α

/-! ### Boxes -/

/-- Membership in the box `C_ℓ`: `0 ≤ x_i < ℓ_i` for all `i`. -/
theorem cubAB_mem_box {d : ℕ} {ℓ : Fin d → ℕ} {x : Fin d → ℤ} :
    x ∈ cubAB_box d ℓ ↔ ∀ i, 0 ≤ x i ∧ x i < ℓ i := by
  simp [cubAB_box, Fintype.mem_piFinset]

/-- The number of sites of the box `C_ℓ` is `∏_i ℓ_i`. -/
theorem cubAB_card_box (d : ℕ) (ℓ : Fin d → ℕ) : (cubAB_box d ℓ).card = ∏ i, ℓ i := by
  rw [cubAB_box, Fintype.card_piFinset]
  simp

/-- A multiplicity is supported on the bonds of the box `C_ℓ` iff its support vertices lie in
`C_ℓ`. -/
theorem cubAB_support_subset_boxBonds_iff {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) (ℓ : Fin d → ℕ) :
    ν.support ⊆ cubAB_boxBonds d ℓ ↔ cubAB_verts ν ⊆ cubAB_box d ℓ := by
  constructor
  · intro h x hx
    obtain ⟨b, hb, hx⟩ := cubAB_mem_verts.1 hx
    have hb' := Finset.mem_filter.1 (h hb)
    rcases hx with rfl | rfl
    · exact (Finset.mem_product.1 hb'.1).1
    · exact hb'.2
  · intro h b hb
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h ?_, Finset.mem_univ _⟩, h ?_⟩
    · exact cubAB_mem_verts.2 ⟨b, hb, Or.inl rfl⟩
    · exact cubAB_mem_verts.2 ⟨b, hb, Or.inr rfl⟩

/-- The support vertices of a nonzero `ν` lie in `C_ℓ` iff `0 ≤ min v_i` and `max v_i < ℓ_i`. -/
theorem cubAB_verts_subset_box_iff {d : ℕ} {ν : cubAB_Bond d →₀ ℕ} (hν : ν ≠ 0)
    (ℓ : Fin d → ℕ) :
    cubAB_verts ν ⊆ cubAB_box d ℓ ↔ ∀ i, 0 ≤ cubAB_lo ν i ∧ cubAB_hi ν i < ℓ i := by
  constructor
  · intro h i
    obtain ⟨x, hx, hxe⟩ := cubAB_exists_lo hν i
    obtain ⟨y, hy, hye⟩ := cubAB_exists_hi hν i
    exact ⟨hxe ▸ (cubAB_mem_box.1 (h hx) i).1, hye ▸ (cubAB_mem_box.1 (h hy) i).2⟩
  · intro h x hx
    exact cubAB_mem_box.2 fun i ↦ ⟨(h i).1.trans (cubAB_lo_le hx i),
      (cubAB_le_hi hx i).trans_lt (h i).2⟩

/-- The total degree of a multiplicity supported in `s` is its sum over `s`. -/
theorem cubAB_degree_eq_sum {d : ℕ} {ν : cubAB_Bond d →₀ ℕ} {s : Finset (cubAB_Bond d)}
    (h : ν.support ⊆ s) : ν.degree = s.sum ν :=
  Finset.sum_subset h fun _ _ hb ↦ Finsupp.notMem_support_iff.1 hb

/-- Each directional degree is at most the total degree. -/
theorem cubAB_alpha_le_degree {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) (i : Fin d) :
    cubAB_alpha ν i ≤ ν.degree := by
  rw [← cubAB_degree_alpha, Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-! ### Normal representatives -/

/-- The normal translate of a nonzero multiplicity is normal. -/
theorem cubAB_isNormal_normalize {d : ℕ} {ν : cubAB_Bond d →₀ ℕ} (hν : ν ≠ 0) :
    cubAB_IsNormal (cubAB_normalize ν) := by
  intro i
  rw [cubAB_normalize, cubAB_lo_translate _ hν]
  simp [cubAB_corner]

/-- `ν` is the translate of its normal translate by its corner. -/
theorem cubAB_translate_corner_normalize {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) :
    cubAB_translate (cubAB_corner ν) (cubAB_normalize ν) = ν := by
  rw [cubAB_normalize, ← cubAB_translate_add, neg_add_cancel, cubAB_translate_zero]

/-- The class of the normal translate is the class of `ν`. -/
theorem cubAB_mk_normalize {d : ℕ} (ν : cubAB_Bond d →₀ ℕ) :
    (⟦cubAB_normalize ν⟧ : cubAB_Orbit d) = ⟦ν⟧ :=
  (cubAB_mk_eq_mk_iff _ _).2 ⟨_, cubAB_translate_corner_normalize ν⟩

/-- The normal translate is nonzero iff `ν` is. -/
theorem cubAB_normalize_ne_zero {d : ℕ} {ν : cubAB_Bond d →₀ ℕ} (hν : ν ≠ 0) :
    cubAB_normalize ν ≠ 0 := by
  rw [cubAB_normalize, Ne, cubAB_translate_eq_zero_iff]
  exact hν

/-- The corner of a translate of a normal nonzero `ρ` by `v` is `v`. -/
theorem cubAB_corner_translate_normal {d : ℕ} {ρ : cubAB_Bond d →₀ ℕ} (hρ : cubAB_IsNormal ρ)
    (h0 : ρ ≠ 0) (v : Fin d → ℤ) : cubAB_corner (cubAB_translate v ρ) = v := by
  funext i
  rw [cubAB_corner, cubAB_lo_translate v h0, hρ i, zero_add]

/-- The normal translate of a translate of a normal nonzero `ρ` is `ρ`. -/
theorem cubAB_normalize_translate_normal {d : ℕ} {ρ : cubAB_Bond d →₀ ℕ}
    (hρ : cubAB_IsNormal ρ) (h0 : ρ ≠ 0) (v : Fin d → ℤ) :
    cubAB_normalize (cubAB_translate v ρ) = ρ := by
  rw [cubAB_normalize, cubAB_corner_translate_normal hρ h0, cubAB_translate_neg_translate]

/-- Two normal multiplicities in the same translation class are equal. -/
theorem cubAB_normal_eq_of_mk_eq {d : ℕ} {ρ ρ' : cubAB_Bond d →₀ ℕ} (hρ : cubAB_IsNormal ρ)
    (hρ' : cubAB_IsNormal ρ') (h : (⟦ρ⟧ : cubAB_Orbit d) = ⟦ρ'⟧) : ρ = ρ' := by
  obtain ⟨w, rfl⟩ := (cubAB_mk_eq_mk_iff _ _).1 h
  by_cases h0 : ρ = 0
  · rw [h0, (cubAB_translate_eq_zero_iff w 0).2 rfl]
  · have hw : w = 0 := by
      funext i
      have := hρ' i
      rw [cubAB_lo_translate w h0, hρ i, zero_add] at this
      exact this
    rw [hw, cubAB_translate_zero]

/-- The minimal and maximal coordinates of a normal multiplicity: `0` and the span. -/
theorem cubAB_hi_normal {d : ℕ} {ρ : cubAB_Bond d →₀ ℕ} (hρ : cubAB_IsNormal ρ) (i : Fin d) :
    cubAB_hi ρ i = cubAB_span ρ i := by
  rw [cubAB_span_eq, hρ i, sub_zero]

/-- A translate `τ_v ρ` of a normal nonzero `ρ` lies in the box `C_ℓ` iff
`v ∈ ∏_i {0, …, ℓ_i - s_i(ρ) - 1}`: there are `∏_i (ℓ_i - s_i(ρ))_+` such translates. -/
theorem cubAB_translate_subset_boxBonds_iff {d : ℕ} {ρ : cubAB_Bond d →₀ ℕ}
    (hρ : cubAB_IsNormal ρ) (h0 : ρ ≠ 0) (ℓ : Fin d → ℕ) (v : Fin d → ℤ) :
    (cubAB_translate v ρ).support ⊆ cubAB_boxBonds d ℓ ↔
      v ∈ cubAB_box d fun i ↦ ℓ i - cubAB_span ρ i := by
  have h0' : cubAB_translate v ρ ≠ 0 := by rwa [Ne, cubAB_translate_eq_zero_iff]
  rw [cubAB_support_subset_boxBonds_iff, cubAB_verts_subset_box_iff h0', cubAB_mem_box]
  refine forall_congr' fun i ↦ ?_
  rw [cubAB_lo_translate v h0, cubAB_hi_translate v h0, hρ i, cubAB_hi_normal hρ i]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    constructor <;> omega

/-- The normal translate of a nonzero connected `ν` is supported in the box `[0, |ν|]^d`. -/
theorem cubAB_normalize_support_subset {d : ℕ} {ν : cubAB_Bond d →₀ ℕ} (hν : ν ≠ 0)
    (hc : cubAB_IsConn ν) :
    (cubAB_normalize ν).support ⊆ cubAB_boxBonds d fun _ ↦ ν.degree + 1 := by
  have hn := cubAB_isNormal_normalize hν
  rw [cubAB_support_subset_boxBonds_iff,
    cubAB_verts_subset_box_iff (cubAB_normalize_ne_zero hν)]
  intro i
  refine ⟨(hn i).ge, ?_⟩
  rw [cubAB_hi_normal hn, cubAB_normalize, cubAB_span_translate]
  have h1 := cubAB_span_le_alpha hc i
  have h2 := cubAB_alpha_le_degree ν i
  push_cast
  omega

/-- Membership in `cubAB_normReps d α`: support in `[0, |α|]^d`, total degree `|α|`, normal,
directional degrees `α`. -/
theorem cubAB_mem_normReps {d : ℕ} {α : Fin d →₀ ℕ} {ρ : cubAB_Bond d →₀ ℕ} :
    ρ ∈ cubAB_normReps d α ↔ (ρ.support ⊆ cubAB_boxBonds d fun _ ↦ α.degree + 1) ∧
      ρ.degree = α.degree ∧ cubAB_IsNormal ρ ∧ cubAB_alpha ρ = α := by
  simp only [cubAB_normReps, Finset.mem_filter, Finset.mem_finsuppAntidiag]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h2, by rw [cubAB_degree_eq_sum h2, h1], h3, h4⟩
  · rintro ⟨h2, h1, h3, h4⟩
    exact ⟨⟨by rw [← cubAB_degree_eq_sum h2, h1], h2⟩, h3, h4⟩

/-- The normal translate of a nonzero connected `ν` belongs to `cubAB_normReps d α(ν)`. -/
theorem cubAB_normalize_mem_normReps {d : ℕ} {ν : cubAB_Bond d →₀ ℕ} (hν : ν ≠ 0)
    (hc : cubAB_IsConn ν) : cubAB_normalize ν ∈ cubAB_normReps d (cubAB_alpha ν) := by
  have hs := cubAB_normalize_support_subset hν hc
  rw [← cubAB_degree_alpha] at hs
  refine cubAB_mem_normReps.2 ⟨hs, ?_, cubAB_isNormal_normalize hν, ?_⟩
  · rw [cubAB_degree_alpha, cubAB_normalize, cubAB_degree_translate]
  · rw [cubAB_normalize, cubAB_alpha_translate]

/-- Members of `cubAB_normReps d α` are normal. -/
theorem cubAB_isNormal_of_mem_normReps {d : ℕ} {α : Fin d →₀ ℕ} {ρ : cubAB_Bond d →₀ ℕ}
    (h : ρ ∈ cubAB_normReps d α) : cubAB_IsNormal ρ :=
  (cubAB_mem_normReps.1 h).2.2.1

/-- Members of `cubAB_normReps d α` have directional degrees `α`. -/
theorem cubAB_alpha_of_mem_normReps {d : ℕ} {α : Fin d →₀ ℕ} {ρ : cubAB_Bond d →₀ ℕ}
    (h : ρ ∈ cubAB_normReps d α) : cubAB_alpha ρ = α :=
  (cubAB_mem_normReps.1 h).2.2.2

/-! ### Finiteness of the classes and class sums -/

/-- **Finiteness** (tex 248-253): for every `N` there are finitely many translation classes of
nonempty connected edge multiplicities `ν` with `|ν| = N`. -/
theorem cubAB_finite_classes (d N : ℕ) :
    {c : cubAB_Orbit d | ∃ ν : cubAB_Bond d →₀ ℕ, (⟦ν⟧ : cubAB_Orbit d) = c ∧ ν ≠ 0 ∧
      cubAB_IsConn ν ∧ ν.degree = N}.Finite := by
  classical
  refine (((cubAB_boxBonds d fun _ ↦ N + 1).finsuppAntidiag N).image
    fun ρ ↦ (⟦ρ⟧ : cubAB_Orbit d)).finite_toSet.subset ?_
  rintro c ⟨ν, rfl, hν, hc, rfl⟩
  have hs := cubAB_normalize_support_subset hν hc
  refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨cubAB_normalize ν,
    Finset.mem_finsuppAntidiag.2 ⟨?_, hs⟩, cubAB_mk_normalize ν⟩)
  rw [← cubAB_degree_eq_sum hs, cubAB_normalize, cubAB_degree_translate]

open Classical in
/-- A class sum over the translation classes of nonempty connected even multiplicities with
`α([ν]) = α`, weighted by a function `g` of the spans, is the finite sum over the normal
representatives: `Σ_{[ν], α(ν) = α} λ(ν) g(s(ν)) = Σ_{ρ ∈ normReps α} λ(ρ) g(s(ρ))`. -/
theorem cubAB_finsum_classes {d : ℕ} (α : Fin d →₀ ℕ) (g : (Fin d → ℕ) → ℚ) :
    (∑ᶠ c : cubAB_Orbit d, if cubAB_IsCEClass c ∧ cubAB_orbitAlpha c = α then
        cubAB_orbitLam c * g (cubAB_orbitSpan c) else 0) =
      ∑ ρ ∈ cubAB_normReps d α, cubAB_lam ρ * g fun i ↦ cubAB_span ρ i := by
  rw [finsum_eq_sum_of_support_subset _ (s := (cubAB_normReps d α).image
    fun ρ ↦ (⟦ρ⟧ : cubAB_Orbit d)) ?_]
  · rw [Finset.sum_image fun ρ hρ ρ' hρ' h ↦ cubAB_normal_eq_of_mk_eq
      (cubAB_isNormal_of_mem_normReps hρ) (cubAB_isNormal_of_mem_normReps hρ') h]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    simp only [cubAB_orbitLam_mk, cubAB_orbitAlpha_mk, cubAB_orbitSpan_mk,
      cubAB_alpha_of_mem_normReps hρ, and_true]
    by_cases hl : cubAB_lam ρ = 0
    · simp [hl]
    · obtain ⟨h0, hc, he⟩ := cubAB_conn_even_of_lam_ne_zero hl
      have hP : cubAB_IsCEClass (⟦ρ⟧ : cubAB_Orbit d) := ⟨ρ, rfl, h0, hc, he⟩
      simp only [hP, ↓reduceIte]
  · intro c hc
    rw [Function.mem_support] at hc
    split_ifs at hc with h
    · obtain ⟨⟨ν, rfl, hν, hcν, -⟩, hα⟩ := h
      rw [cubAB_orbitAlpha_mk] at hα
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨cubAB_normalize ν, ?_, cubAB_mk_normalize ν⟩)
      rw [← hα]
      exact cubAB_normalize_mem_normReps hν hcν
    · exact absurd rfl hc

/-- The coefficients of `Φ_d` as finite sums over normal representatives:
`[t^α] Φ_d = Σ_{ρ ∈ normReps α} λ(ρ)`. -/
theorem cubAB_coeff_Phi {d : ℕ} (α : Fin d →₀ ℕ) :
    MvPowerSeries.coeff α (cubAB_Phi d) = ∑ ρ ∈ cubAB_normReps d α, cubAB_lam ρ := by
  have h := cubAB_finsum_classes α fun _ ↦ 1
  simp only [mul_one] at h
  rw [← h]
  rfl

end

end Ising3D
