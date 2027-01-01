import Ising.Shared.Foundations.Prelude

/-!
# Stage ExAF: the zero-free estimate for the lattice gas with unimodular pair factor

Appendix "Moment polynomials, height bounds and the global product" of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, paragraph *Height*
(tex 3918-3922, inventory entry J101, equation (ons:zero-free-field)), and the first sentence of
tex 3939 (J105): on a graph of maximum degree six the multivariate polynomial `Q^mag` has vertex
activities `a_v = y³ t_v` and interaction factor `y⁻¹` for every occupied adjacent pair. For
`|y| = 1` and `|a_v| ≤ 1/34` all such polynomials are nonzero, the ratio `R_v` of the
contributions with `v` occupied to those with `v` unoccupied obeys
`|R_v| ≤ (1/34)(13/11)^6 < 1/12`, and the occupation ratio `R_v/(1 + R_v)` is at most `1/11`.

The paper's proof (deletion of a vertex, induction on the number of vertices, telescoping product
of at most six single-activity changes, each of modulus at most `13/11`) is carried out once, for
an abstract weight `W` on finite vertex sets with the insertion property

`W (insert v S) = g v · W S · ∏_{x ∈ S} c v x`, `|g v| ≤ 1`, `|c v x| = 1`,

where for every `v` at most six `x` have `c v x ≠ 1` (`exAF_zf_main`). Two instances:

* the paper's form: a finite simple graph `(V, E)`, weight `y^{-e(S)}` with `e(S)` the number of
  edges inside `S` (`exAF_gas`, `exAF_zero_free`, `exAF_gas_density`, `exAF_gas_uniform`);
* the cut form used for finite regions of the lattice: a finite multigraph given by an edge
  index set with two endpoint maps, weight `w^{cut(S)}` with `cut(S)` the number of edges with
  exactly one end in `S` (`exAF_zf_cut`, `exAF_cut_zero_free`); the occupied sets are restricted
  to a finite set `Λ` of vertices, the edges being fixed.

Everything here is generic: no lattice object occurs.
-/

set_option autoImplicit false

namespace Ising3D

open Finset

section engine

variable {V : Type*} [DecidableEq V]

/-- The abstract gas sum `Z_W(Λ; t) = Σ_{S ⊆ Λ} W(S) ∏_{x ∈ S} t_x` of a weight `W` on finite
vertex sets, with vertex activities `t`. -/
noncomputable def exAF_zf_Z (W : Finset V → ℂ) (Λ : Finset V) (t : V → ℂ) : ℂ :=
  ∑ S ∈ Λ.powerset, W S * ∏ x ∈ S, t x

omit [DecidableEq V] in
/-- The gas sum `Z(Λ; t)` only depends on the activities of the vertices of `Λ`. -/
theorem exAF_zf_Z_congr (W : Finset V → ℂ) (Λ : Finset V) (t s : V → ℂ)
    (h : ∀ x ∈ Λ, t x = s x) : exAF_zf_Z W Λ t = exAF_zf_Z W Λ s := by
  unfold exAF_zf_Z
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.prod_congr rfl fun x hx ↦ h x (Finset.mem_powerset.mp hS hx)]

/-- The sets containing `v` among the subsets of `insert v Λ` (`v ∉ Λ`) contribute
`t_v g_v Z(Λ; c_v · t)`. -/
theorem exAF_zf_occupied_eq (W : Finset V → ℂ) (g : V → ℂ) (c : V → V → ℂ)
    (hins : ∀ (v : V) (S : Finset V), v ∉ S → W (insert v S) = g v * W S * ∏ x ∈ S, c v x)
    (Λ : Finset V) (t : V → ℂ) (v : V) (hv : v ∉ Λ) :
    ∑ S ∈ (insert v Λ).powerset.filter (fun S ↦ v ∈ S), W S * ∏ x ∈ S, t x =
      t v * g v * exAF_zf_Z W Λ fun x ↦ c v x * t x := by
  unfold exAF_zf_Z
  rw [Finset.sum_filter, Finset.sum_powerset_insert hv, Finset.mul_sum]
  have h1 : ∑ S ∈ Λ.powerset, (if v ∈ S then W S * ∏ x ∈ S, t x else 0) = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hvS : v ∉ S := fun h ↦ hv (Finset.mem_powerset.mp hS h)
    simp only [hvS, ↓reduceIte]
  rw [h1, zero_add]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hvS : v ∉ S := fun h ↦ hv (Finset.mem_powerset.mp hS h)
  simp only [Finset.mem_insert_self, ↓reduceIte]
  rw [hins v S hvS, Finset.prod_insert hvS, Finset.prod_mul_distrib]
  ring

/-- **Deletion of a vertex.** If `W (insert v S) = g v · W S · ∏_{x ∈ S} c v x` for `v ∉ S`, then
for `v ∉ Λ` the sum over the subsets of `insert v Λ` splits into the sets without `v` and the
sets with `v`: `Z(insert v Λ; t) = Z(Λ; t) + t_v g_v Z(Λ; c_v · t)` ("delete `v` and express the
occupied contribution by multiplying the neighbor activities by `y⁻¹`", tex 3919). -/
theorem exAF_zf_deletion (W : Finset V → ℂ) (g : V → ℂ) (c : V → V → ℂ)
    (hins : ∀ (v : V) (S : Finset V), v ∉ S → W (insert v S) = g v * W S * ∏ x ∈ S, c v x)
    (Λ : Finset V) (t : V → ℂ) (v : V) (hv : v ∉ Λ) :
    exAF_zf_Z W (insert v Λ) t =
      exAF_zf_Z W Λ t + t v * g v * exAF_zf_Z W Λ fun x ↦ c v x * t x := by
  unfold exAF_zf_Z
  rw [Finset.sum_powerset_insert hv, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hvS : v ∉ S := fun h ↦ hv (Finset.mem_powerset.mp hS h)
  rw [hins v S hvS, Finset.prod_insert hvS, Finset.prod_mul_distrib]
  ring

/-- The constant `(1/34)(13/11)^6` of the zero-free estimate is smaller than `1/12`. -/
theorem exAF_zf_eps_lt : (1 / 34 * (13 / 11) ^ 6 : ℝ) < 1 / 12 := by norm_num

/-- If `|O| ≤ (1/34)(13/11)^6 |A|` then `|A + O| ≥ (11/12)|A|`. -/
theorem exAF_zf_norm_add_ge (A O : ℂ) (h : ‖O‖ ≤ 1 / 34 * (13 / 11) ^ 6 * ‖A‖) :
    11 / 12 * ‖A‖ ≤ ‖A + O‖ := by
  have h1 : ‖O‖ ≤ 1 / 12 * ‖A‖ :=
    h.trans (mul_le_mul_of_nonneg_right exAF_zf_eps_lt.le (norm_nonneg A))
  have h2 : ‖A‖ ≤ ‖A + O‖ + ‖O‖ := by
    have h3 := norm_sub_le (A + O) O
    rwa [add_sub_cancel_right] at h3
  linarith

/-- If `|O| ≤ (1/34)(13/11)^6 |A|` and `|κ| = 1` then `|A + κ O| ≤ (13/12)|A|`. -/
theorem exAF_zf_norm_add_le (A O κ : ℂ) (hκ : ‖κ‖ = 1)
    (h : ‖O‖ ≤ 1 / 34 * (13 / 11) ^ 6 * ‖A‖) : ‖A + κ * O‖ ≤ 13 / 12 * ‖A‖ := by
  have h1 : ‖O‖ ≤ 1 / 12 * ‖A‖ :=
    h.trans (mul_le_mul_of_nonneg_right exAF_zf_eps_lt.le (norm_nonneg A))
  have h2 : ‖A + κ * O‖ ≤ ‖A‖ + ‖κ * O‖ := norm_add_le _ _
  rw [norm_mul, hκ, one_mul] at h2
  linarith

/-- The inductive statement of the zero-free estimate for one vertex set `Λ`: for all activities
in the polydisc `|t_x| ≤ 1/34`, `Z(Λ; t) ≠ 0` and for every `v ∉ Λ` the occupied contribution
`t_v g_v Z(Λ; c_v · t)` is at most `(1/34)(13/11)^6 |Z(Λ; t)|` in modulus. -/
def exAF_zf_good (W : Finset V → ℂ) (g : V → ℂ) (c : V → V → ℂ) (Λ : Finset V) : Prop :=
  ∀ t : V → ℂ, (∀ x, ‖t x‖ ≤ 1 / 34) → exAF_zf_Z W Λ t ≠ 0 ∧ ∀ v, v ∉ Λ →
    ‖t v * g v * exAF_zf_Z W Λ fun x ↦ c v x * t x‖ ≤
      1 / 34 * (13 / 11) ^ 6 * ‖exAF_zf_Z W Λ t‖

/-- Deletion of a vertex `x ∈ Λ`: `Z(Λ; t) = Z(Λ ∖ x; t) + t_x g_x Z(Λ ∖ x; c_x · t)`. -/
theorem exAF_zf_split (W : Finset V → ℂ) (g : V → ℂ) (c : V → V → ℂ)
    (hins : ∀ (v : V) (S : Finset V), v ∉ S → W (insert v S) = g v * W S * ∏ x ∈ S, c v x)
    (Λ : Finset V) (t : V → ℂ) (x : V) (hx : x ∈ Λ) :
    exAF_zf_Z W Λ t =
      exAF_zf_Z W (Λ.erase x) t + t x * g x * exAF_zf_Z W (Λ.erase x) fun z ↦ c x z * t z := by
  have h := exAF_zf_deletion W g c hins (Λ.erase x) t x (Finset.notMem_erase x Λ)
  rwa [Finset.insert_erase hx] at h

/-- **Single-site change.** If the inductive statement holds for `Λ ∖ x`, multiplying the
activity of `x ∈ Λ` by a unimodular number changes `|Z(Λ; s)|` by a factor at most `13/11`. -/
theorem exAF_zf_single (W : Finset V → ℂ) (g : V → ℂ) (c : V → V → ℂ)
    (hins : ∀ (v : V) (S : Finset V), v ∉ S → W (insert v S) = g v * W S * ∏ x ∈ S, c v x)
    (Λ : Finset V) (x : V) (hx : x ∈ Λ) (hgood : exAF_zf_good W g c (Λ.erase x))
    (s : V → ℂ) (hs : ∀ z, ‖s z‖ ≤ 1 / 34) (κ : ℂ) (hκ : ‖κ‖ = 1) :
    ‖exAF_zf_Z W Λ (Function.update s x (κ * s x))‖ ≤ 13 / 11 * ‖exAF_zf_Z W Λ s‖ := by
  have hO := (hgood s hs).2 x (Finset.notMem_erase x Λ)
  rw [exAF_zf_split W g c hins Λ s x hx, exAF_zf_split W g c hins Λ _ x hx]
  have e1 : exAF_zf_Z W (Λ.erase x) (Function.update s x (κ * s x)) =
      exAF_zf_Z W (Λ.erase x) s :=
    exAF_zf_Z_congr W _ _ _ fun z hz ↦ Function.update_of_ne (Finset.ne_of_mem_erase hz) _ _
  have e2 : exAF_zf_Z W (Λ.erase x) (fun z ↦ c x z * Function.update s x (κ * s x) z) =
      exAF_zf_Z W (Λ.erase x) (fun z ↦ c x z * s z) :=
    exAF_zf_Z_congr W _ _ _ fun z hz ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hz)]
  rw [e1, e2, Function.update_self]
  have h1 := exAF_zf_norm_add_ge _ _ hO
  have h2 := exAF_zf_norm_add_le _ _ κ hκ hO
  have e3 : κ * s x * g x * exAF_zf_Z W (Λ.erase x) (fun z ↦ c x z * s z) =
      κ * (s x * g x * exAF_zf_Z W (Λ.erase x) (fun z ↦ c x z * s z)) := by ring
  rw [e3]
  linarith

/-- **Multi-site change.** If the inductive statement holds for all `Λ ∖ x`, multiplying the
activities of the vertices of `M ⊆ Λ` by unimodular numbers changes `|Z(Λ; t)|` by a factor at
most `(13/11)^{|M|}` (telescoping product of single-site changes). -/
theorem exAF_zf_multi (W : Finset V → ℂ) (g : V → ℂ) (c : V → V → ℂ)
    (hins : ∀ (v : V) (S : Finset V), v ∉ S → W (insert v S) = g v * W S * ∏ x ∈ S, c v x)
    (Λ : Finset V) (hgood : ∀ x ∈ Λ, exAF_zf_good W g c (Λ.erase x))
    (κ : V → ℂ) (hκ : ∀ x, ‖κ x‖ = 1) (M : Finset V) (hM : M ⊆ Λ)
    (t : V → ℂ) (ht : ∀ x, ‖t x‖ ≤ 1 / 34) :
    ‖exAF_zf_Z W Λ (fun x ↦ if x ∈ M then κ x * t x else t x)‖ ≤
      (13 / 11) ^ M.card * ‖exAF_zf_Z W Λ t‖ := by
  induction M using Finset.induction_on with
  | empty => simp
  | insert m M hm ih =>
    have hmΛ : m ∈ Λ := hM (Finset.mem_insert_self m M)
    have ih2 := ih ((Finset.subset_insert m M).trans hM)
    have hs_le : ∀ z, ‖(fun x ↦ if x ∈ M then κ x * t x else t x) z‖ ≤ 1 / 34 := by
      intro z
      by_cases hz : z ∈ M
      · simp only [hz, ↓reduceIte, norm_mul, hκ, one_mul]
        exact ht z
      · simp only [hz, ↓reduceIte]
        exact ht z
    have key : (fun x ↦ if x ∈ insert m M then κ x * t x else t x) =
        Function.update (fun x ↦ if x ∈ M then κ x * t x else t x) m
          (κ m * (fun x ↦ if x ∈ M then κ x * t x else t x) m) := by
      funext x
      by_cases hxm : x = m
      · subst hxm
        simp [hm]
      · simp [hxm]
    rw [key, Finset.card_insert_of_notMem hm, pow_succ]
    have h1 := exAF_zf_single W g c hins Λ m hmΛ (hgood m hmΛ) _ hs_le (κ m) (hκ m)
    calc _ ≤ 13 / 11 * ‖exAF_zf_Z W Λ (fun x ↦ if x ∈ M then κ x * t x else t x)‖ := h1
      _ ≤ 13 / 11 * ((13 / 11) ^ M.card * ‖exAF_zf_Z W Λ t‖) := by gcongr
      _ = (13 / 11) ^ M.card * (13 / 11) * ‖exAF_zf_Z W Λ t‖ := by ring

/-- The inductive statement of the zero-free estimate holds for every finite vertex set (strong
induction on the vertex set). -/
theorem exAF_zf_good_all (W : Finset V → ℂ) (g : V → ℂ) (c : V → V → ℂ) (hW0 : W ∅ = 1)
    (hins : ∀ (v : V) (S : Finset V), v ∉ S → W (insert v S) = g v * W S * ∏ x ∈ S, c v x)
    (hg : ∀ v, ‖g v‖ ≤ 1) (hc : ∀ v x, ‖c v x‖ = 1)
    (hdeg : ∀ (v : V) (Λ : Finset V), (Λ.filter fun x ↦ c v x ≠ 1).card ≤ 6)
    (Λ : Finset V) : exAF_zf_good W g c Λ := by
  induction Λ using Finset.strongInduction with
  | H Λ ih =>
    intro t ht
    have hne : exAF_zf_Z W Λ t ≠ 0 := by
      rcases Λ.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp [exAF_zf_Z, hW0]
      · rw [exAF_zf_split W g c hins Λ t x hx]
        obtain ⟨hA, hO⟩ := ih (Λ.erase x) (Finset.erase_ssubset hx) t ht
        have h1 := exAF_zf_norm_add_ge _ _ (hO x (Finset.notMem_erase x Λ))
        intro h0
        rw [h0, norm_zero] at h1
        have h2 : 0 < ‖exAF_zf_Z W (Λ.erase x) t‖ := norm_pos_iff.mpr hA
        linarith
    refine ⟨hne, fun v _ ↦ ?_⟩
    have hmul := exAF_zf_multi W g c hins Λ (fun x hx ↦ ih _ (Finset.erase_ssubset hx)) (c v)
      (hc v) (Λ.filter fun x ↦ c v x ≠ 1) (Finset.filter_subset _ _) t ht
    have hcongr : exAF_zf_Z W Λ (fun x ↦ c v x * t x) = exAF_zf_Z W Λ
        (fun x ↦ if x ∈ Λ.filter (fun x ↦ c v x ≠ 1) then c v x * t x else t x) := by
      refine exAF_zf_Z_congr W Λ _ _ fun x hx ↦ ?_
      by_cases hxM : x ∈ Λ.filter (fun x ↦ c v x ≠ 1)
      · simp only [hxM, ↓reduceIte]
      · have h1 : c v x = 1 := by
          by_contra h
          exact hxM (Finset.mem_filter.mpr ⟨hx, h⟩)
        simp only [hxM, ↓reduceIte, h1, one_mul]
    rw [norm_mul, norm_mul, hcongr]
    have hpow : (13 / 11 : ℝ) ^ (Λ.filter fun x ↦ c v x ≠ 1).card ≤ (13 / 11) ^ 6 :=
      pow_le_pow_right₀ (by norm_num) (hdeg v Λ)
    have hZ := norm_nonneg (exAF_zf_Z W Λ t)
    calc _ ≤ 1 / 34 * 1 * ((13 / 11) ^ 6 * ‖exAF_zf_Z W Λ t‖) := by
          gcongr
          · exact ht v
          · exact hg v
          · exact hmul.trans (mul_le_mul_of_nonneg_right hpow hZ)
      _ = 1 / 34 * (13 / 11) ^ 6 * ‖exAF_zf_Z W Λ t‖ := by ring

/-- **The zero-free estimate, abstract form** (ons:zero-free-field, tex 3918-3922). Let the
weight `W` satisfy `W ∅ = 1` and the insertion property
`W (insert v S) = g v · W S · ∏_{x ∈ S} c v x` with `|g v| ≤ 1`, `|c v x| = 1`, and let every
vertex `v` have at most six `x` with `c v x ≠ 1` (maximum degree six). If all activities satisfy
`|t_x| ≤ 1/34`, then `Z(Λ; t) ≠ 0` and, for every `v ∉ Λ`, the occupied contribution
`t_v g_v Z(Λ; c_v · t)` of `Z(insert v Λ; t)` is at most `(1/34)(13/11)^6` times the unoccupied
contribution `Z(Λ; t)` in modulus. -/
theorem exAF_zf_main (W : Finset V → ℂ) (g : V → ℂ) (c : V → V → ℂ) (hW0 : W ∅ = 1)
    (hins : ∀ (v : V) (S : Finset V), v ∉ S → W (insert v S) = g v * W S * ∏ x ∈ S, c v x)
    (hg : ∀ v, ‖g v‖ ≤ 1) (hc : ∀ v x, ‖c v x‖ = 1)
    (hdeg : ∀ (v : V) (Λ : Finset V), (Λ.filter fun x ↦ c v x ≠ 1).card ≤ 6)
    (Λ : Finset V) (t : V → ℂ) (ht : ∀ x, ‖t x‖ ≤ 1 / 34) :
    exAF_zf_Z W Λ t ≠ 0 ∧ ∀ v, v ∉ Λ →
      ‖t v * g v * exAF_zf_Z W Λ fun x ↦ c v x * t x‖ ≤
        1 / 34 * (13 / 11) ^ 6 * ‖exAF_zf_Z W Λ t‖ := by
  exact exAF_zf_good_all W g c hW0 hins hg hc hdeg Λ t ht

/-- **The occupation ratio, abstract form** (tex 3939: "the occupation ratio is
`R_o/(1 + R_o)`"). Under the hypotheses of `exAF_zf_main`, for `v ∈ Λ` the sets containing `v`
contribute at most `1/11` of `|Z(Λ; t)|`. -/
theorem exAF_zf_occupied (W : Finset V → ℂ) (g : V → ℂ) (c : V → V → ℂ) (hW0 : W ∅ = 1)
    (hins : ∀ (v : V) (S : Finset V), v ∉ S → W (insert v S) = g v * W S * ∏ x ∈ S, c v x)
    (hg : ∀ v, ‖g v‖ ≤ 1) (hc : ∀ v x, ‖c v x‖ = 1)
    (hdeg : ∀ (v : V) (Λ : Finset V), (Λ.filter fun x ↦ c v x ≠ 1).card ≤ 6)
    (Λ : Finset V) (t : V → ℂ) (ht : ∀ x, ‖t x‖ ≤ 1 / 34) (v : V) (hv : v ∈ Λ) :
    ‖∑ S ∈ Λ.powerset.filter (fun S ↦ v ∈ S), W S * ∏ x ∈ S, t x‖ ≤
      1 / 11 * ‖exAF_zf_Z W Λ t‖ := by
  have hv0 : v ∉ Λ.erase v := Finset.notMem_erase v Λ
  have h1 := exAF_zf_occupied_eq W g c hins (Λ.erase v) t v hv0
  rw [Finset.insert_erase hv] at h1
  rw [h1, exAF_zf_split W g c hins Λ t v hv]
  have hO := (exAF_zf_main W g c hW0 hins hg hc hdeg (Λ.erase v) t ht).2 v hv0
  have h2 := exAF_zf_norm_add_ge _ _ hO
  have h3 : ‖t v * g v * exAF_zf_Z W (Λ.erase v) fun x ↦ c v x * t x‖ ≤
      1 / 12 * ‖exAF_zf_Z W (Λ.erase v) t‖ :=
    hO.trans (mul_le_mul_of_nonneg_right exAF_zf_eps_lt.le (norm_nonneg _))
  linarith

/-- **The density bound, abstract form.** Under the hypotheses of `exAF_zf_main`,
`|Σ_{S ⊆ Λ} |S| W(S) ∏_{x ∈ S} t_x| ≤ (|Λ|/11) |Z(Λ; t)|`: the size-weighted sum is the sum over
`v ∈ Λ` of the contributions of the sets containing `v`. For equal activities `t_x = ζ` the left
side is `ζ ∂_ζ Z`, so this is `|(ζ/N) ∂_ζ log Z| ≤ 1/11`. -/
theorem exAF_zf_density (W : Finset V → ℂ) (g : V → ℂ) (c : V → V → ℂ) (hW0 : W ∅ = 1)
    (hins : ∀ (v : V) (S : Finset V), v ∉ S → W (insert v S) = g v * W S * ∏ x ∈ S, c v x)
    (hg : ∀ v, ‖g v‖ ≤ 1) (hc : ∀ v x, ‖c v x‖ = 1)
    (hdeg : ∀ (v : V) (Λ : Finset V), (Λ.filter fun x ↦ c v x ≠ 1).card ≤ 6)
    (Λ : Finset V) (t : V → ℂ) (ht : ∀ x, ‖t x‖ ≤ 1 / 34) :
    ‖∑ S ∈ Λ.powerset, (S.card : ℂ) * (W S * ∏ x ∈ S, t x)‖ ≤
      (Λ.card : ℝ) / 11 * ‖exAF_zf_Z W Λ t‖ := by
  have h1 : ∑ S ∈ Λ.powerset, (S.card : ℂ) * (W S * ∏ x ∈ S, t x) =
      ∑ v ∈ Λ, ∑ S ∈ Λ.powerset.filter (fun S ↦ v ∈ S), W S * ∏ x ∈ S, t x := by
    have h2 : ∀ v ∈ Λ, ∑ S ∈ Λ.powerset.filter (fun S ↦ v ∈ S), W S * ∏ x ∈ S, t x =
        ∑ S ∈ Λ.powerset, if v ∈ S then W S * ∏ x ∈ S, t x else 0 :=
      fun v _ ↦ Finset.sum_filter _ _
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hS)]
  rw [h1]
  calc _ ≤ ∑ v ∈ Λ, ‖∑ S ∈ Λ.powerset.filter (fun S ↦ v ∈ S), W S * ∏ x ∈ S, t x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _v ∈ Λ, 1 / 11 * ‖exAF_zf_Z W Λ t‖ :=
        Finset.sum_le_sum fun v hv ↦ exAF_zf_occupied W g c hW0 hins hg hc hdeg Λ t ht v hv
    _ = (Λ.card : ℝ) / 11 * ‖exAF_zf_Z W Λ t‖ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

end engine

section cut

variable {ι V : Type*} [DecidableEq V]

/-- The number of edges of the multigraph `(E, src, tgt)` with exactly one end in `S`. -/
def exAF_zf_cut (E : Finset ι) (src tgt : ι → V) (S : Finset V) : ℕ :=
  (E.filter fun e ↦ ¬(src e ∈ S ↔ tgt e ∈ S)).card

/-- `w^{cut(S)}` is the product over the edges of the factor `w` for the edges with exactly one
end in `S`. -/
theorem exAF_zf_cut_pow (E : Finset ι) (src tgt : ι → V) (w : ℂ) (S : Finset V) :
    w ^ exAF_zf_cut E src tgt S = ∏ e ∈ E, if (src e ∈ S ↔ tgt e ∈ S) then 1 else w := by
  unfold exAF_zf_cut
  rw [← Finset.prod_const, Finset.prod_filter]
  exact Finset.prod_congr rfl fun e _ ↦ ite_not _ _ _

/-- For one edge `{a, b}` and `v ∉ S`, the product over `x ∈ S` of the pair factors of `v` and
`x` is `z` if the edge joins `v` to a vertex of `S` and `1` otherwise. -/
theorem exAF_zf_cut_prod (a b v : V) (z : ℂ) (S : Finset V) (hv : v ∉ S) :
    ∏ x ∈ S, (if (a = v ∧ b = x) ∨ (b = v ∧ a = x) then z else 1) =
      if (a = v ∧ b ∈ S) ∨ (b = v ∧ a ∈ S) then z else 1 := by
  by_cases ha : a = v <;> by_cases hb : b = v <;> simp [ha, hb, hv]

/-- The insertion identity for one edge `{a, b}`: occupying `v ∉ S` multiplies the cut factor of
the edge by `w` if `v` is exactly one end of the edge, and by `w⁻²` for every occupied vertex
joined to `v` by the edge. -/
theorem exAF_zf_cut_edge (a b v : V) (w : ℂ) (hw : w ≠ 0) (S : Finset V) (hv : v ∉ S) :
    (if (a ∈ insert v S ↔ b ∈ insert v S) then (1 : ℂ) else w) =
      (if (a = v ∧ b ≠ v) ∨ (b = v ∧ a ≠ v) then w else 1) *
        (if (a ∈ S ↔ b ∈ S) then 1 else w) *
        ∏ x ∈ S, (if (a = v ∧ b = x) ∨ (b = v ∧ a = x) then (w⁻¹) ^ 2 else 1) := by
  rw [exAF_zf_cut_prod a b v _ S hv]
  by_cases ha : a = v <;> by_cases hb : b = v <;> by_cases haS : a ∈ S <;>
    by_cases hbS : b ∈ S <;> simp [ha, hb, haS, hbS, hv] <;> field_simp

/-- **The insertion property of the cut weight.** For `v ∉ S`,
`w^{cut(S ∪ v)} = g_v · w^{cut(S)} · ∏_{x ∈ S} c_v(x)` with `g_v = w^{#non-loop edges at v}` and
`c_v(x) = w^{-2 #edges joining v and x}`. -/
theorem exAF_zf_cut_insert (E : Finset ι) (src tgt : ι → V) (w : ℂ) (hw : w ≠ 0) (v : V)
    (S : Finset V) (hv : v ∉ S) :
    w ^ exAF_zf_cut E src tgt (insert v S) =
      (∏ e ∈ E, if (src e = v ∧ tgt e ≠ v) ∨ (tgt e = v ∧ src e ≠ v) then w else 1) *
        w ^ exAF_zf_cut E src tgt S *
        ∏ x ∈ S, ∏ e ∈ E,
          if (src e = v ∧ tgt e = x) ∨ (tgt e = v ∧ src e = x) then (w⁻¹) ^ 2 else 1 := by
  rw [exAF_zf_cut_pow, exAF_zf_cut_pow, Finset.prod_comm, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ ↦ exAF_zf_cut_edge (src e) (tgt e) v w hw S hv

/-- If every vertex meets at most six edges, then for every `v` at most six vertices `x` have a
pair factor `c_v(x) ≠ 1`: such an `x` is the other end of an edge at `v`. -/
theorem exAF_zf_cut_deg (E : Finset ι) (src tgt : ι → V)
    (hdeg : ∀ v : V, (E.filter fun e ↦ src e = v ∨ tgt e = v).card ≤ 6) (w : ℂ) (v : V)
    (Λ : Finset V) :
    (Λ.filter fun x ↦ (∏ e ∈ E,
      if (src e = v ∧ tgt e = x) ∨ (tgt e = v ∧ src e = x) then (w⁻¹) ^ 2 else (1 : ℂ)) ≠ 1).card
      ≤ 6 := by
  refine le_trans ?_ (hdeg v)
  refine le_trans (Finset.card_le_card ?_)
    (Finset.card_image_le (f := fun e ↦ if src e = v then tgt e else src e))
  intro x hx
  obtain ⟨e, he, hne⟩ := Finset.exists_ne_one_of_prod_ne_one (Finset.mem_filter.mp hx).2
  have hP : (src e = v ∧ tgt e = x) ∨ (tgt e = v ∧ src e = x) := by
    by_contra h
    exact hne (by simp only [h, ↓reduceIte])
  rw [Finset.mem_image]
  refine ⟨e, Finset.mem_filter.mpr ⟨he, ?_⟩, ?_⟩
  · rcases hP with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  · rcases hP with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, ↓reduceIte]
      exact h2
    · by_cases h3 : src e = v
      · simp only [h3, ↓reduceIte]
        rw [h1, ← h3, h2]
      · simp only [h3, ↓reduceIte]
        exact h2

/-- **The zero-free estimate in cut form.** Let `(E, src, tgt)` be a finite multigraph in which
every vertex meets at most six edges, `|w| = 1`, and `|t_x| ≤ 1/34` for all `x`. For every finite
set `Λ` of vertices the sum `Q = Σ_{S ⊆ Λ} w^{cut(S)} ∏_{x ∈ S} t_x` is nonzero, and
`|Σ_{S ⊆ Λ} |S| w^{cut(S)} ∏_{x ∈ S} t_x| ≤ (|Λ|/11) |Q|`. (With `y = w²` this is the polynomial
of tex 3918-3922 with activities `w^{deg x} t_x` and pair factor `y⁻¹`; the vertices outside `Λ`
are never occupied.) -/
theorem exAF_cut_zero_free (E : Finset ι) (src tgt : ι → V)
    (hdeg : ∀ v : V, (E.filter fun e ↦ src e = v ∨ tgt e = v).card ≤ 6) (w : ℂ) (hw : ‖w‖ = 1)
    (Λ : Finset V) (t : V → ℂ) (ht : ∀ x, ‖t x‖ ≤ 1 / 34) :
    (∑ S ∈ Λ.powerset, w ^ exAF_zf_cut E src tgt S * ∏ x ∈ S, t x) ≠ 0 ∧
    ‖∑ S ∈ Λ.powerset, (S.card : ℂ) * (w ^ exAF_zf_cut E src tgt S * ∏ x ∈ S, t x)‖ ≤
      (Λ.card : ℝ) / 11 * ‖∑ S ∈ Λ.powerset, w ^ exAF_zf_cut E src tgt S * ∏ x ∈ S, t x‖ := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  have hW0 : (fun S ↦ w ^ exAF_zf_cut E src tgt S) (∅ : Finset V) = 1 := by
    simp [exAF_zf_cut]
  have hg : ∀ v : V,
      ‖∏ e ∈ E, if (src e = v ∧ tgt e ≠ v) ∨ (tgt e = v ∧ src e ≠ v) then w else 1‖ ≤ 1 := by
    intro v
    rw [norm_prod]
    refine le_of_eq (Finset.prod_eq_one fun e _ ↦ ?_)
    split_ifs
    · exact hw
    · exact norm_one
  have hc : ∀ v x : V, ‖∏ e ∈ E,
      if (src e = v ∧ tgt e = x) ∨ (tgt e = v ∧ src e = x) then (w⁻¹) ^ 2 else (1 : ℂ)‖ = 1 := by
    intro v x
    rw [norm_prod]
    refine Finset.prod_eq_one fun e _ ↦ ?_
    split_ifs
    · rw [norm_pow, norm_inv, hw, inv_one, one_pow]
    · exact norm_one
  have hmain := exAF_zf_main (fun S ↦ w ^ exAF_zf_cut E src tgt S) _ _ hW0
    (exAF_zf_cut_insert E src tgt w hw0) hg hc (exAF_zf_cut_deg E src tgt hdeg w) Λ t ht
  have hden := exAF_zf_density (fun S ↦ w ^ exAF_zf_cut E src tgt S) _ _ hW0
    (exAF_zf_cut_insert E src tgt w hw0) hg hc (exAF_zf_cut_deg E src tgt hdeg w) Λ t ht
  exact ⟨hmain.1, hden⟩

end cut

section graph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `e(S)`: the number of edges of `E` with both ends in `S` (occupied adjacent pairs). -/
def exAF_edgesIn (E : Finset (Sym2 V)) (S : Finset V) : ℕ :=
  (E.filter fun e ↦ ∀ a ∈ e, a ∈ S).card

/-- The contribution `(∏_{v ∈ S} a_v) y^{-e(S)}` of the occupied set `S` to the polynomial
`Q^mag` of the graph `(V, E)`: vertex activities `a_v` and interaction factor `y⁻¹` for every
occupied adjacent pair (tex 3918). -/
noncomputable def exAF_gasW (E : Finset (Sym2 V)) (y : ℂ) (a : V → ℂ) (S : Finset V) : ℂ :=
  (∏ v ∈ S, a v) * y⁻¹ ^ exAF_edgesIn E S

/-- The multivariate polynomial `Q^mag = Σ_{S ⊆ V} (∏_{v ∈ S} a_v) y^{-e(S)}` of the finite graph
`(V, E)`, evaluated at complex activities (tex 3918). -/
noncomputable def exAF_gas (E : Finset (Sym2 V)) (y : ℂ) (a : V → ℂ) : ℂ :=
  ∑ S : Finset V, exAF_gasW E y a S

/-- The contributions to `Q^mag` with `v` occupied. -/
noncomputable def exAF_gasOcc (E : Finset (Sym2 V)) (y : ℂ) (a : V → ℂ) (v : V) : ℂ :=
  ∑ S ∈ univ.filter (fun S : Finset V ↦ v ∈ S), exAF_gasW E y a S

/-- The contributions to `Q^mag` with `v` unoccupied (the deletion polynomial of `v`). -/
noncomputable def exAF_gasFree (E : Finset (Sym2 V)) (y : ℂ) (a : V → ℂ) (v : V) : ℂ :=
  ∑ S ∈ univ.filter (fun S : Finset V ↦ v ∉ S), exAF_gasW E y a S

/-- The empty set contains no edge. -/
theorem exAF_zf_edgesIn_empty (E : Finset (Sym2 V)) : exAF_edgesIn E ∅ = 0 := by
  unfold exAF_edgesIn
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _ h
  induction e using Sym2.ind with
  | _ a b => exact absurd (h a (Sym2.mem_mk_left a b)) (Finset.notMem_empty a)

/-- On a loopless graph, occupying a vertex `v ∉ S` adds to `e(S)` the number of neighbors of
`v` in `S`. -/
theorem exAF_zf_edgesIn_insert (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (v : V)
    (S : Finset V) (hv : v ∉ S) :
    exAF_edgesIn E (insert v S) = exAF_edgesIn E S + (S.filter fun x ↦ s(v, x) ∈ E).card := by
  unfold exAF_edgesIn
  have hinj : Set.InjOn (fun x ↦ s(v, x)) (S.filter fun x ↦ s(v, x) ∈ E : Set V) :=
    fun x _ z _ h ↦ Sym2.congr_right.mp h
  rw [← Finset.card_image_of_injOn hinj, ← Finset.card_union_of_disjoint]
  · congr 1
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Sym2.ball,
        Finset.mem_insert, Sym2.eq_iff]
      constructor
      · rintro ⟨hab, ha | ha, hb | hb⟩
        · exact absurd (Sym2.mk_isDiag_iff.mpr (ha.trans hb.symm)) (hE _ hab)
        · exact Or.inr ⟨b, ⟨hb, by rwa [ha] at hab⟩, Or.inl ⟨ha.symm, rfl⟩⟩
        · exact Or.inr ⟨a, ⟨ha, by rwa [hb, Sym2.eq_swap] at hab⟩, Or.inr ⟨hb.symm, rfl⟩⟩
        · exact Or.inl ⟨hab, ha, hb⟩
      · rintro (⟨hab, ha, hb⟩ | ⟨x, ⟨hx, hvx⟩, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
        · exact ⟨hab, Or.inr ha, Or.inr hb⟩
        · subst h1 h2
          exact ⟨hvx, Or.inl rfl, Or.inr hx⟩
        · subst h1 h2
          exact ⟨by rwa [Sym2.eq_swap], Or.inr hx, Or.inl rfl⟩
  · rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he2
    exact hv ((Finset.mem_filter.mp he1).2 v (Sym2.mem_mk_left v x))

/-- **The insertion property of the edge weight** `y^{-e(S)}` of a loopless graph: for `v ∉ S`,
`y^{-e(S ∪ v)} = 1 · y^{-e(S)} · ∏_{x ∈ S} c_v(x)` with `c_v(x) = y⁻¹` for the neighbors `x` of
`v` and `c_v(x) = 1` otherwise. -/
theorem exAF_zf_gas_insert (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (y : ℂ) (v : V)
    (S : Finset V) (hv : v ∉ S) :
    y⁻¹ ^ exAF_edgesIn E (insert v S) =
      1 * y⁻¹ ^ exAF_edgesIn E S * ∏ x ∈ S, if s(v, x) ∈ E then y⁻¹ else 1 := by
  rw [exAF_zf_edgesIn_insert E hE v S hv, pow_add, one_mul, ← Finset.prod_filter,
    Finset.prod_const]

omit [Fintype V] in
/-- On a graph of maximum degree six every vertex `v` has at most six `x` with pair factor
`c_v(x) ≠ 1`. -/
theorem exAF_zf_gas_deg (E : Finset (Sym2 V))
    (hdeg : ∀ v : V, (E.filter fun e ↦ v ∈ e).card ≤ 6) (y : ℂ) (v : V) (Λ : Finset V) :
    (Λ.filter fun x ↦ (if s(v, x) ∈ E then y⁻¹ else (1 : ℂ)) ≠ 1).card ≤ 6 := by
  refine le_trans (Finset.card_le_card_of_injOn (fun x ↦ s(v, x)) ?_ ?_) (hdeg v)
  · intro x hx
    have hx2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hx3 : s(v, x) ∈ E := by
      by_contra h
      exact hx2 (by simp only [h, ↓reduceIte])
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hx3, Sym2.mem_mk_left v x⟩)
  · exact fun x _ z _ h ↦ Sym2.congr_right.mp h

/-- The engine applied to the edge weight `y^{-e(S)}` of a loopless graph of maximum degree six
with `|y| = 1`: nonvanishing and the ratio bound for every finite vertex set `Λ`. -/
theorem exAF_zf_gas_main (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ v : V, (E.filter fun e ↦ v ∈ e).card ≤ 6) (y : ℂ) (hy : ‖y‖ = 1)
    (Λ : Finset V) (a : V → ℂ) (ha : ∀ v, ‖a v‖ ≤ 1 / 34) :
    exAF_zf_Z (fun S ↦ y⁻¹ ^ exAF_edgesIn E S) Λ a ≠ 0 ∧ ∀ v, v ∉ Λ →
      ‖a v * 1 * exAF_zf_Z (fun S ↦ y⁻¹ ^ exAF_edgesIn E S) Λ
        fun x ↦ (if s(v, x) ∈ E then y⁻¹ else 1) * a x‖ ≤
        1 / 34 * (13 / 11) ^ 6 * ‖exAF_zf_Z (fun S ↦ y⁻¹ ^ exAF_edgesIn E S) Λ a‖ := by
  refine exAF_zf_main (fun S ↦ y⁻¹ ^ exAF_edgesIn E S) (fun _ ↦ 1)
    (fun v x ↦ if s(v, x) ∈ E then y⁻¹ else 1) ?_ (exAF_zf_gas_insert E hE y) ?_ ?_
    (exAF_zf_gas_deg E hdeg y) Λ a ha
  · simp only [exAF_zf_edgesIn_empty, pow_zero]
  · intro v
    rw [norm_one]
  · intro v x
    split_ifs
    · rw [norm_inv, hy, inv_one]
    · exact norm_one

/-- The polynomial `Q^mag` is the abstract gas sum of the edge weight over all vertices. -/
theorem exAF_zf_gas_eq (E : Finset (Sym2 V)) (y : ℂ) (a : V → ℂ) :
    exAF_gas E y a = exAF_zf_Z (fun S ↦ y⁻¹ ^ exAF_edgesIn E S) univ a := by
  unfold exAF_gas exAF_gasW exAF_zf_Z
  rw [Finset.powerset_univ]
  exact Finset.sum_congr rfl fun S _ ↦ mul_comm _ _

/-- The deletion polynomial of `v` is the abstract gas sum over the vertices other than `v`. -/
theorem exAF_zf_gasFree_eq (E : Finset (Sym2 V)) (y : ℂ) (a : V → ℂ) (v : V) :
    exAF_gasFree E y a v = exAF_zf_Z (fun S ↦ y⁻¹ ^ exAF_edgesIn E S) (univ.erase v) a := by
  unfold exAF_gasFree exAF_gasW exAF_zf_Z
  have h : univ.filter (fun S : Finset V ↦ v ∉ S) = (univ.erase v).powerset := by
    ext S
    simp [Finset.subset_erase]
  rw [h]
  exact Finset.sum_congr rfl fun S _ ↦ mul_comm _ _

/-- The occupied contribution of `v`, written with the abstract weight. -/
theorem exAF_zf_gasOcc_eq (E : Finset (Sym2 V)) (y : ℂ) (a : V → ℂ) (v : V) :
    exAF_gasOcc E y a v = ∑ S ∈ (univ : Finset V).powerset.filter (fun S ↦ v ∈ S),
      (fun S ↦ y⁻¹ ^ exAF_edgesIn E S) S * ∏ x ∈ S, a x := by
  unfold exAF_gasOcc exAF_gasW
  rw [Finset.powerset_univ]
  exact Finset.sum_congr rfl fun S _ ↦ mul_comm _ _

/-- **(ons:zero-free-field), tex 3918-3922 (J101).** On a finite simple graph of maximum degree
six, with `|y| = 1` and vertex activities `|a_v| ≤ 1/34` (the paper's `a_v = y³ t_v`), the
polynomial `Q^mag` is nonzero; it is the deletion polynomial of `v` plus the occupied
contribution; the deletion polynomial is nonzero; the ratio `R_v` of the contributions with `v`
occupied to those with `v` unoccupied obeys `|R_v| ≤ (1/34)(13/11)^6 < 1/12`; and the occupation
ratio `R_v/(1 + R_v)` is at most `1/11` in modulus (tex 3939). -/
theorem exAF_zero_free (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ v : V, (E.filter fun e ↦ v ∈ e).card ≤ 6) (y : ℂ) (hy : ‖y‖ = 1)
    (a : V → ℂ) (ha : ∀ v, ‖a v‖ ≤ 1 / 34) :
    exAF_gas E y a ≠ 0 ∧ (1 / 34 * (13 / 11) ^ 6 : ℝ) < 1 / 12 ∧
    ∀ v : V, exAF_gas E y a = exAF_gasFree E y a v + exAF_gasOcc E y a v ∧
      exAF_gasFree E y a v ≠ 0 ∧
      ‖exAF_gasOcc E y a v / exAF_gasFree E y a v‖ ≤ 1 / 34 * (13 / 11) ^ 6 ∧
      ‖exAF_gasOcc E y a v / exAF_gas E y a‖ ≤ 1 / 11 := by
  have hy1 : ‖y⁻¹‖ = 1 := by rw [norm_inv, hy, inv_one]
  have hgas := exAF_zf_gas_eq E y a
  have hgas_ne : exAF_gas E y a ≠ 0 := by
    rw [hgas]
    exact (exAF_zf_gas_main E hE hdeg y hy univ a ha).1
  refine ⟨hgas_ne, exAF_zf_eps_lt, fun v ↦ ?_⟩
  have hfree := exAF_zf_gasFree_eq E y a v
  have hmainV := exAF_zf_gas_main E hE hdeg y hy (univ.erase v) a ha
  have hfree_ne : exAF_gasFree E y a v ≠ 0 := by
    rw [hfree]
    exact hmainV.1
  have hv0 : v ∉ (univ : Finset V).erase v := Finset.notMem_erase v univ
  have hocc := exAF_zf_occupied_eq (fun S ↦ y⁻¹ ^ exAF_edgesIn E S) (fun _ ↦ 1)
    (fun v x ↦ if s(v, x) ∈ E then y⁻¹ else 1) (exAF_zf_gas_insert E hE y) (univ.erase v) a v hv0
  rw [Finset.insert_erase (Finset.mem_univ v)] at hocc
  refine ⟨?_, hfree_ne, ?_, ?_⟩
  · unfold exAF_gas exAF_gasFree exAF_gasOcc
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not univ (fun S : Finset V ↦ v ∈ S) _).symm
  · rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hfree_ne), exAF_zf_gasOcc_eq, hocc, hfree]
    exact hmainV.2 v hv0
  · rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hgas_ne), exAF_zf_gasOcc_eq, hgas]
    refine exAF_zf_occupied (fun S ↦ y⁻¹ ^ exAF_edgesIn E S) (fun _ ↦ 1)
      (fun v x ↦ if s(v, x) ∈ E then y⁻¹ else 1) ?_ (exAF_zf_gas_insert E hE y) ?_ ?_
      (exAF_zf_gas_deg E hdeg y) univ a ha v (Finset.mem_univ v)
    · simp only [exAF_zf_edgesIn_empty, pow_zero]
    · intro u
      rw [norm_one]
    · intro u x
      split_ifs
      · exact hy1
      · exact norm_one

/-- **The density bound** (tex 3939, J105, first claim). On a finite simple graph of maximum
degree six with `N` vertices, `|y| = 1` and `|a_v| ≤ 1/34`:
`|Σ_S |S| (∏_{v ∈ S} a_v) y^{-e(S)} / (N Q^mag)| ≤ 1/11`. For equal activities `a_v = y³ ζ` the
quotient is `ρ = (ζ/N) ∂_ζ log Q^mag`, so `|ρ(y, ζ)| ≤ 1/11` for `|y| = 1`, `|ζ| ≤ 1/34`. -/
theorem exAF_gas_density (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ v : V, (E.filter fun e ↦ v ∈ e).card ≤ 6) (y : ℂ) (hy : ‖y‖ = 1)
    (a : V → ℂ) (ha : ∀ v, ‖a v‖ ≤ 1 / 34) :
    ‖(∑ S : Finset V, (S.card : ℂ) * exAF_gasW E y a S) /
      ((Fintype.card V : ℂ) * exAF_gas E y a)‖ ≤ 1 / 11 := by
  have hy1 : ‖y⁻¹‖ = 1 := by rw [norm_inv, hy, inv_one]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · rw [h0, Nat.cast_zero, zero_mul, div_zero, norm_zero]
    norm_num
  · have hgas := exAF_zf_gas_eq E y a
    have hgas_ne : exAF_gas E y a ≠ 0 := by
      rw [hgas]
      exact (exAF_zf_gas_main E hE hdeg y hy univ a ha).1
    have hden := exAF_zf_density (fun S ↦ y⁻¹ ^ exAF_edgesIn E S) (fun _ ↦ 1)
      (fun v x ↦ if s(v, x) ∈ E then y⁻¹ else 1)
      (by simp only [exAF_zf_edgesIn_empty, pow_zero]) (exAF_zf_gas_insert E hE y)
      (fun _ ↦ by rw [norm_one])
      (fun u x ↦ by
        split_ifs
        · exact hy1
        · exact norm_one)
      (exAF_zf_gas_deg E hdeg y) univ a ha
    rw [Finset.powerset_univ, Finset.card_univ, ← hgas] at hden
    have hsum : ∑ S : Finset V, (S.card : ℂ) * exAF_gasW E y a S =
        ∑ S : Finset V, (S.card : ℂ) * (y⁻¹ ^ exAF_edgesIn E S * ∏ x ∈ S, a x) :=
      Finset.sum_congr rfl fun S _ ↦ by rw [exAF_gasW, mul_comm (∏ v ∈ S, a v)]
    have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast hpos
    rw [hsum, norm_div, norm_mul, Complex.norm_natCast,
      div_le_iff₀ (mul_pos hN (norm_pos_iff.mpr hgas_ne))]
    calc _ ≤ (Fintype.card V : ℝ) / 11 * ‖exAF_gas E y a‖ := hden
      _ = 1 / 11 * ((Fintype.card V : ℝ) * ‖exAF_gas E y a‖) := by ring

/-- On a simple graph of maximum degree six a set `S` of vertices contains at most `3|S|`
edges. -/
theorem exAF_edgesIn_le (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ v : V, (E.filter fun e ↦ v ∈ e).card ≤ 6) (S : Finset V) :
    exAF_edgesIn E S ≤ 3 * S.card := by
  unfold exAF_edgesIn
  have h := Finset.card_mul_le_card_mul (s := E.filter fun e ↦ ∀ a ∈ e, a ∈ S) (t := S)
    (fun e v ↦ v ∈ e) (m := 2) (n := 6) ?_ ?_
  · omega
  · intro e he
    obtain ⟨heE, hin⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := fun h ↦ hE _ heE (Sym2.mk_isDiag_iff.mpr h)
      have hsub : ({a, b} : Finset V) ⊆ S.bipartiteAbove (fun e v ↦ v ∈ e) s(a, b) := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_bipartiteAbove, Sym2.mem_iff]
        exact ⟨hin x (Sym2.mem_iff.mpr hx), hx⟩
      calc 2 = ({a, b} : Finset V).card := (Finset.card_pair hab).symm
        _ ≤ _ := Finset.card_le_card hsub
  · intro v _
    refine le_trans (Finset.card_le_card ?_) (hdeg v)
    intro e he
    obtain ⟨he1, he2⟩ := (Finset.mem_bipartiteBelow _).mp he
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he1).1, he2⟩

/-- With equal activities `a_v = y³ t`, the polynomial `Q^mag` of a simple graph of maximum degree
six is `Σ_S t^{|S|} y^{3|S| - e(S)}`, the form of (ons:field-partition) and (ons:root-polynomial)
(`y ≠ 0`). -/
theorem exAF_gas_uniform (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ v : V, (E.filter fun e ↦ v ∈ e).card ≤ 6) (y : ℂ) (hy : y ≠ 0) (t : ℂ) :
    exAF_gas E y (fun _ ↦ y ^ 3 * t) =
      ∑ S : Finset V, t ^ S.card * y ^ (3 * S.card - exAF_edgesIn E S) := by
  unfold exAF_gas exAF_gasW
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hle := exAF_edgesIn_le E hE hdeg S
  rw [Finset.prod_const, mul_pow, pow_sub₀ y hy hle, inv_pow, ← pow_mul]
  ring

end graph

end Ising3D
