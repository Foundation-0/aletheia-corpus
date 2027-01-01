import Ising.PaperII.Moments.Recovery.ZeroFree

/-!
# Paper II, stage P2K: the zero-free disk with a contracting pair factor

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), appendix B.2
(`appendices/B-integer-reconstruction.tex`), first proof of Lemma `lem:ratioheight` (l.127-152,
audit B.16, B.17).

The lattice gas of a finite graph with vertex activities `λ_v` and the factor `q = y⁻¹` for every
occupied pair of neighbours is the library's `exAF_gas E y λ = Σ_S (∏_{v ∈ S} λ_v) y^{-e(S)}`
(the paper's `P_G(λ)`); `exAF_gasOcc`, `exAF_gasFree` are the contributions with `v` occupied and
unoccupied, so that `𝓡_v = exAF_gasOcc E y λ v / exAF_gasFree E y λ v`.

The induction on the number of vertices is carried out once, with general constants: if every pair
factor different from `1` has modulus at most `κ ≤ 1`, every vertex has at most `Δ` neighbours,
all activities have modulus at most `a`, and

`a ((1 + κ R)/(1 - R))^Δ ≤ R`, `0 ≤ R < 1`,

then the partition function is nonzero and every occupation ratio has modulus at most `R`
(`p2K_zf_main` for an abstract insertion weight, `p2K_gas_zero_free` for a graph of maximum
degree `Δ`). The paper's constants are `Δ = 6`, `κ = 2/3`, `a = 1/32`, `R = 1/16`, with
`(1 + κR)/(1 - R) = 10/9` (`p2K_zero_free_six`, `p2K_ratio_regular`).

The abstract form allows a different factor on every edge (needed for directional couplings).
-/

set_option autoImplicit false

namespace Ising3D

open Finset

section engine

variable {V : Type*} [DecidableEq V]

/-- The inductive statement for one vertex set `Λ`: for all activities in the polydisc
`|t_x| ≤ a`, `Z(Λ; t) ≠ 0` and for every `v ∉ Λ` the occupied contribution `t_v g_v Z(Λ; c_v · t)`
is at most `R |Z(Λ; t)|` in modulus. -/
def p2K_zf_good (W : Finset V → ℂ) (g : V → ℂ) (c : V → V → ℂ) (a R : ℝ) (Λ : Finset V) : Prop :=
  ∀ t : V → ℂ, (∀ x, ‖t x‖ ≤ a) → exAF_zf_Z W Λ t ≠ 0 ∧ ∀ v, v ∉ Λ →
    ‖t v * g v * exAF_zf_Z W Λ fun x ↦ c v x * t x‖ ≤ R * ‖exAF_zf_Z W Λ t‖

/-- If `|O| ≤ R |A|` then `(1 - R)|A| ≤ |A + O|`. -/
theorem p2K_zf_norm_add_ge (A O : ℂ) (R : ℝ) (h : ‖O‖ ≤ R * ‖A‖) :
    (1 - R) * ‖A‖ ≤ ‖A + O‖ := by
  have h2 : ‖A‖ ≤ ‖A + O‖ + ‖O‖ := by
    have h3 := norm_sub_le (A + O) O
    rwa [add_sub_cancel_right] at h3
  linarith

/-- If `|O| ≤ R |A|` and `|k| ≤ κ` then `|A + k O| ≤ (1 + κR)|A|`. -/
theorem p2K_zf_norm_add_le (A O k : ℂ) (κ R : ℝ) (hκ : 0 ≤ κ) (hk : ‖k‖ ≤ κ)
    (h : ‖O‖ ≤ R * ‖A‖) : ‖A + k * O‖ ≤ (1 + κ * R) * ‖A‖ := by
  have h2 : ‖A + k * O‖ ≤ ‖A‖ + ‖k * O‖ := norm_add_le _ _
  have h3 : ‖k * O‖ ≤ κ * (R * ‖A‖) := by
    rw [norm_mul]
    exact mul_le_mul hk h (norm_nonneg _) hκ
  linarith

/-- **The bound on one factor of the product (eq:vertex-ratio)** (App. B l.140-144): if
`|r| ≤ R < 1` and `|q| ≤ κ`, then `|(1 + q r)/(1 + r)| ≤ (1 + κR)/(1 - R)`. -/
theorem p2K_factor_le (q r : ℂ) (κ R : ℝ) (hκ : 0 ≤ κ) (hR1 : R < 1) (hq : ‖q‖ ≤ κ)
    (hr : ‖r‖ ≤ R) : ‖(1 + q * r) / (1 + r)‖ ≤ (1 + κ * R) / (1 - R) := by
  have h1 := p2K_zf_norm_add_ge 1 r R (by simpa using hr)
  have h2 := p2K_zf_norm_add_le 1 r q κ R hκ hq (by simpa using hr)
  rw [norm_one, mul_one] at h1 h2
  rw [norm_div]
  have hR0 : 0 ≤ R := (norm_nonneg r).trans hr
  exact div_le_div₀ (by positivity) h2 (by linarith) h1

/-- The paper's value of the factor bound: `(1 + (2/3)(1/16))/(1 - 1/16) = 10/9`. -/
theorem p2K_factor_six : (1 + 2 / 3 * (1 / 16) : ℝ) / (1 - 1 / 16) = 10 / 9 := by norm_num

/-- The paper's closing inequality `(1/32)(10/9)^6 < 1/16` (App. B l.146-148). -/
theorem p2K_close_six : (1 / 32 * (10 / 9) ^ 6 : ℝ) < 1 / 16 := by norm_num

/-- **Single-site change.** If the inductive statement holds for `Λ ∖ x`, multiplying the
activity of `x ∈ Λ` by a number of modulus at most `κ` changes `|Z(Λ; s)|` by a factor at most
`(1 + κR)/(1 - R)`. -/
theorem p2K_zf_single (W : Finset V → ℂ) (g : V → ℂ) (c : V → V → ℂ)
    (hins : ∀ (v : V) (S : Finset V), v ∉ S → W (insert v S) = g v * W S * ∏ x ∈ S, c v x)
    (a κ R : ℝ) (hκ : 0 ≤ κ) (hR0 : 0 ≤ R) (hR1 : R < 1)
    (Λ : Finset V) (x : V) (hx : x ∈ Λ) (hgood : p2K_zf_good W g c a R (Λ.erase x))
    (s : V → ℂ) (hs : ∀ z, ‖s z‖ ≤ a) (k : ℂ) (hk : ‖k‖ ≤ κ) :
    ‖exAF_zf_Z W Λ (Function.update s x (k * s x))‖ ≤
      (1 + κ * R) / (1 - R) * ‖exAF_zf_Z W Λ s‖ := by
  have hO := (hgood s hs).2 x (Finset.notMem_erase x Λ)
  rw [exAF_zf_split W g c hins Λ s x hx, exAF_zf_split W g c hins Λ _ x hx]
  have e1 : exAF_zf_Z W (Λ.erase x) (Function.update s x (k * s x)) =
      exAF_zf_Z W (Λ.erase x) s :=
    exAF_zf_Z_congr W _ _ _ fun z hz ↦ Function.update_of_ne (Finset.ne_of_mem_erase hz) _ _
  have e2 : exAF_zf_Z W (Λ.erase x) (fun z ↦ c x z * Function.update s x (k * s x) z) =
      exAF_zf_Z W (Λ.erase x) (fun z ↦ c x z * s z) :=
    exAF_zf_Z_congr W _ _ _ fun z hz ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hz)]
  rw [e1, e2, Function.update_self]
  have h1 := p2K_zf_norm_add_ge _ _ R hO
  have h2 := p2K_zf_norm_add_le _ _ k κ R hκ hk hO
  have e3 : k * s x * g x * exAF_zf_Z W (Λ.erase x) (fun z ↦ c x z * s z) =
      k * (s x * g x * exAF_zf_Z W (Λ.erase x) (fun z ↦ c x z * s z)) := by ring
  rw [e3]
  refine h2.trans ?_
  have h3 : 0 < 1 - R := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h3, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rwa [mul_comm]

/-- **Multi-site change.** If the inductive statement holds for all `Λ ∖ x`, multiplying the
activities of the vertices of `M ⊆ Λ` by numbers of modulus at most `κ ≤ 1` changes `|Z(Λ; t)|`
by a factor at most `((1 + κR)/(1 - R))^{|M|}`: the telescoping product of (eq:vertex-ratio). -/
theorem p2K_zf_multi (W : Finset V → ℂ) (g : V → ℂ) (c : V → V → ℂ)
    (hins : ∀ (v : V) (S : Finset V), v ∉ S → W (insert v S) = g v * W S * ∏ x ∈ S, c v x)
    (a κ R : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hR0 : 0 ≤ R) (hR1 : R < 1)
    (Λ : Finset V) (hgood : ∀ x ∈ Λ, p2K_zf_good W g c a R (Λ.erase x))
    (k : V → ℂ) (M : Finset V) (hM : M ⊆ Λ) (hk : ∀ x ∈ M, ‖k x‖ ≤ κ)
    (t : V → ℂ) (ht : ∀ x, ‖t x‖ ≤ a) :
    ‖exAF_zf_Z W Λ (fun x ↦ if x ∈ M then k x * t x else t x)‖ ≤
      ((1 + κ * R) / (1 - R)) ^ M.card * ‖exAF_zf_Z W Λ t‖ := by
  have hpos : 0 ≤ (1 + κ * R) / (1 - R) := by
    have : 0 < 1 - R := by linarith
    positivity
  induction M using Finset.induction_on with
  | empty => simp
  | insert m M hm ih =>
    have hmΛ : m ∈ Λ := hM (Finset.mem_insert_self m M)
    have ih2 := ih ((Finset.subset_insert m M).trans hM)
      fun x hx ↦ hk x (Finset.mem_insert_of_mem hx)
    have hs_le : ∀ z, ‖(fun x ↦ if x ∈ M then k x * t x else t x) z‖ ≤ a := by
      intro z
      by_cases hz : z ∈ M
      · simp only [hz, ↓reduceIte, norm_mul]
        have h1 := (hk z (Finset.mem_insert_of_mem hz)).trans hκ1
        exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (ht z)
      · simp only [hz, ↓reduceIte]
        exact ht z
    have key : (fun x ↦ if x ∈ insert m M then k x * t x else t x) =
        Function.update (fun x ↦ if x ∈ M then k x * t x else t x) m
          (k m * (fun x ↦ if x ∈ M then k x * t x else t x) m) := by
      funext x
      by_cases hxm : x = m
      · subst hxm
        simp [hm]
      · simp [hxm]
    rw [key, Finset.card_insert_of_notMem hm, pow_succ]
    have h1 := p2K_zf_single W g c hins a κ R hκ hR0 hR1 Λ m hmΛ (hgood m hmΛ) _ hs_le (k m)
      (hk m (Finset.mem_insert_self m M))
    calc _ ≤ (1 + κ * R) / (1 - R) *
          ‖exAF_zf_Z W Λ (fun x ↦ if x ∈ M then k x * t x else t x)‖ := h1
      _ ≤ (1 + κ * R) / (1 - R) *
          (((1 + κ * R) / (1 - R)) ^ M.card * ‖exAF_zf_Z W Λ t‖) := by gcongr
      _ = _ := by ring

/-- **The zero-free disk, abstract form** (App. B l.134-151, audit B.17). Let the weight `W`
satisfy `W ∅ = 1` and the insertion property `W (insert v S) = g v · W S · ∏_{x ∈ S} c v x`, with
`|g v| ≤ 1`, and for every `v` at most `Δ` vertices `x` with `c v x ≠ 1`, all of them with
`|c v x| ≤ κ ≤ 1`. If `a ((1 + κR)/(1 - R))^Δ ≤ R`, `0 ≤ R < 1`, and `|t_x| ≤ a` for all `x`, then
`Z(Λ; t) ≠ 0` and, for `v ∉ Λ`, the occupied contribution of `v` to `Z(insert v Λ; t)` is at most
`R` times the unoccupied contribution `Z(Λ; t)`. Induction on the number of vertices. -/
theorem p2K_zf_main (W : Finset V → ℂ) (g : V → ℂ) (c : V → V → ℂ) (hW0 : W ∅ = 1)
    (hins : ∀ (v : V) (S : Finset V), v ∉ S → W (insert v S) = g v * W S * ∏ x ∈ S, c v x)
    (hg : ∀ v, ‖g v‖ ≤ 1) (a κ R : ℝ) (Δ : ℕ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hR0 : 0 ≤ R)
    (hR1 : R < 1) (hc : ∀ v x, c v x ≠ 1 → ‖c v x‖ ≤ κ)
    (hdeg : ∀ (v : V) (Λ : Finset V), (Λ.filter fun x ↦ c v x ≠ 1).card ≤ Δ)
    (hclose : a * ((1 + κ * R) / (1 - R)) ^ Δ ≤ R) (Λ : Finset V) :
    p2K_zf_good W g c a R Λ := by
  have hF1 : 1 ≤ (1 + κ * R) / (1 - R) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  induction Λ using Finset.strongInduction with
  | H Λ ih =>
    intro t ht
    have hne : exAF_zf_Z W Λ t ≠ 0 := by
      rcases Λ.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp [exAF_zf_Z, hW0]
      · rw [exAF_zf_split W g c hins Λ t x hx]
        obtain ⟨hA, hO⟩ := ih (Λ.erase x) (Finset.erase_ssubset hx) t ht
        have h1 := p2K_zf_norm_add_ge _ _ R (hO x (Finset.notMem_erase x Λ))
        intro h0
        rw [h0, norm_zero] at h1
        have h2 : 0 < ‖exAF_zf_Z W (Λ.erase x) t‖ := norm_pos_iff.mpr hA
        nlinarith
    refine ⟨hne, fun v _ ↦ ?_⟩
    have ha0 : 0 ≤ a := (norm_nonneg _).trans (ht v)
    have hmul := p2K_zf_multi W g c hins a κ R hκ hκ1 hR0 hR1 Λ
      (fun x hx ↦ ih _ (Finset.erase_ssubset hx)) (c v)
      (Λ.filter fun x ↦ c v x ≠ 1) (Finset.filter_subset _ _)
      (fun x hx ↦ hc v x (Finset.mem_filter.mp hx).2) t ht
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
    have hpow : ((1 + κ * R) / (1 - R)) ^ (Λ.filter fun x ↦ c v x ≠ 1).card ≤
        ((1 + κ * R) / (1 - R)) ^ Δ := pow_le_pow_right₀ hF1 (hdeg v Λ)
    have hZ := norm_nonneg (exAF_zf_Z W Λ t)
    calc _ ≤ a * 1 * (((1 + κ * R) / (1 - R)) ^ Δ * ‖exAF_zf_Z W Λ t‖) := by
          gcongr
          · exact ht v
          · exact hg v
          · exact hmul.trans (mul_le_mul_of_nonneg_right hpow hZ)
      _ = a * ((1 + κ * R) / (1 - R)) ^ Δ * ‖exAF_zf_Z W Λ t‖ := by ring
      _ ≤ R * ‖exAF_zf_Z W Λ t‖ := mul_le_mul_of_nonneg_right hclose hZ

/-- **The occupation probability, abstract form.** If the inductive statement holds for every
vertex set, then for `v ∈ Λ` the sets containing `v` contribute at most `R/(1 - R) |Z(Λ; t)|`:
this is the bound for `𝓡_v/(1 + 𝓡_v)`. -/
theorem p2K_zf_occupied (W : Finset V → ℂ) (g : V → ℂ) (c : V → V → ℂ)
    (hins : ∀ (v : V) (S : Finset V), v ∉ S → W (insert v S) = g v * W S * ∏ x ∈ S, c v x)
    (a R : ℝ) (hR0 : 0 ≤ R) (hR1 : R < 1) (hgood : ∀ Λ, p2K_zf_good W g c a R Λ)
    (Λ : Finset V) (t : V → ℂ) (ht : ∀ x, ‖t x‖ ≤ a) (v : V) (hv : v ∈ Λ) :
    ‖∑ S ∈ Λ.powerset.filter (fun S ↦ v ∈ S), W S * ∏ x ∈ S, t x‖ ≤
      R / (1 - R) * ‖exAF_zf_Z W Λ t‖ := by
  have hv0 : v ∉ Λ.erase v := Finset.notMem_erase v Λ
  have h1 := exAF_zf_occupied_eq W g c hins (Λ.erase v) t v hv0
  rw [Finset.insert_erase hv] at h1
  rw [h1, exAF_zf_split W g c hins Λ t v hv]
  have hO := (hgood (Λ.erase v) t ht).2 v hv0
  have h2 := p2K_zf_norm_add_ge _ _ R hO
  refine hO.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hR0
  rwa [mul_comm]

/-- **The density bound, abstract form.** If the inductive statement holds for every vertex set,
then `|Σ_{S ⊆ Λ} |S| W(S) ∏_{x ∈ S} t_x| ≤ |Λ| R/(1 - R) |Z(Λ; t)|`: the size-weighted sum is the
sum over `v ∈ Λ` of the contributions of the sets containing `v`. For equal activities the left
side is `DZ`, `D = t ∂_t`. -/
theorem p2K_zf_density (W : Finset V → ℂ) (g : V → ℂ) (c : V → V → ℂ)
    (hins : ∀ (v : V) (S : Finset V), v ∉ S → W (insert v S) = g v * W S * ∏ x ∈ S, c v x)
    (a R : ℝ) (hR0 : 0 ≤ R) (hR1 : R < 1) (hgood : ∀ Λ, p2K_zf_good W g c a R Λ)
    (Λ : Finset V) (t : V → ℂ) (ht : ∀ x, ‖t x‖ ≤ a) :
    ‖∑ S ∈ Λ.powerset, (S.card : ℂ) * (W S * ∏ x ∈ S, t x)‖ ≤
      (Λ.card : ℝ) * (R / (1 - R)) * ‖exAF_zf_Z W Λ t‖ := by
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
    _ ≤ ∑ _v ∈ Λ, R / (1 - R) * ‖exAF_zf_Z W Λ t‖ :=
        Finset.sum_le_sum fun v hv ↦
          p2K_zf_occupied W g c hins a R hR0 hR1 hgood Λ t ht v hv
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

end engine

section graph

variable {V : Type*} [DecidableEq V]

/-- On a graph in which every vertex meets at most `Δ` edges, every vertex `v` has at most `Δ`
vertices `x` with pair factor `≠ 1`. -/
theorem p2K_gas_deg (E : Finset (Sym2 V)) (Δ : ℕ)
    (hdeg : ∀ v : V, (E.filter fun e ↦ v ∈ e).card ≤ Δ) (q : ℂ) (v : V) (Λ : Finset V) :
    (Λ.filter fun x ↦ (if s(v, x) ∈ E then q else (1 : ℂ)) ≠ 1).card ≤ Δ := by
  refine le_trans (Finset.card_le_card_of_injOn (fun x ↦ s(v, x)) ?_ ?_) (hdeg v)
  · intro x hx
    have hx2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hx3 : s(v, x) ∈ E := by
      by_contra h
      exact hx2 (by simp only [h, ↓reduceIte])
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hx3, Sym2.mem_mk_left v x⟩)
  · exact fun x _ z _ h ↦ Sym2.congr_right.mp h

variable [Fintype V]

/-- The inductive statement for the edge weight `q^{e(S)}`, `q = y⁻¹`, of a finite simple graph
of maximum degree `Δ`, for every set of vertices (that is, for every induced subgraph). -/
theorem p2K_gas_good (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (Δ : ℕ)
    (hdeg : ∀ v : V, (E.filter fun e ↦ v ∈ e).card ≤ Δ) (a κ R : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hR0 : 0 ≤ R) (hR1 : R < 1) (hclose : a * ((1 + κ * R) / (1 - R)) ^ Δ ≤ R) (y : ℂ)
    (hy : ‖y⁻¹‖ ≤ κ) (Λ : Finset V) :
    p2K_zf_good (fun S ↦ y⁻¹ ^ exAF_edgesIn E S) (fun _ ↦ 1)
      (fun v x ↦ if s(v, x) ∈ E then y⁻¹ else 1) a R Λ := by
  refine p2K_zf_main _ _ _ ?_ (exAF_zf_gas_insert E hE y) (fun _ ↦ by rw [norm_one]) a κ R Δ
    hκ hκ1 hR0 hR1 ?_ (p2K_gas_deg E Δ hdeg y⁻¹) hclose Λ
  · simp only [exAF_zf_edgesIn_empty, pow_zero]
  · intro v x h
    split_ifs at h ⊢ with h1
    · exact hy
    · exact absurd rfl h

/-- **The zero-free disk for graphs of maximum degree `Δ`** (App. B l.134-151, audit B.17, general
constants). Let `(V, E)` be a finite simple graph of maximum degree at most `Δ`, `q = y⁻¹` with
`|q| ≤ κ ≤ 1`, `0 ≤ R < 1` and `a ((1 + κR)/(1 - R))^Δ ≤ R`. If all vertex activities satisfy
`|λ_v| ≤ a`, then `P_G(λ) ≠ 0`, and for every vertex `v`: `P_G` is the sum of the contributions
with `v` unoccupied and occupied, the former is nonzero, the occupation ratio satisfies
`|𝓡_v| ≤ R`, and `|𝓡_v/(1 + 𝓡_v)| ≤ R/(1 - R)`. -/
theorem p2K_gas_zero_free (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (Δ : ℕ)
    (hdeg : ∀ v : V, (E.filter fun e ↦ v ∈ e).card ≤ Δ) (a κ R : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hR0 : 0 ≤ R) (hR1 : R < 1) (hclose : a * ((1 + κ * R) / (1 - R)) ^ Δ ≤ R) (y : ℂ)
    (hy : ‖y⁻¹‖ ≤ κ) (l : V → ℂ) (hl : ∀ v, ‖l v‖ ≤ a) :
    exAF_gas E y l ≠ 0 ∧
    ∀ v : V, exAF_gas E y l = exAF_gasFree E y l v + exAF_gasOcc E y l v ∧
      exAF_gasFree E y l v ≠ 0 ∧
      ‖exAF_gasOcc E y l v / exAF_gasFree E y l v‖ ≤ R ∧
      ‖exAF_gasOcc E y l v / exAF_gas E y l‖ ≤ R / (1 - R) := by
  have hgood := p2K_gas_good E hE Δ hdeg a κ R hκ hκ1 hR0 hR1 hclose y hy
  have hgas := exAF_zf_gas_eq E y l
  have hgas_ne : exAF_gas E y l ≠ 0 := by
    rw [hgas]
    exact (hgood univ l hl).1
  refine ⟨hgas_ne, fun v ↦ ?_⟩
  have hfree := exAF_zf_gasFree_eq E y l v
  have hmainV := hgood (univ.erase v) l hl
  have hfree_ne : exAF_gasFree E y l v ≠ 0 := by
    rw [hfree]
    exact hmainV.1
  have hv0 : v ∉ (univ : Finset V).erase v := Finset.notMem_erase v univ
  have hocc := exAF_zf_occupied_eq (fun S ↦ y⁻¹ ^ exAF_edgesIn E S) (fun _ ↦ 1)
    (fun v x ↦ if s(v, x) ∈ E then y⁻¹ else 1) (exAF_zf_gas_insert E hE y) (univ.erase v) l v hv0
  rw [Finset.insert_erase (Finset.mem_univ v)] at hocc
  refine ⟨?_, hfree_ne, ?_, ?_⟩
  · unfold exAF_gas exAF_gasFree exAF_gasOcc
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not univ (fun S : Finset V ↦ v ∈ S) _).symm
  · rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hfree_ne), exAF_zf_gasOcc_eq, hocc, hfree]
    exact hmainV.2 v hv0
  · rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hgas_ne), exAF_zf_gasOcc_eq, hgas]
    exact p2K_zf_occupied _ _ _ (exAF_zf_gas_insert E hE y) a R hR0 hR1 hgood univ l hl v
      (Finset.mem_univ v)

/-- **The density bound for graphs of maximum degree `Δ`** (App. B l.153-157, general constants):
under the hypotheses of `p2K_gas_zero_free`,
`|Σ_S |S| (∏_{v ∈ S} λ_v) q^{e(S)}| ≤ |V| R/(1 - R) |P_G(λ)|`. -/
theorem p2K_gas_density (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (Δ : ℕ)
    (hdeg : ∀ v : V, (E.filter fun e ↦ v ∈ e).card ≤ Δ) (a κ R : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hR0 : 0 ≤ R) (hR1 : R < 1) (hclose : a * ((1 + κ * R) / (1 - R)) ^ Δ ≤ R) (y : ℂ)
    (hy : ‖y⁻¹‖ ≤ κ) (l : V → ℂ) (hl : ∀ v, ‖l v‖ ≤ a) :
    ‖∑ S : Finset V, (S.card : ℂ) * exAF_gasW E y l S‖ ≤
      (Fintype.card V : ℝ) * (R / (1 - R)) * ‖exAF_gas E y l‖ := by
  have hgood := p2K_gas_good E hE Δ hdeg a κ R hκ hκ1 hR0 hR1 hclose y hy
  have hden := p2K_zf_density _ _ _ (exAF_zf_gas_insert E hE y) a R hR0 hR1 hgood univ l hl
  rw [Finset.powerset_univ, Finset.card_univ, ← exAF_zf_gas_eq] at hden
  have hsum : ∑ S : Finset V, (S.card : ℂ) * exAF_gasW E y l S =
      ∑ S : Finset V, (S.card : ℂ) * (y⁻¹ ^ exAF_edgesIn E S * ∏ x ∈ S, l x) :=
    Finset.sum_congr rfl fun S _ ↦ by rw [exAF_gasW, mul_comm (∏ v ∈ S, l v)]
  rw [hsum]
  exact hden

/-- **(eq:vertex-split) in the notation of this file.** The contribution of the sets containing
`v` is `λ_v` times the partition function of `G - v` (the sets avoiding `v`) with the activities of
the neighbours of `v` multiplied by `q = y⁻¹`; hence
`𝓡_v = λ_v P_{G-v}(λ^{(d_v+1)})/P_{G-v}(λ^{(1)})`. -/
theorem p2K_vertex_split (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (y : ℂ) (l : V → ℂ)
    (v : V) :
    exAF_gas E y l = exAF_gasFree E y l v + exAF_gasOcc E y l v ∧
      exAF_gasOcc E y l v =
        l v * exAF_gasFree E y (fun x ↦ (if s(v, x) ∈ E then y⁻¹ else 1) * l x) v := by
  constructor
  · unfold exAF_gas exAF_gasFree exAF_gasOcc
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not univ (fun S : Finset V ↦ v ∈ S) _).symm
  · have hocc := exAF_zf_occupied_eq (fun S ↦ y⁻¹ ^ exAF_edgesIn E S) (fun _ ↦ 1)
      (fun v x ↦ if s(v, x) ∈ E then y⁻¹ else 1) (exAF_zf_gas_insert E hE y) (univ.erase v) l v
      (Finset.notMem_erase v univ)
    rw [Finset.insert_erase (Finset.mem_univ v)] at hocc
    rw [exAF_zf_gasOcc_eq, hocc, exAF_zf_gasFree_eq, mul_one]

/-! ### The paper's constants -/

/-- **The shifted activities** (App. B l.128-133, audit B.16): for `|y| = 3/2`, `|t| ≤ 1/108`,
`q = y⁻¹` (so `|q| = 2/3`) and every `p ≥ 0`, the shifted activity `λ = t y³ q^p` of
(eq:shifted-activities) satisfies `|λ| = |t| |y|³ |q|^p ≤ 1/32`. -/
theorem p2K_shifted_activity (y t : ℂ) (hy : ‖y‖ = 3 / 2) (ht : ‖t‖ ≤ 1 / 108) (p : ℕ) :
    ‖y⁻¹‖ = 2 / 3 ∧ ‖t * y ^ 3 * y⁻¹ ^ p‖ = ‖t‖ * ‖y‖ ^ 3 * ‖y⁻¹‖ ^ p ∧
      ‖t * y ^ 3 * y⁻¹ ^ p‖ ≤ 1 / 32 := by
  have hq : ‖y⁻¹‖ = 2 / 3 := by rw [norm_inv, hy]; norm_num
  refine ⟨hq, by rw [norm_mul, norm_mul, norm_pow, norm_pow], ?_⟩
  rw [norm_mul, norm_mul, norm_pow, norm_pow, hq, hy]
  have h1 : (2 / 3 : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : ‖t‖ * (3 / 2) ^ 3 ≤ 1 / 32 := by linarith
  calc ‖t‖ * (3 / 2) ^ 3 * (2 / 3) ^ p ≤ 1 / 32 * 1 := by gcongr
    _ = 1 / 32 := mul_one _

/-- **The zero-free disk and the occupation ratios, the paper's constants** (App. B l.134-151,
audit B.17). Let `(V, E)` be a finite simple graph of maximum degree at most six, `|y| = 3/2` and
`|λ_v| ≤ 1/32` for all `v` (by `p2K_shifted_activity` this covers all the activities
(eq:shifted-activities) with `|t| ≤ 1/108`). Then `P_G(λ) ≠ 0`, and for every vertex `v` the
polynomial splits into the parts with `v` unoccupied and occupied, the unoccupied part is nonzero
(so that `𝓡_v` is regular), `|𝓡_v| ≤ 1/16`, and `|𝓡_v/(1 + 𝓡_v)| ≤ 1/15`. -/
theorem p2K_zero_free_six (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ v : V, (E.filter fun e ↦ v ∈ e).card ≤ 6) (y : ℂ) (hy : ‖y‖ = 3 / 2)
    (l : V → ℂ) (hl : ∀ v, ‖l v‖ ≤ 1 / 32) :
    exAF_gas E y l ≠ 0 ∧
    ∀ v : V, exAF_gas E y l = exAF_gasFree E y l v + exAF_gasOcc E y l v ∧
      exAF_gasFree E y l v ≠ 0 ∧
      ‖exAF_gasOcc E y l v / exAF_gasFree E y l v‖ ≤ 1 / 16 ∧
      ‖exAF_gasOcc E y l v / exAF_gas E y l‖ ≤ 1 / 15 := by
  have hq : ‖y⁻¹‖ ≤ 2 / 3 := by rw [norm_inv, hy]; norm_num
  have h := p2K_gas_zero_free E hE 6 hdeg (1 / 32) (2 / 3) (1 / 16) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) y hq l hl
  refine ⟨h.1, fun v ↦ ⟨(h.2 v).1, (h.2 v).2.1, (h.2 v).2.2.1, (h.2 v).2.2.2.trans ?_⟩⟩
  norm_num

/-- The lattice-gas polynomial of a graph with activities depending analytically on a parameter
is analytic in the parameter, and so are its occupied and unoccupied parts. -/
theorem p2K_gas_analyticAt (E : Finset (Sym2 V)) (y : ℂ) (l : ℂ → V → ℂ) (t₀ : ℂ)
    (hl : ∀ v, AnalyticAt ℂ (fun t ↦ l t v) t₀) (v : V) :
    AnalyticAt ℂ (fun t ↦ exAF_gas E y (l t)) t₀ ∧
      AnalyticAt ℂ (fun t ↦ exAF_gasOcc E y (l t) v) t₀ ∧
      AnalyticAt ℂ (fun t ↦ exAF_gasFree E y (l t) v) t₀ := by
  have hW : ∀ S : Finset V, AnalyticAt ℂ (fun t ↦ exAF_gasW E y (l t) S) t₀ := fun S ↦
    (Finset.analyticAt_fun_prod S fun u _ ↦ hl u).mul analyticAt_const
  exact ⟨Finset.analyticAt_fun_sum _ fun S _ ↦ hW S, Finset.analyticAt_fun_sum _ fun S _ ↦ hW S,
    Finset.analyticAt_fun_sum _ fun S _ ↦ hW S⟩

/-- **"All `𝓡_v` are regular there with `|𝓡_v| ≤ 1/16`"** (App. B l.134-137, audit B.17), as a
statement about functions of `t`: on a finite simple graph of maximum degree at most six, with
`|y| = 3/2` and the shifted activities `λ_i(t) = t y³ q^{p_i}` of (eq:shifted-activities), the
polynomial `P_G` has no zero in `|t| ≤ 1/108`, and every occupation ratio `t ↦ 𝓡_v(t)` is
analytic at every point of this disk, with `|𝓡_v| ≤ 1/16` there. -/
theorem p2K_ratio_regular (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hdeg : ∀ v : V, (E.filter fun e ↦ v ∈ e).card ≤ 6) (y : ℂ) (hy : ‖y‖ = 3 / 2) (p : V → ℕ) :
    (∀ t ∈ Metric.closedBall (0 : ℂ) (1 / 108),
      exAF_gas E y (fun i ↦ t * y ^ 3 * y⁻¹ ^ p i) ≠ 0) ∧
    ∀ v : V,
      AnalyticOnNhd ℂ (fun t ↦ exAF_gasOcc E y (fun i ↦ t * y ^ 3 * y⁻¹ ^ p i) v /
        exAF_gasFree E y (fun i ↦ t * y ^ 3 * y⁻¹ ^ p i) v) (Metric.closedBall 0 (1 / 108)) ∧
      ∀ t ∈ Metric.closedBall (0 : ℂ) (1 / 108),
        ‖exAF_gasOcc E y (fun i ↦ t * y ^ 3 * y⁻¹ ^ p i) v /
          exAF_gasFree E y (fun i ↦ t * y ^ 3 * y⁻¹ ^ p i) v‖ ≤ 1 / 16 := by
  have hmain : ∀ t ∈ Metric.closedBall (0 : ℂ) (1 / 108), _ := fun t ht ↦
    p2K_zero_free_six E hE hdeg y hy (fun i ↦ t * y ^ 3 * y⁻¹ ^ p i)
      fun i ↦ (p2K_shifted_activity y t hy (mem_closedBall_zero_iff.mp ht) (p i)).2.2
  refine ⟨fun t ht ↦ (hmain t ht).1, fun v ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ((hmain t ht).2 v).2.2.1⟩⟩
  have h := p2K_gas_analyticAt E y (fun t i ↦ t * y ^ 3 * y⁻¹ ^ p i) t
    (fun i ↦ (analyticAt_id.mul analyticAt_const).mul analyticAt_const) v
  exact h.2.1.div h.2.2 ((hmain t ht).2 v).2.1

end graph

end Ising3D
