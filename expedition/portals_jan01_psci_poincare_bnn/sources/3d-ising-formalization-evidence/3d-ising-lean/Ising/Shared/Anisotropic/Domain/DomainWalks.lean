import Ising.Shared.Lattice.Clusters.PolymerSumBound
import Ising.Shared.Pressure.Convergence.IsoPolyBridge

/-!
# The isotropic polymer bound of Lemma `aniso:analytic` and Dobrushin's ratio bound

Combined manuscript, appendix "A common high-temperature domain". A connected even bond set
through a site `x` with `e` bonds is the bond set of a closed walk from `x` of length `e` without
immediate reversals (`exists_euler_circuit`); there are at most `6 · 5^{e-2}` such walks and
`e ≥ 4`. Hence, for bond weights `|v_d| ≤ b` and a constant `c ≥ 1` with `5bc < 1`,

`Σ_{γ ∋ x} |w(γ)| c^{|V(γ)| - 1} ≤ 150 b⁴ c³ / (1 - 5bc)`

(`combD_polymer_bound`). A Dobrushin induction (`combD_gas_dobrushin`) turns a polymer bound
`K ≤ 1 - 1/c` into the vertex-deletion ratio bound `|Z_Λ / Z_{Λ∖x} - 1| ≤ K`. With `c = 10/9`
and `b = 11/100` the bound is the manuscript's `d = 14641/189000 < 1/10`.
-/

namespace Ising3D

/-- The non-reversal relation of consecutive steps: `s'` does not undo `s`. -/
def combD_noRev (s s' : Fin 3 × Bool) : Prop := ¬ (s.1 = s'.1 ∧ s.2 ≠ s'.2)

/-- The non-reversal relation is decidable. -/
instance combD_noRev_decidable : DecidableRel combD_noRev := fun s s' ↦ by
  unfold combD_noRev
  infer_instance

/-- Exactly five steps do not reverse a given step. -/
theorem combD_card_noRev (s₀ : Fin 3 × Bool) :
    (Finset.univ.filter fun s ↦ combD_noRev s s₀).card = 5 := by
  revert s₀
  decide

/-- There are at most `6 · 5ⁿ` walks of length `n + 1` without immediate reversals. -/
theorem combD_card_chains_le (n : ℕ) (L : Finset (List (Fin 3 × Bool)))
    (hL : ∀ l ∈ L, l.length = n + 1 ∧ l.IsChain combD_noRev) : L.card ≤ 6 * 5 ^ n := by
  induction n generalizing L with
  | zero =>
    have hinj : Set.InjOn (fun l : List (Fin 3 × Bool) ↦ l.headI) L := by
      intro l hl l' hl' h
      obtain ⟨hlen, -⟩ := hL l hl
      obtain ⟨hlen', -⟩ := hL l' hl'
      match l, l', hlen, hlen' with
      | [a], [a'], _, _ => simpa using h
    calc L.card ≤ (Finset.univ : Finset (Fin 3 × Bool)).card :=
          Finset.card_le_card_of_injOn _ (fun _ _ ↦ Finset.mem_univ _) hinj
      _ = 6 * 5 ^ 0 := by decide
  | succ n ih =>
    have himg : (L.image List.tail).card ≤ 6 * 5 ^ n := by
      refine ih _ fun t ht ↦ ?_
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨hlen, hch⟩ := hL l hl
      exact ⟨by rw [List.length_tail, hlen]; rfl, hch.tail⟩
    have hfib : ∀ t ∈ L.image List.tail, (L.filter fun l ↦ l.tail = t).card ≤ 5 := by
      intro t _
      have hinj : Set.InjOn (fun l : List (Fin 3 × Bool) ↦ l.headI)
          (L.filter fun l ↦ l.tail = t) := by
        intro l hl l' hl' h
        obtain ⟨hlL, rfl⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hl)
        obtain ⟨hlL', ht⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hl')
        obtain ⟨hlen, -⟩ := hL l hlL
        obtain ⟨hlen', -⟩ := hL l' hlL'
        match l, l', hlen, hlen' with
        | a :: u, a' :: u', _, _ =>
          simp only [List.headI_cons, List.tail_cons] at h ht
          rw [h, ht]
      have hmaps : ∀ l ∈ L.filter (fun l ↦ l.tail = t),
          l.headI ∈ Finset.univ.filter fun s ↦ combD_noRev s t.headI := by
        intro l hl
        obtain ⟨hlL, rfl⟩ := Finset.mem_filter.1 hl
        obtain ⟨hlen, hch⟩ := hL l hlL
        match l, hlen, hch with
        | a :: b :: u, _, hch =>
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          exact (List.isChain_cons_cons.1 hch).1
      calc _ ≤ (Finset.univ.filter fun s ↦ combD_noRev s t.headI).card :=
            Finset.card_le_card_of_injOn _ hmaps hinj
        _ = 5 := combD_card_noRev _
    calc L.card ≤ 5 * (L.image List.tail).card := Finset.card_le_mul_card_image L 5 hfib
      _ ≤ 5 * (6 * 5 ^ n) := Nat.mul_le_mul_left _ himg
      _ = 6 * 5 ^ (n + 1) := by ring

/-- Reversing a step negates its displacement. -/
theorem combD_stepVec_flip (s : Fin 3 × Bool) : stepVec (s.1, !s.2) = -stepVec s := by
  obtain ⟨d, _ | _⟩ := s <;> simp [stepVec]

/-- There are at most `6 · 5ⁿ` closed walks of length `n + 2` without immediate reversals: the
first step is determined by the others. -/
theorem combD_card_closed_le (n : ℕ) (L : Finset (List (Fin 3 × Bool)))
    (hL : ∀ l ∈ L, l.length = n + 2 ∧ l.IsChain combD_noRev ∧ (l.map stepVec).sum = 0) :
    L.card ≤ 6 * 5 ^ n := by
  have hinj : Set.InjOn List.tail (L : Set (List (Fin 3 × Bool))) := by
    intro l hl l' hl' h
    obtain ⟨hlen, -, hs⟩ := hL l hl
    obtain ⟨hlen', -, hs'⟩ := hL l' hl'
    match l, l', hlen, hlen' with
    | a :: u, a' :: u', _, _ =>
      simp only [List.tail_cons] at h
      subst h
      simp only [List.map_cons, List.sum_cons] at hs hs'
      have : stepVec a = stepVec a' := by
        rw [eq_neg_of_add_eq_zero_left hs, eq_neg_of_add_eq_zero_left hs']
      rw [stepVec_injective this]
  rw [← Finset.card_image_of_injOn hinj]
  refine combD_card_chains_le n _ fun t ht ↦ ?_
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨hlen, hch, -⟩ := hL l hl
  exact ⟨by rw [List.length_tail, hlen]; rfl, hch.tail⟩

/-- A closed walk without immediate reversals does not have length `2`. -/
theorem combD_length_ne_two {l : List (Fin 3 × Bool)} (hch : l.IsChain combD_noRev)
    (hs : (l.map stepVec).sum = 0) : l.length ≠ 2 := by
  intro hlen
  match l, hlen with
  | [a, a'], _ =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
    have h : stepVec a' = stepVec (a.1, !a.2) := by
      rw [combD_stepVec_flip, eq_neg_of_add_eq_zero_right hs]
    have h' := stepVec_injective h
    apply (List.isChain_cons_cons.1 hch).1
    rw [h']
    exact ⟨rfl, by cases a.2 <;> simp⟩

/-- The weighted count of closed walks without reversals of length at least `4`:
`Σ_l B^{|l|} ≤ 150 B⁴ / (1 - 5B)` for `0 ≤ 5B < 1`. -/
theorem combD_sum_closed_le (B : ℝ) (hB : 0 ≤ B) (hB5 : 5 * B < 1)
    (L : Finset (List (Fin 3 × Bool)))
    (hL : ∀ l ∈ L, 4 ≤ l.length ∧ l.IsChain combD_noRev ∧ (l.map stepVec).sum = 0) :
    ∑ l ∈ L, B ^ l.length ≤ 150 * B ^ 4 / (1 - 5 * B) := by
  classical
  set S := L.image List.length
  have hS4 : ∀ n ∈ S, 4 ≤ n := by
    intro n hn
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    exact (hL l hl).1
  have hcard : ∀ n ∈ S, ((L.filter fun l ↦ l.length = n).card : ℝ) ≤ 6 * 5 ^ (n - 2) := by
    intro n hn
    have h4 := hS4 n hn
    have h := combD_card_closed_le (n - 2) (L.filter fun l ↦ l.length = n) fun l hl ↦ by
      obtain ⟨hlL, rfl⟩ := Finset.mem_filter.1 hl
      exact ⟨by omega, (hL l hlL).2⟩
    exact_mod_cast h
  have hq0 : 0 ≤ 5 * B := by positivity
  have hterm : ∀ n ∈ S, ((L.filter fun l ↦ l.length = n).card : ℝ) * B ^ n ≤
      150 * B ^ 4 * (5 * B) ^ (n - 4) := by
    intro n hn
    have h4 := hS4 n hn
    calc ((L.filter fun l ↦ l.length = n).card : ℝ) * B ^ n ≤ 6 * 5 ^ (n - 2) * B ^ n :=
          mul_le_mul_of_nonneg_right (hcard n hn) (pow_nonneg hB n)
      _ = 150 * B ^ 4 * (5 * B) ^ (n - 4) := by
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
          rw [show k + 4 - 2 = k + 2 by omega, show k + 4 - 4 = k by omega, mul_pow, pow_add,
            pow_add]
          ring
  have hinj : Set.InjOn (fun n : ℕ ↦ n - 4) S := by
    intro n hn n' hn' h
    have := hS4 n hn
    have := hS4 n' hn'
    simp only at h
    omega
  calc ∑ l ∈ L, B ^ l.length
      = ∑ n ∈ S, ((L.filter fun l ↦ l.length = n).card : ℝ) * B ^ n := by
        rw [Finset.sum_comp (fun n ↦ B ^ n) List.length]
        simp only [nsmul_eq_mul]
        rfl
    _ ≤ ∑ n ∈ S, 150 * B ^ 4 * (5 * B) ^ (n - 4) := Finset.sum_le_sum hterm
    _ = 150 * B ^ 4 * ∑ k ∈ S.image (fun n ↦ n - 4), (5 * B) ^ k := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ 150 * B ^ 4 * ∑' k : ℕ, (5 * B) ^ k := by
        gcongr
        exact (summable_geometric_of_lt_one hq0 hB5).sum_le_tsum _ fun _ _ ↦ pow_nonneg hq0 _
    _ = 150 * B ^ 4 / (1 - 5 * B) := by
        rw [tsum_geometric_of_lt_one hq0 hB5, div_eq_mul_inv]

/-- A polymer through `x` has at least four bonds. -/
theorem combD_four_le_card {Λ : Finset Site} {x : Site} {γ : Finset Bond}
    (hγ : γ ∈ polymersAt Λ x) {l : List (Fin 3 × Bool)} (hnd : (walkBonds x l).Nodup)
    (hcov : (walkBonds x l).toFinset = γ) (hcl : (l.map stepVec).sum = 0) : 4 ≤ l.length := by
  obtain ⟨⟨-, hev⟩, hx, -⟩ := mem_polymersAt_iff.1 hγ
  have hlen : l.length = γ.card := by
    rw [← hcov, List.toFinset_card_of_nodup hnd, length_walkBonds]
  have hev' : Even l.length := hlen ▸ isoPoly_even_card hev
  have hne : l.length ≠ 0 := by
    intro h0
    rw [List.length_eq_zero_iff] at h0
    subst h0
    rw [← hcov] at hx
    simp [walkBonds, sitesOf] at hx
  have h2 := combD_length_ne_two (isChain_of_nodup_walkBonds x l hnd) hcl
  obtain ⟨k, hk⟩ := hev'
  omega

/-- **Isotropic polymer bound.** For bond weights `|v_d| ≤ b` and `c ≥ 1` with `5bc < 1`,
`Σ_{γ ∋ x} |w(γ)| c^{|V(γ)| - 1} ≤ 150 b⁴ c³ / (1 - 5bc)`. -/
theorem combD_polymer_bound (v : Fin 3 → ℂ) (b c : ℝ) (hb : 0 ≤ b) (hc : 1 ≤ c)
    (h5 : 5 * (b * c) < 1) (hv : ∀ d, ‖v d‖ ≤ b) (Λ : Finset Site) (x : Site) :
    ∑ γ ∈ polymersAt Λ x, ‖bondWeight v γ‖ * c ^ ((sitesOf γ).card - 1) ≤
      150 * b ^ 4 * c ^ 3 / (1 - 5 * (b * c)) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hex : ∀ γ ∈ polymersAt Λ x, ∃ l : List (Fin 3 × Bool), (walkBonds x l).Nodup ∧
      (walkBonds x l).toFinset = γ ∧ (l.map stepVec).sum = 0 := fun γ hγ ↦ by
    obtain ⟨⟨-, hev⟩, hx, hconn⟩ := mem_polymersAt_iff.1 hγ
    exact exists_euler_circuit γ x hev hx hconn
  choose! w hnd hcov hcl using hex
  have hlen : ∀ γ ∈ polymersAt Λ x, (w γ).length = γ.card := fun γ hγ ↦ by
    have h := List.toFinset_card_of_nodup (hnd γ hγ)
    rw [hcov γ hγ, length_walkBonds] at h
    exact h.symm
  have hstep : ∀ γ ∈ polymersAt Λ x, ‖bondWeight v γ‖ * c ^ ((sitesOf γ).card - 1) ≤
      c⁻¹ * (b * c) ^ (w γ).length := by
    intro γ hγ
    obtain ⟨⟨-, hev⟩, hx, -⟩ := mem_polymersAt_iff.1 hγ
    have hV := card_sitesOf_le_card hev
    have hV1 : 1 ≤ (sitesOf γ).card := Finset.card_pos.2 ⟨x, hx⟩
    have hw : ‖bondWeight v γ‖ ≤ b ^ γ.card := by
      rw [bondWeight, norm_prod]
      calc ∏ b' ∈ γ, ‖v b'.2‖ ≤ ∏ _b' ∈ γ, b :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun b' _ ↦ hv b'.2
        _ = b ^ γ.card := Finset.prod_const _
    have hcpow : c ^ ((sitesOf γ).card - 1) ≤ c ^ (γ.card - 1) :=
      pow_le_pow_right₀ hc (by omega)
    rw [hlen γ hγ, mul_pow]
    calc ‖bondWeight v γ‖ * c ^ ((sitesOf γ).card - 1) ≤ b ^ γ.card * c ^ (γ.card - 1) :=
          mul_le_mul hw hcpow (by positivity) (by positivity)
      _ = c⁻¹ * (b ^ γ.card * c ^ γ.card) := by
          obtain ⟨k, hk⟩ : ∃ k, γ.card = k + 1 := ⟨γ.card - 1, by omega⟩
          rw [hk, Nat.add_sub_cancel, pow_succ c k]
          field_simp
  have hinj : Set.InjOn w (polymersAt Λ x) := fun γ hγ γ' hγ' h ↦ by
    rw [← hcov γ hγ, ← hcov γ' hγ', h]
  have hW := combD_sum_closed_le (b * c) (by positivity) h5 ((polymersAt Λ x).image w)
    fun l hl ↦ by
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hl
      exact ⟨combD_four_le_card hγ (hnd γ hγ) (hcov γ hγ) (hcl γ hγ),
        isChain_of_nodup_walkBonds x _ (hnd γ hγ), hcl γ hγ⟩
  calc ∑ γ ∈ polymersAt Λ x, ‖bondWeight v γ‖ * c ^ ((sitesOf γ).card - 1)
      ≤ ∑ γ ∈ polymersAt Λ x, c⁻¹ * (b * c) ^ (w γ).length := Finset.sum_le_sum hstep
    _ = c⁻¹ * ∑ l ∈ (polymersAt Λ x).image w, (b * c) ^ l.length := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ c⁻¹ * (150 * (b * c) ^ 4 / (1 - 5 * (b * c))) :=
        mul_le_mul_of_nonneg_left hW (inv_nonneg.2 hc0.le)
    _ = 150 * b ^ 4 * c ^ 3 / (1 - 5 * (b * c)) := by
        field_simp

/-- Removing a set `T` of sites from `R` changes `‖Z R‖` by at most a factor `c^{|T|}`,
provided removing one site from any subregion of `R` costs at most a factor `c ≥ 1`. -/
theorem combD_norm_gasZ_sdiff_le (v : Fin 3 → ℂ) {c : ℝ} (hc : 1 ≤ c) {R : Finset Site}
    (H : ∀ S ⊆ R, ∀ y ∈ S, ‖gasZ v (S.erase y)‖ ≤ c * ‖gasZ v S‖) (T : Finset Site) :
    ‖gasZ v (R \ T)‖ ≤ c ^ T.card * ‖gasZ v R‖ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert y T hy ih =>
    rw [Finset.card_insert_of_notMem hy, pow_succ, Finset.sdiff_insert]
    by_cases hyR : y ∈ R \ T
    · calc ‖gasZ v ((R \ T).erase y)‖ ≤ c * ‖gasZ v (R \ T)‖ := H _ Finset.sdiff_subset y hyR
        _ ≤ c * (c ^ T.card * ‖gasZ v R‖) :=
            mul_le_mul_of_nonneg_left ih (zero_le_one.trans hc)
        _ = c ^ T.card * c * ‖gasZ v R‖ := by ring
    · rw [Finset.erase_eq_of_notMem hyR]
      calc ‖gasZ v (R \ T)‖ ≤ c ^ T.card * 1 * ‖gasZ v R‖ := by rw [mul_one]; exact ih
        _ ≤ c ^ T.card * c * ‖gasZ v R‖ := by gcongr

/-- **Dobrushin's criterion with the ratio bound.** If the polymers through every site satisfy
`Σ_γ |w(γ)| c^{|V(γ)| - 1} ≤ K` with `c ≥ 1` and `K ≤ 1 - 1/c`, then every `gasZ v Λ` is
nonzero and `|Z_Λ - Z_{Λ∖x}| ≤ K |Z_{Λ∖x}|` for `x ∈ Λ`. -/
theorem combD_gas_dobrushin (v : Fin 3 → ℂ) (c K : ℝ) (hc : 1 ≤ c) (hK : K ≤ 1 - c⁻¹)
    (hKP : ∀ (Λ : Finset Site) (x : Site),
      ∑ γ ∈ polymersAt Λ x, ‖bondWeight v γ‖ * c ^ ((sitesOf γ).card - 1) ≤ K)
    (Λ : Finset Site) : gasZ v Λ ≠ 0 ∧
      ∀ x ∈ Λ, ‖gasZ v Λ - gasZ v (Λ.erase x)‖ ≤ K * ‖gasZ v (Λ.erase x)‖ := by
  classical
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hK1 : K < 1 := hK.trans_lt (by linarith [inv_pos.2 hc0])
  have hcK : 1 ≤ c * (1 - K) := by
    have h := mul_le_mul_of_nonneg_left (show c⁻¹ ≤ 1 - K by linarith) hc0.le
    rwa [mul_inv_cancel₀ hc0.ne'] at h
  induction Λ using Finset.strongInduction with
  | H Λ ih =>
    have hratio : ∀ x ∈ Λ, ‖gasZ v Λ - gasZ v (Λ.erase x)‖ ≤ K * ‖gasZ v (Λ.erase x)‖ := by
      intro x hx
      have hsub : Λ.erase x ⊂ Λ := Finset.erase_ssubset hx
      have hrem := combD_norm_gasZ_sdiff_le v hc (R := Λ.erase x) (fun S hS y hy ↦ by
        obtain ⟨-, h⟩ := ih S (hS.trans_ssubset hsub)
        have h1 := h y hy
        have h2 := norm_sub_norm_le (gasZ v (S.erase y)) (gasZ v S)
        rw [norm_sub_rev] at h2
        have h3 : (1 - K) * ‖gasZ v (S.erase y)‖ ≤ ‖gasZ v S‖ := by linarith
        calc ‖gasZ v (S.erase y)‖ ≤ c * (1 - K) * ‖gasZ v (S.erase y)‖ :=
              le_mul_of_one_le_left (norm_nonneg _) hcK
          _ = c * ((1 - K) * ‖gasZ v (S.erase y)‖) := by ring
          _ ≤ c * ‖gasZ v S‖ := mul_le_mul_of_nonneg_left h3 hc0.le)
      have hpoly : ∀ γ ∈ polymersAt Λ x, ‖bondWeight v γ * gasZ v (Λ \ sitesOf γ)‖ ≤
          ‖bondWeight v γ‖ * c ^ ((sitesOf γ).card - 1) * ‖gasZ v (Λ.erase x)‖ := by
        intro γ hγ
        have hxγ := mem_sitesOf_of_mem_polymersAt hγ
        have h1 : Λ \ sitesOf γ = Λ.erase x \ (sitesOf γ).erase x := by
          ext y
          simp only [Finset.mem_sdiff, Finset.mem_erase]
          by_cases hyx : y = x
          · subst hyx
            simp [hxγ]
          · simp [hyx]
        rw [norm_mul, h1, mul_assoc, ← Finset.card_erase_of_mem hxγ]
        exact mul_le_mul_of_nonneg_left (hrem _) (norm_nonneg _)
      rw [gasZ_eq_erase_add_sum_polymers v Λ x, add_sub_cancel_left]
      calc _ ≤ ∑ γ ∈ polymersAt Λ x, ‖bondWeight v γ * gasZ v (Λ \ sitesOf γ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ γ ∈ polymersAt Λ x, ‖bondWeight v γ‖ * c ^ ((sitesOf γ).card - 1) *
            ‖gasZ v (Λ.erase x)‖ := Finset.sum_le_sum hpoly
        _ = (∑ γ ∈ polymersAt Λ x, ‖bondWeight v γ‖ * c ^ ((sitesOf γ).card - 1)) *
            ‖gasZ v (Λ.erase x)‖ := (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (hKP Λ x) (norm_nonneg _)
    refine ⟨?_, hratio⟩
    rcases Λ.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp [gasZ_empty]
    · intro h0
      have h := hratio x hx
      have hne := (ih _ (Finset.erase_ssubset hx)).1
      rw [h0, zero_sub, norm_neg] at h
      have hpos := norm_pos_iff.2 hne
      have : (1 - K) * ‖gasZ v (Λ.erase x)‖ ≤ 0 := by linarith
      nlinarith

/-- **Vertex-deletion ratios for isotropic weights.** For `|v_d| ≤ b` with
`K = 150 b⁴ (10/9)³ / (1 - 5 b (10/9)) ≤ 1/10`, every `gasZ v Λ` is nonzero and every
vertex-deletion ratio lies within `K` of one. -/
theorem combD_gasZ_iso (v : Fin 3 → ℂ) (b : ℝ) (hb : 0 ≤ b) (hv : ∀ d, ‖v d‖ ≤ b)
    (h5 : 5 * (b * (10 / 9)) < 1)
    (hK : 150 * b ^ 4 * (10 / 9) ^ 3 / (1 - 5 * (b * (10 / 9))) ≤ 1 / 10)
    (Λ : Finset Site) : gasZ v Λ ≠ 0 ∧ ∀ x ∈ Λ, ‖gasZ v Λ - gasZ v (Λ.erase x)‖ ≤
      150 * b ^ 4 * (10 / 9) ^ 3 / (1 - 5 * (b * (10 / 9))) * ‖gasZ v (Λ.erase x)‖ :=
  combD_gas_dobrushin v (10 / 9) _ (by norm_num) (by norm_num; linarith)
    (combD_polymer_bound v b (10 / 9) hb (by norm_num) h5 hv) Λ

/-- The manuscript's constants: for `|v_d| ≤ 11/100`, every `gasZ v Λ` is nonzero and every
vertex-deletion ratio lies within `d = 14641/189000` of one. -/
theorem combD_gasZ_eleven (v : Fin 3 → ℂ) (hv : ∀ d, ‖v d‖ ≤ 11 / 100) (Λ : Finset Site) :
    gasZ v Λ ≠ 0 ∧ ∀ x ∈ Λ,
      ‖gasZ v Λ - gasZ v (Λ.erase x)‖ ≤ 14641 / 189000 * ‖gasZ v (Λ.erase x)‖ := by
  have h := combD_gasZ_iso v (11 / 100) (by norm_num) hv (by norm_num) (by norm_num) Λ
  have he : (150 * (11 / 100 : ℝ) ^ 4 * (10 / 9) ^ 3 / (1 - 5 * (11 / 100 * (10 / 9)))) =
      14641 / 189000 := by norm_num
  rwa [he] at h

/-- Zero-freeness on the slightly larger polydisc `|v_d| ≤ 14/125`. -/
theorem combD_gasZ_ne_zero_rho (v : Fin 3 → ℂ) (hv : ∀ d, ‖v d‖ ≤ 14 / 125)
    (Λ : Finset Site) : gasZ v Λ ≠ 0 :=
  (combD_gasZ_iso v (14 / 125) (by norm_num) hv (by norm_num) (by norm_num) Λ).1

end Ising3D
