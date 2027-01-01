import Ising.PaperII.Virial.Shells.Extent

set_option autoImplicit false

/-!
# The virial shell identity and the central-inversion join, part 7 of 9: `VirSShell`

Statements designed on 17 December 2026 for the order-34 pipeline of the hand-off repository
(lemmas L1 and L6 of the research note `report/supporting/numerics_2026_12_17`); the plan is in the
evidence folder `paper2_2026_12_17/design_virial`. Conventions (from the first part):
see `VirSFix`.
-/

open Polynomial

namespace Ising3D

noncomputable section

/-! ## §4 Boxes, placements, spans and the shell (L1.13 - L1.15) -/

section boxes

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The box row `e_k` for integer sides (zero when a side is nonpositive: the box is empty). -/
def virS_eZ (q : R) (k : ℕ) (a : Fin 3 → ℤ) : R :=
  virS_e (p2J_lat 3) q (p2J_box a) k

/-- **The kernel's box row** `e_k(a×b×c)`. -/
def virS_eBox (q : R) (a b c k : ℕ) : R :=
  virS_e (p2J_lat 3) q (box ![a, b, c]) k

/-- **The span difference** `D_A = Δ_a² Δ_b² Δ_c² e_k` (the kernel's `stencil`). -/
def virS_span (q : R) (k : ℕ) (a b c : ℤ) : R :=
  p2J_D3 (fun a' b' c' ↦ virS_eZ q k ![a', b', c']) a b c

/-- **The virial shell sum** `Φ_k^N = Σ_{a ≤ b ≤ c} ν_{abc} (-1)^r binom(5, r) e_k(a×b×c)`,
`r = S - a - b - c ∈ {0, …, 5}`, `S = ⌊N/2⌋ + 3`: the library's `p2J_shellBoxes`/`p2J_omega`
at the cutoff `M = ⌊N/2⌋ + 1` (they use `M + 2 = S`). -/
def virS_Phi (q : R) (N k : ℕ) : R :=
  ∑ p ∈ p2J_shellBoxes (N / 2 + 1),
    (p2J_omega (N / 2 + 1) p.1 p.2.1 p.2.2 : R) * virS_eBox q p.1 p.2.1 p.2.2 k

/-- **The bulk cluster sum** `φ^C_k = Σ_{[A] connected, |A| ≤ k} [ρ^k] V(A)` over the
translation classes. -/
def virS_phiC (q : R) (k : ℕ) : R :=
  ∑ A ∈ p2J_classes 3 k, PowerSeries.coeff k (virS_Vg (p2J_lat 3) q A)

/-- The shell of `virS_Phi` spelled out: `1 ≤ a ≤ b ≤ c`, `S - 5 ≤ a + b + c ≤ S`,
`S = ⌊N/2⌋ + 3`. -/
theorem virS_shellBoxes_iff (N a b c : ℕ) :
    (a, b, c) ∈ p2J_shellBoxes (N / 2 + 1) ↔
      1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ N / 2 + 3 ≤ a + b + c + 5 ∧ a + b + c ≤ N / 2 + 3 := by
  rw [p2J_shellBoxes_mem]
  omega

/-- The weights of `virS_Phi`: `ν_{abc} (-1)^r binom(5, r)`, `r = ⌊N/2⌋ + 3 - (a + b + c)`. -/
theorem virS_omega_eq (N a b c : ℕ) :
    p2J_omega (N / 2 + 1) a b c = (p2J_nu a b c : ℤ) *
      ((-1) ^ (N / 2 + 3 - (a + b + c)) * ((Nat.choose 5 (N / 2 + 3 - (a + b + c)) : ℕ) : ℤ)) := by
  rfl

/-- The integer-side rows are the box rows. -/
theorem virS_eZ_eq (q : R) (k a b c : ℕ) :
    virS_eZ q k ![(a : ℤ), (b : ℤ), (c : ℤ)] = virS_eBox q a b c k := by
  rw [virS_eZ, virS_eBox, p2J_box_eq]

/-- The box row as a cluster sum: `e_k(a) = Σ_{A ⊆ box(a)} [ρ^k] V(A)` (L1.7). -/
theorem virS_eZ_eq_sum (q : R) (k : ℕ) (a : Fin 3 → ℤ) :
    virS_eZ q k a = ∑ A ∈ (p2J_box a).powerset, PowerSeries.coeff k (virS_Vg (p2J_lat 3) q A) := by
  rw [virS_eZ, virS_e, virS_Fg, virS_F_eq_sum_V, map_sum]

/-! ### Helpers for the shell -/

section shellAux

variable {d : ℕ}

omit [Algebra ℚ R] in
/-- The lattice-gas weight is invariant under an injection of `ℤ^d` preserving adjacency. -/
private theorem virS_aux_sh_wt_image (q : R) (f : (Fin d → ℤ) → (Fin d → ℤ))
    (hf : Function.Injective f) (hadj : ∀ u v, (p2J_lat d).Adj (f u) (f v) ↔ (p2J_lat d).Adj u v)
    (S : Finset (Fin d → ℤ)) :
    virS_wt (p2J_lat d) q (S.image f) = virS_wt (p2J_lat d) q S := by
  rw [virS_wt, virS_wt, p2J_edgesIn_image (p2J_lat d) (p2J_lat d) f S hf.injOn
    fun u _ v _ ↦ hadj u v]

/-- The cluster coefficients of the lattice gas vanish on disconnected sets. -/
private theorem virS_aux_sh_V_conn (q : R) (k : ℕ) (A : Finset (Fin d → ℤ))
    (hA : ¬p2J_conn (p2J_lat d) A) : PowerSeries.coeff k (virS_Vg (p2J_lat d) q A) = 0 := by
  rw [virS_V_eq_zero_of_not_biconn _ q A fun h ↦ hA h.1, map_zero]

/-- The cluster coefficients of the lattice gas vanish below the order `|A|`. -/
private theorem virS_aux_sh_V_card (q : R) (k : ℕ) (A : Finset (Fin d → ℤ))
    (hA : k < A.card) : PowerSeries.coeff k (virS_Vg (p2J_lat d) q A) = 0 :=
  virS_V_coeff_of_lt_card (virS_wt (p2J_lat d) q) (virS_wt_empty _ q) (virS_wt_single _ q)
    (fun _ ↦ 1) A k hA

/-- The cluster coefficients of the lattice gas are translation invariant. -/
private theorem virS_aux_sh_V_inv (q : R) (k : ℕ) (A : Finset (Fin d → ℤ)) (t : Fin d → ℤ) :
    PowerSeries.coeff k (virS_Vg (p2J_lat d) q (A.image (· + t))) =
      PowerSeries.coeff k (virS_Vg (p2J_lat d) q A) := by
  rw [virS_Vg, virS_Vg, virS_V_image (virS_wt (p2J_lat d) q) (virS_wt (p2J_lat d) q)
    (virS_wt_empty _ q) (virS_wt_single _ q) (virS_wt_empty _ q) (virS_wt_single _ q)
    (fun _ ↦ 1) (fun _ ↦ 1) (· + t) A (add_left_injective t).injOn
    (fun S _ ↦ virS_aux_sh_wt_image q _ (add_left_injective t)
      (fun u v ↦ p2J_lat_adj_add u v t) S) fun _ _ ↦ rfl]

end shellAux

/-- Isotropy: the box rows are symmetric in the side lengths (`virS_F_image` with the axis
permutation). -/
theorem virS_eBox_perm (q : R) (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → ℕ) (k : ℕ) :
    virS_eBox q (a (σ 0)) (a (σ 1)) (a (σ 2)) k = virS_eBox q (a 0) (a 1) (a 2) k := by
  have hinj : Function.Injective fun x : Fin 3 → ℤ ↦ x ∘ σ := σ.surjective.injective_comp_right
  set b : Fin 3 → ℤ := fun i ↦ ((a i : ℕ) : ℤ) with hb
  have h1 : ![((a (σ 0) : ℕ) : ℤ), ((a (σ 1) : ℕ) : ℤ), ((a (σ 2) : ℕ) : ℤ)] = b ∘ σ := by
    funext i
    fin_cases i <;> rfl
  have h2 : ![((a 0 : ℕ) : ℤ), ((a 1 : ℕ) : ℤ), ((a 2 : ℕ) : ℤ)] = b := by
    funext i
    fin_cases i <;> rfl
  have hbox : p2J_box (b ∘ σ) = (p2J_box b).image fun x ↦ x ∘ σ := by
    ext x
    rw [Finset.mem_image, p2J_box, Fintype.mem_piFinset]
    constructor
    · intro h
      refine ⟨x ∘ σ.symm, Fintype.mem_piFinset.2 fun i ↦ ?_, ?_⟩
      · simpa using h (σ.symm i)
      · funext i
        simp
    · rintro ⟨y, hy, rfl⟩ i
      exact Fintype.mem_piFinset.1 hy (σ i)
  rw [← virS_eZ_eq, ← virS_eZ_eq, h1, h2, virS_eZ, virS_eZ, hbox, virS_e, virS_e, virS_Fg,
    virS_Fg, virS_F_image (virS_wt (p2J_lat 3) q) (virS_wt (p2J_lat 3) q) (virS_wt_empty _ q)
      (virS_wt_single _ q) (virS_wt_empty _ q) (virS_wt_single _ q) (fun _ ↦ 1) (fun _ ↦ 1)
      _ _ hinj.injOn (fun S _ ↦ virS_aux_sh_wt_image q _ hinj (fun u v ↦ p2J_lat_adj_perm σ u v) S)
      fun _ _ ↦ rfl]

/-- **L1.13a, placement for an abstract cluster function** (the proof of the library's
`p2J_placement`, with `U` in place of `U_m`): for `U` translation invariant, zero on
disconnected sets and on sets of more than `m` points,
`Σ_{A ⊆ box(a)} U(A) = Σ_{[A]} ∏_i (a_i - r_i(A) + 1)₊ U(A)`. -/
theorem virS_placement_gen {d : ℕ} {M : Type*} [AddCommGroup M]
    (U : Finset (Fin d → ℤ) → M) (m : ℕ)
    (hconn : ∀ A, ¬p2J_conn (p2J_lat d) A → U A = 0) (hcard : ∀ A, m < A.card → U A = 0)
    (hinv : ∀ A t, U (A.image (· + t)) = U A) (a : Fin d → ℤ) :
    ∑ A ∈ (p2J_box a).powerset, U A =
      ∑ A ∈ p2J_classes d m, (∏ i, max (a i - p2J_side A i + 1) 0) • U A := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun A ↦ p2J_conn (p2J_lat d) A ∧ 1 ≤ A.card ∧ A.card ≤ m)
    fun A _ hne ↦ ?_]
  swap
  · refine ⟨by_contra fun h ↦ hne (hconn A h), ?_, by_contra fun h ↦ hne (hcard A (by omega))⟩
    by_contra h
    exact hne (hconn A fun hc ↦ h (p2J_conn_card_pos hc))
  have hT : ∀ A ∈ p2J_classes d m, (∏ i, max (a i - p2J_side A i + 1) 0) • U A =
      ∑ t ∈ Fintype.piFinset fun i ↦ Finset.Ico (0 : ℤ) (a i - p2J_side A i + 1),
        U (A.image (· + t)) := by
    intro A _
    rw [Finset.sum_congr rfl fun t _ ↦ hinv A t, Finset.sum_const, Fintype.card_piFinset,
      ← natCast_zsmul]
    congr 1
    push_cast
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Int.card_Ico, sub_zero, Int.toNat_eq_max]
  rw [Finset.sum_congr rfl hT, Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun B ↦ (⟨B.image (· + -p2J_lo B), p2J_lo B⟩ :
      (_ : Finset (Fin d → ℤ)) × (Fin d → ℤ)))
    (fun q ↦ q.1.image (· + q.2)) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    rw [Finset.mem_filter, Finset.mem_powerset] at hB
    obtain ⟨hBa, hc, _, hm⟩ := hB
    have hne := p2J_conn_nonempty hc
    have h0 : ∀ i, p2J_lo (B.image (· + -p2J_lo B)) i = 0 := fun i ↦ by
      rw [p2J_lo_add B hne, Pi.neg_apply, add_neg_cancel]
    rw [Finset.mem_sigma]
    refine ⟨p2J_mem_classes.2 ⟨(p2J_conn_add B _).2 hc, ?_, h0⟩, ?_⟩
    · rwa [Finset.card_image_of_injective _ (add_left_injective _)]
    · refine (p2J_translate_subset_box _ (hne.image _) h0 a _).1 ?_
      rwa [p2J_image_add_neg]
  · rintro ⟨A, t⟩ hq
    rw [Finset.mem_sigma] at hq
    obtain ⟨hA, ht⟩ := hq
    obtain ⟨hc, hm, h0⟩ := p2J_mem_classes.1 hA
    have hc' := (p2J_conn_add A t).2 hc
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨(p2J_translate_subset_box A (p2J_conn_nonempty hc) h0 a t).2 ht, hc',
      p2J_conn_card_pos hc', ?_⟩
    rwa [Finset.card_image_of_injective _ (add_left_injective _)]
  · intro B _
    exact p2J_image_add_neg B _
  · rintro ⟨A, t⟩ hq
    rw [Finset.mem_sigma] at hq
    obtain ⟨hc, _, h0⟩ := p2J_mem_classes.1 hq.1
    have hlo : p2J_lo (A.image (· + t)) = t := by
      funext i
      rw [p2J_lo_add A (p2J_conn_nonempty hc), h0 i, zero_add]
    dsimp only
    rw [hlo, p2J_image_neg_add]
  · intro B _
    dsimp only
    rw [p2J_image_add_neg]

/-- The difference operator `D` applied to the box sums of an abstract cluster function selects
the classes whose bounding box has sides exactly `a` (`p2J_D_H` for `U`). -/
private theorem virS_aux_sh_D_sum {d : ℕ} {M : Type*} [AddCommGroup M]
    (U : Finset (Fin d → ℤ) → M) (m : ℕ)
    (hconn : ∀ A, ¬p2J_conn (p2J_lat d) A → U A = 0) (hcard : ∀ A, m < A.card → U A = 0)
    (hinv : ∀ A t, U (A.image (· + t)) = U A) (a : Fin d → ℤ) :
    p2J_D (fun a' ↦ ∑ A ∈ (p2J_box a').powerset, U A) a =
      ∑ A ∈ (p2J_classes d m).filter (fun A ↦ p2J_side A = a), U A := by
  have h : ∀ ε : Fin d → Fin 3,
      (∏ i, p2J_dcoef (ε i)) • ∑ A ∈ (p2J_box (fun i ↦ a i - ((ε i : ℕ) : ℤ))).powerset, U A =
      ∑ A ∈ p2J_classes d m, ((∏ i, p2J_dcoef (ε i)) •
        ∏ i, max (a i - ((ε i : ℕ) : ℤ) - p2J_side A i + 1) 0) • U A := by
    intro ε
    rw [virS_placement_gen U m hconn hcard hinv, Finset.smul_sum]
    exact Finset.sum_congr rfl fun A _ ↦ by rw [smul_assoc]
  rw [p2J_D, Finset.sum_congr rfl fun ε _ ↦ h ε, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← Finset.sum_smul]
  have h2 := p2J_D_place (p2J_side A) a
  rw [p2J_D] at h2
  rw [h2]
  by_cases hA : p2J_side A = a
  · simp [hA]
  · have hA' : ¬a = p2J_side A := fun h ↦ hA h.symm
    simp [hA, hA']

/-- The box sums of an abstract cluster function vanish when a side is nonpositive. -/
private theorem virS_aux_sh_box_zero {d : ℕ} {M : Type*} [AddCommGroup M]
    (U : Finset (Fin d → ℤ) → M) (hconn : ∀ A, ¬p2J_conn (p2J_lat d) A → U A = 0)
    (a : Fin d → ℤ) (h : ∃ i, a i ≤ 0) : ∑ A ∈ (p2J_box a).powerset, U A = 0 := by
  obtain ⟨i, hi⟩ := h
  have hbox : p2J_box a = ∅ := by
    rw [← Finset.not_nonempty_iff_eq_empty]
    rintro ⟨x, hx⟩
    have h1 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hx i)
    omega
  rw [hbox, Finset.powerset_empty, Finset.sum_singleton]
  exact hconn ∅ fun hc ↦ Finset.not_nonempty_empty (p2J_conn_nonempty hc)

/-- **L1.13b, the abstract shell identity** (the proof of `p2J_shell_gen`, with the extent
hypothesis made explicit): if every class with `U(A) ≠ 0` has `Σ_i r_i(A) ≤ K`, then
`Σ_{a_i ≥ 1, Σ a_i ≤ K} (-1)^r binom(2d-1, r) Σ_{A ⊆ box(a)} U(A) = Σ_{[A]} U(A)`. -/
theorem virS_shell_gen {d : ℕ} (hd : 1 ≤ d) {M : Type*} [AddCommGroup M]
    (U : Finset (Fin d → ℤ) → M) (m : ℕ)
    (hconn : ∀ A, ¬p2J_conn (p2J_lat d) A → U A = 0) (hcard : ∀ A, m < A.card → U A = 0)
    (hinv : ∀ A t, U (A.image (· + t)) = U A) (K : ℤ)
    (hK : ∀ A ∈ p2J_classes d m, U A ≠ 0 → ∑ i, p2J_side A i ≤ K) :
    ∑ a ∈ p2J_posBox d K, p2J_shellWt d K a • ∑ A ∈ (p2J_box a).powerset, U A =
      ∑ A ∈ p2J_classes d m, U A := by
  refine (p2J_sum_D_eq hd (fun a' ↦ ∑ A ∈ (p2J_box a').powerset, U A)
    (virS_aux_sh_box_zero U hconn) K).symm.trans ?_
  rw [Finset.sum_congr rfl fun a _ ↦ virS_aux_sh_D_sum U m hconn hcard hinv a]
  rw [← Finset.sum_filter_of_ne (p := fun A ↦ p2J_side A ∈ p2J_posBox d K) fun A hA hne ↦ ?_]
  · rw [← Finset.sum_fiberwise_of_maps_to (g := fun A ↦ p2J_side A) (t := p2J_posBox d K)
      fun A hA ↦ (Finset.mem_filter.1 hA).2]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun A _ ↦ ?_) fun _ _ ↦ rfl
    constructor
    · intro h
      exact ⟨h ▸ ha, h⟩
    · exact fun h ↦ h.2
  · obtain ⟨hc, -, -⟩ := p2J_mem_classes.1 hA
    rw [p2J_mem_posBox]
    exact ⟨p2J_one_le_side A (p2J_conn_nonempty hc), hK A hA hne⟩

/-- **L1.13, placement for the box rows.**
`e_k(a) = Σ_{[A] connected, |A| ≤ k} ∏_i (a_i - r_i(A) + 1)₊ [ρ^k] V(A)`. -/
theorem virS_placement (q : R) (k : ℕ) (a : Fin 3 → ℤ) :
    virS_eZ q k a = ∑ A ∈ p2J_classes 3 k,
      (∏ i, max (a i - p2J_side A i + 1) 0) • PowerSeries.coeff k (virS_Vg (p2J_lat 3) q A) := by
  rw [virS_eZ_eq_sum]
  exact virS_placement_gen (fun A ↦ PowerSeries.coeff k (virS_Vg (p2J_lat 3) q A)) k
    (virS_aux_sh_V_conn q k) (virS_aux_sh_V_card q k) (virS_aux_sh_V_inv q k) a

/-- **L1.14, the span.** `D_A = Σ_{[B], r(B) = (a, b, c)} [ρ^k] V(B)`. -/
theorem virS_span_eq (q : R) (k : ℕ) (a b c : ℤ) :
    virS_span q k a b c = ∑ A ∈ (p2J_classes 3 k).filter
      (fun A ↦ p2J_side A 0 = a ∧ p2J_side A 1 = b ∧ p2J_side A 2 = c),
        PowerSeries.coeff k (virS_Vg (p2J_lat 3) q A) := by
  have h1 : (fun v : Fin 3 → ℤ ↦ virS_eZ q k ![v 0, v 1, v 2]) =
      fun v ↦ ∑ A ∈ (p2J_box v).powerset, PowerSeries.coeff k (virS_Vg (p2J_lat 3) q A) := by
    funext v
    rw [virS_eZ_eq_sum]
    congr 3
    funext i
    fin_cases i <;> rfl
  rw [virS_span, p2J_D3_eq, h1, virS_aux_sh_D_sum _ k (virS_aux_sh_V_conn q k)
    (virS_aux_sh_V_card q k) (virS_aux_sh_V_inv q k)]
  refine Finset.sum_congr (Finset.filter_congr fun A _ ↦ ?_) fun _ _ ↦ rfl
  constructor
  · intro h
    rw [h]
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- **Corollary of L1 (span vanishing).** `[ρ^k] D_A = 0` for `k < 2(a + b + c - 3)`. -/
theorem virS_span_vanish (q : R) (k : ℕ) (a b c : ℤ) (hk : (k : ℤ) < 2 * (a + b + c - 3)) :
    virS_span q k a b c = 0 := by
  rw [virS_span_eq]
  refine Finset.sum_eq_zero fun A hA ↦ ?_
  obtain ⟨h0, h1, h2⟩ := (Finset.mem_filter.1 hA).2
  refine virS_V_coeff_of_lt_extent q A k ?_
  rw [Fin.sum_univ_three, h0, h1, h2]
  linarith

/-- The shell sum as a sum over the ordered positive triples with `a + b + c ≤ ⌊N/2⌋ + 3`, with
the weights of the abstract shell (`p2J_sum_ordered`, `p2J_sum_posBox3`, isotropy). -/
private theorem virS_aux_sh_Phi_eq (q : R) (N k : ℕ) :
    virS_Phi q N k = ∑ a ∈ p2J_posBox 3 ((N / 2 + 1 + 2 : ℕ) : ℤ),
      p2J_shellWt 3 ((N / 2 + 1 + 2 : ℕ) : ℤ) a • virS_eZ q k a := by
  have h3 := p2J_sum_posBox3 (N / 2 + 1 + 2) fun a ↦
    p2J_shellWt 3 ((N / 2 + 1 + 2 : ℕ) : ℤ) a • virS_eZ q k a
  have h4 := p2J_sum_ordered (N / 2 + 1 + 2) (fun a b c : ℕ ↦
    p2J_shellWt 3 ((N / 2 + 1 + 2 : ℕ) : ℤ) ![(a : ℤ), (b : ℤ), (c : ℤ)] • virS_eBox q a b c k)
    (fun a b c ↦ ?_) fun a b c ↦ ?_
  · rw [h3]
    simp only [virS_eZ_eq]
    rw [h4, virS_Phi]
    refine Finset.sum_subset_zero_on_sdiff (fun x hx ↦ ?_) (fun x hx ↦ ?_) fun x hx ↦ ?_
    · obtain ⟨a, b, c⟩ := x
      rw [p2J_shellBoxes_mem] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      omega
    · obtain ⟨a, b, c⟩ := x
      rw [Finset.mem_sdiff, p2J_shellBoxes_mem] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
      dsimp only
      rw [p2J_shellWt_three (N / 2 + 1) a b c, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    · obtain ⟨a, b, c⟩ := x
      dsimp only
      rw [p2J_shellWt_three, p2J_omega, ← natCast_zsmul, smul_smul, zsmul_eq_mul]
  · rw [p2J_shellWt_three, p2J_shellWt_three, add_comm a b,
      ← show virS_eBox q b a c k = virS_eBox q a b c k from
        virS_eBox_perm q (Equiv.swap 0 1) ![a, b, c] k]
  · rw [p2J_shellWt_three, p2J_shellWt_three, add_right_comm a b c,
      ← show virS_eBox q a c b k = virS_eBox q a b c k from
        virS_eBox_perm q (Equiv.swap 1 2) ![a, b, c] k]

/-- `Φ_k^N = φ^C_k` as soon as `⌊k/2⌋ ≤ ⌊N/2⌋` (the extent bound of `virS_shell_phiC`). -/
private theorem virS_aux_sh_Phi_phiC (q : R) (N k : ℕ) (hk : k / 2 ≤ N / 2) :
    virS_Phi q N k = virS_phiC q k := by
  rw [virS_aux_sh_Phi_eq, virS_phiC]
  simp only [virS_eZ_eq_sum]
  refine virS_shell_gen (d := 3) (by norm_num)
    (fun A ↦ PowerSeries.coeff k (virS_Vg (p2J_lat 3) q A)) k (virS_aux_sh_V_conn q k)
    (virS_aux_sh_V_card q k) (virS_aux_sh_V_inv q k) _ fun A _ hne ↦ ?_
  by_contra h
  refine hne (virS_V_coeff_of_lt_extent q A k ?_)
  rw [Fin.sum_univ_three] at h ⊢
  push_cast at h
  omega

/-- The only class of a single point is `{0}`. -/
private theorem virS_aux_sh_classes_one (d : ℕ) :
    p2J_classes d 1 = {{(0 : Fin d → ℤ)}} := by
  ext A
  rw [p2J_mem_classes, Finset.mem_singleton]
  constructor
  · rintro ⟨hc, h1, h0⟩
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 (le_antisymm h1 (p2J_conn_card_pos hc))
    congr 1
    funext i
    simpa [p2J_lo] using h0 i
  · rintro rfl
    exact ⟨p2J_conn_singleton _ _, by simp, fun i ↦ by simp [p2J_lo]⟩

/-- `[ρ] V({x}) = -1`: the envelope identity `F' = Σ_i (log u_i - 1)` at `ρ = 0`. -/
private theorem virS_aux_sh_V_single_one {d : ℕ} (q : R) (x : Fin d → ℤ) :
    PowerSeries.coeff 1 (virS_Vg (p2J_lat d) q {x}) = -1 := by
  have hd := congrArg (PowerSeries.coeff 0) (virS_F_derivative (virS_wt (p2J_lat d) q)
    (virS_wt_empty _ q) (virS_wt_single _ q) (fun _ ↦ 1) {x})
  have hu := (virS_act_spec (virS_wt (p2J_lat d) q) (virS_wt_empty _ q) (virS_wt_single _ q)
    (fun _ ↦ 1) {x}).1 x
  rw [PowerSeries.coeff_derivative, Finset.sum_singleton, map_one, one_mul, map_sub,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_logOf hu] at hd
  have hp : ({x} : Finset (Fin d → ℤ)).powerset = {∅, {x}} := by
    ext B
    rw [Finset.mem_powerset, Finset.subset_singleton_iff, Finset.mem_insert,
      Finset.mem_singleton]
  rw [virS_Vg, virS_V, hp,
    Finset.sum_pair (Finset.singleton_nonempty x).ne_empty.symm,
    virS_F_empty _ (virS_wt_empty _ q), smul_zero, zero_add, Finset.sdiff_self,
    Finset.card_empty, pow_zero, one_smul]
  simpa using hd

set_option linter.unusedVariables false in
/-- **L1.15, the virial shell identity in cluster form.** For `1 ≤ k ≤ N`,
`Φ_k^N = φ^C_k`: `virS_shell_gen` with `U(A) = [ρ^k] V(A)`, `K = ⌊N/2⌋ + 3`; the extent
hypothesis is `virS_V_coeff_of_lt_extent` (`[ρ^k] V(A) ≠ 0` forces
`2 (Σ r_i - 3) ≤ k ≤ N`). -/
theorem virS_shell_phiC (q : R) (N k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) :
    virS_Phi q N k = virS_phiC q k :=
  virS_aux_sh_Phi_phiC q N k (Nat.div_le_div_right hkN)

/-- The first-order check of the kernel: `Φ_1^N = -1` (`e_1(box) = -abc`, `Σ w abc = 1`). -/
theorem virS_Phi_one (q : R) (N : ℕ) : virS_Phi q N 1 = -1 := by
  rw [virS_aux_sh_Phi_phiC q N 1 (by omega), virS_phiC, virS_aux_sh_classes_one,
    Finset.sum_singleton, virS_aux_sh_V_single_one]

end boxes

end

end Ising3D
