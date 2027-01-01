import Ising.PaperII.Arithmetic.Supports.Connected

set_option autoImplicit false

/-!
# Paper II, stage P2J: the support expansion of `H_m[Q_G]` on a general graph

Source: `appendices/A-finite-lattice.tex`, l.46-109 (`lem:support` and the display after it) of
the paper in `IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`.

Setting: a vertex type `W`, a commutative ring `R` and a set weight `ω : Finset W → R` with
`ω ∅ = 1`; `Q_D = exAH_gen ω D = Σ_{S ⊆ D} ω(S) t^{|S|}` and
`U_m(A) = p2J_U ω m A = Σ_{D ⊆ A} (-1)^{|A| - |D|} H_m[Q_D]`. The paper's weight is
`ω(S) = y^{3|S| - e_G(S)}`; the torus and the lattice are instances.

* `p2J_moebius`, `p2J_moebius_union`: Möbius inversion on the subsets of a finite set, and the
  vanishing of the Möbius transform of an additive function on a union of two parts;
* `p2J_H_eq_sum_U`: `H_m[Q_Λ] = Σ_{A ⊆ Λ} U_m(A)`;
* `p2J_U_union_eq_zero`, `p2J_U_eq_zero_of_not_conn`: `U_m(A) = 0` if `A` is disconnected
  (the single-fugacity form of (eq:disc));
* `p2J_coeff_mvU`, `p2J_U_eq_zero_of_card`: with independent vertex fugacities, every monomial
  of `U_m(A)` has support exactly `A` and total degree `m`; hence `U_m(A) = 0` for `|A| > m`
  (the content of (eq:ord));
* `p2J_U_image`: `U_m(A)` is carried by any injection that preserves the weights ("depends only
  on the graph induced on `A`");
* `p2J_H_eq_sum_conn`: `H_m[Q_Λ] = Σ_{A ⊆ Λ connected, 1 ≤ |A| ≤ m} U_m(A)`.
-/

open Polynomial

namespace Ising3D

/-! ### Möbius inversion with integer signs -/

section moebius

variable {α : Type*} [DecidableEq α] {M : Type*} [AddCommGroup M]

/-- `Σ_{K ⊆ H ⊆ G} (-1)^{|H \ K|} = [K = G]` in `ℤ`. -/
theorem p2J_sum_Icc_neg_one {K G : Finset α} (hK : K ⊆ G) :
    ∑ H ∈ Finset.Icc K G, (-1 : ℤ) ^ (H \ K).card = if K = G then 1 else 0 := by
  have h := sum_Icc_neg_one_pow_card_sdiff hK
  exact_mod_cast h

/-- `Σ_{H ⊆ G} (-1)^{|G \ H|} = 0` in `ℤ` for a nonempty set `G`. -/
theorem p2J_sum_powerset_neg_one (G : Finset α) (hG : G.Nonempty) :
    ∑ H ∈ G.powerset, (-1 : ℤ) ^ (G \ H).card = 0 := by
  have h := sum_powerset_neg_one_pow_card_sdiff G hG
  exact_mod_cast h

/-- `Σ_{K ⊆ H ⊆ G} (-1)^{|G \ H|} = [K = G]` in `ℤ`. -/
theorem p2J_sum_Icc_neg_one_compl {K G : Finset α} (hK : K ⊆ G) :
    ∑ H ∈ Finset.Icc K G, (-1 : ℤ) ^ (G \ H).card = if K = G then 1 else 0 := by
  have h : ∀ H ∈ Finset.Icc K G,
      (-1 : ℤ) ^ (G \ H).card = (-1 : ℤ) ^ (G \ K).card * (-1 : ℤ) ^ (H \ K).card := by
    intro H hH
    rw [Finset.mem_Icc] at hH
    have h1 : (G \ K).card = (G \ H).card + (H \ K).card := by
      rw [Finset.card_sdiff_of_subset hK, Finset.card_sdiff_of_subset hH.2,
        Finset.card_sdiff_of_subset hH.1]
      have := Finset.card_le_card hH.1
      have := Finset.card_le_card hH.2
      omega
    rw [h1, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, p2J_sum_Icc_neg_one hK]
  split_ifs with hKG
  · rw [hKG, Finset.sdiff_self, Finset.card_empty, pow_zero, mul_one]
  · rw [mul_zero]

/-- **Möbius inversion on the subsets of a finite set**:
`Σ_{H ⊆ G} Σ_{K ⊆ H} (-1)^{|H \ K|} F(K) = F(G)`, in any abelian group. -/
theorem p2J_moebius (F : Finset α → M) (G : Finset α) :
    ∑ H ∈ G.powerset, ∑ K ∈ H.powerset, (-1 : ℤ) ^ (H \ K).card • F K = F G := by
  rw [Finset.sum_comm' (t' := G.powerset) (s' := fun K ↦ Finset.Icc K G)
    (fun H K ↦ by
      simp only [Finset.mem_powerset, Finset.mem_Icc]
      exact ⟨fun h ↦ ⟨⟨h.2, h.1⟩, h.2.trans h.1⟩, fun h ↦ ⟨h.1.2, h.1.1⟩⟩)]
  have h : ∀ K ∈ G.powerset, ∑ H ∈ Finset.Icc K G, (-1 : ℤ) ^ (H \ K).card • F K =
      if K = G then F G else 0 := by
    intro K hK
    rw [← Finset.sum_smul, p2J_sum_Icc_neg_one (Finset.mem_powerset.1 hK)]
    split_ifs with hKG
    · rw [one_smul, hKG]
    · rw [zero_smul]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  simp only [Finset.mem_powerset_self, ite_true]

/-- If `F` is additive over the pairs of subsets of two disjoint nonempty sets `T₁`, `T₂`, its
Möbius transform vanishes at `T₁ ∪ T₂`. -/
theorem p2J_moebius_union (F : Finset α → M) (T₁ T₂ : Finset α) (h₁ : T₁.Nonempty)
    (h₂ : T₂.Nonempty) (hd : Disjoint T₁ T₂)
    (hadd : ∀ D₁ ⊆ T₁, ∀ D₂ ⊆ T₂, F (D₁ ∪ D₂) = F D₁ + F D₂) :
    ∑ D ∈ (T₁ ∪ T₂).powerset, (-1 : ℤ) ^ ((T₁ ∪ T₂) \ D).card • F D = 0 := by
  rw [sum_powerset_union_eq_sum_product T₁ T₂ hd]
  have hterm : ∀ p ∈ T₁.powerset ×ˢ T₂.powerset,
      (-1 : ℤ) ^ ((T₁ ∪ T₂) \ (p.1 ∪ p.2)).card • F (p.1 ∪ p.2) =
        (-1 : ℤ) ^ (T₂ \ p.2).card • ((-1 : ℤ) ^ (T₁ \ p.1).card • F p.1) +
          (-1 : ℤ) ^ (T₁ \ p.1).card • ((-1 : ℤ) ^ (T₂ \ p.2).card • F p.2) := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    have hcard : ((T₁ ∪ T₂) \ (p.1 ∪ p.2)).card = (T₁ \ p.1).card + (T₂ \ p.2).card := by
      rw [Finset.card_sdiff_of_subset (Finset.union_subset_union hp.1 hp.2),
        Finset.card_sdiff_of_subset hp.1, Finset.card_sdiff_of_subset hp.2,
        Finset.card_union_of_disjoint hd,
        Finset.card_union_of_disjoint ((hd.mono_left hp.1).mono_right hp.2)]
      have := Finset.card_le_card hp.1
      have := Finset.card_le_card hp.2
      omega
    rw [hcard, hadd p.1 hp.1 p.2 hp.2, pow_add, smul_add, smul_smul, smul_smul,
      mul_comm ((-1 : ℤ) ^ (T₂ \ p.2).card)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_product,
    Finset.sum_product_right]
  simp only [← Finset.sum_smul, p2J_sum_powerset_neg_one T₁ h₁,
    p2J_sum_powerset_neg_one T₂ h₂, zero_smul, Finset.sum_const_zero, add_zero]

end moebius

/-! ### The support expansion -/

section support

variable {W : Type*} [DecidableEq W] {R : Type*} [CommRing R]

/-- **`H_m[Q_Λ] = Σ_{A ⊆ Λ} U_m(A)`** (the single-fugacity form of (eq:supportsum)), for the
polynomials of any set weight. -/
theorem p2J_H_eq_sum_U (ω : Finset W → R) (m : ℕ) (Λ : Finset W) :
    p2B_H (exAH_gen ω Λ) m = ∑ A ∈ Λ.powerset, p2J_U ω m A :=
  (p2J_moebius (fun D ↦ p2B_H (exAH_gen ω D) m) Λ).symm

omit [DecidableEq W] in
/-- `Q_∅ = 1`. -/
theorem p2J_gen_empty (ω : Finset W → R) (hω : ω ∅ = 1) : exAH_gen ω ∅ = 1 := by
  simp [exAH_gen, hω]

/-- `U_m(∅) = 0`. -/
theorem p2J_U_empty (ω : Finset W → R) (hω : ω ∅ = 1) (m : ℕ) : p2J_U ω m ∅ = 0 := by
  simp [p2J_U, p2J_gen_empty ω hω, p2B_H_one]

/-- **`Q_{A₁ ⊔ A₂} = Q_{A₁} Q_{A₂}`** when the weight is multiplicative over the pairs of subsets
of the two parts (proof of `lem:support`). -/
theorem p2J_gen_union (ω : Finset W → R) {D₁ D₂ : Finset W} (hd : Disjoint D₁ D₂)
    (hmul : ∀ S₁ ⊆ D₁, ∀ S₂ ⊆ D₂, ω (S₁ ∪ S₂) = ω S₁ * ω S₂) :
    exAH_gen ω (D₁ ∪ D₂) = exAH_gen ω D₁ * exAH_gen ω D₂ := by
  unfold exAH_gen
  rw [sum_powerset_union_eq_sum_product D₁ D₂ hd, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun S₁ hS₁ ↦ Finset.sum_congr rfl fun S₂ hS₂ ↦ ?_
  rw [Finset.mem_powerset] at hS₁ hS₂
  rw [hmul S₁ hS₁ S₂ hS₂, Finset.card_union_of_disjoint ((hd.mono_left hS₁).mono_right hS₂),
    monomial_mul_monomial]

/-- `U_m(T₁ ⊔ T₂) = 0` for two nonempty parts over which the weight is multiplicative. -/
theorem p2J_U_union_eq_zero (ω : Finset W → R) (hω : ω ∅ = 1) (m : ℕ) (T₁ T₂ : Finset W)
    (h₁ : T₁.Nonempty) (h₂ : T₂.Nonempty) (hd : Disjoint T₁ T₂)
    (hmul : ∀ S₁ ⊆ T₁, ∀ S₂ ⊆ T₂, ω (S₁ ∪ S₂) = ω S₁ * ω S₂) :
    p2J_U ω m (T₁ ∪ T₂) = 0 := by
  refine p2J_moebius_union (fun D ↦ p2B_H (exAH_gen ω D) m) T₁ T₂ h₁ h₂ hd
    fun D₁ hD₁ D₂ hD₂ ↦ ?_
  show p2B_H (exAH_gen ω (D₁ ∪ D₂)) m = _
  rw [p2J_gen_union ω ((hd.mono_left hD₁).mono_right hD₂)
    fun S₁ hS₁ S₂ hS₂ ↦ hmul S₁ (hS₁.trans hD₁) S₂ (hS₂.trans hD₂)]
  simp only [p2B_H]
  rw [p2B_logDer_mul _ _ (by rw [exAH_gen_coeff_zero, hω]) (by rw [exAH_gen_coeff_zero, hω]),
    map_add]

/-- **(eq:disc), single-fugacity form.** If the weight is multiplicative over unions of two
sets joined by no edge of `G`, then `U_m(A) = 0` for every `A` that is not connected. -/
theorem p2J_U_eq_zero_of_not_conn (G : SimpleGraph W) (ω : Finset W → R) (hω : ω ∅ = 1)
    (hmul : ∀ S₁ S₂ : Finset W, Disjoint S₁ S₂ → (∀ a ∈ S₁, ∀ b ∈ S₂, ¬G.Adj a b) →
      ω (S₁ ∪ S₂) = ω S₁ * ω S₂)
    (m : ℕ) (A : Finset W) (hA : ¬p2J_conn G A) : p2J_U ω m A = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact p2J_U_empty ω hω m
  obtain ⟨T₁, T₂, h₁, h₂, hd, rfl, hsep⟩ := p2J_not_conn_split G A hne hA
  exact p2J_U_union_eq_zero ω hω m T₁ T₂ h₁ h₂ hd fun S₁ hS₁ S₂ hS₂ ↦
    hmul S₁ S₂ ((hd.mono_left hS₁).mono_right hS₂) fun a ha b hb ↦ hsep a (hS₁ ha) b (hS₂ hb)

/-! ### Transport along weight-preserving injections -/

omit [DecidableEq W] in
/-- An injection on `B` that preserves the weights of the subsets of `B` carries `Q_B` to the
polynomial of the image. -/
theorem p2J_gen_image {W' : Type*} [DecidableEq W'] (ω : Finset W → R) (ω' : Finset W' → R)
    (f : W → W') (B : Finset W) (hf : Set.InjOn f B) (hω : ∀ S ⊆ B, ω' (S.image f) = ω S) :
    exAH_gen ω' (B.image f) = exAH_gen ω B := by
  rw [exAH_gen, exAH_gen, Finset.powerset_image,
    Finset.sum_image (exAH_image_injOn_powerset f B hf)]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSB := Finset.mem_powerset.1 hS
  rw [hω S hSB, Finset.card_image_of_injOn (hf.mono (Finset.coe_subset.2 hSB))]

/-- **"`U_m(A)` depends only on the graph induced on `A`"**, in the form: an injection on `A`
that preserves the weights of the subsets of `A` preserves `U_m(A)`. -/
theorem p2J_U_image {W' : Type*} [DecidableEq W'] (ω : Finset W → R) (ω' : Finset W' → R)
    (f : W → W') (A : Finset W) (hf : Set.InjOn f A) (hω : ∀ S ⊆ A, ω' (S.image f) = ω S)
    (m : ℕ) : p2J_U ω' m (A.image f) = p2J_U ω m A := by
  rw [p2J_U, p2J_U, Finset.powerset_image,
    Finset.sum_image (exAH_image_injOn_powerset f A hf)]
  refine Finset.sum_congr rfl fun D hD ↦ ?_
  have hDA := Finset.mem_powerset.1 hD
  rw [← Finset.image_sdiff_of_injOn hf hDA,
    Finset.card_image_of_injOn (hf.mono (Finset.coe_subset.2 Finset.sdiff_subset)),
    p2J_gen_image ω ω' f D (hf.mono (Finset.coe_subset.2 hDA)) fun S hS ↦ hω S (hS.trans hDA)]

/-- `U_m` commutes with ring maps applied to the weight. -/
theorem p2J_U_map {R' : Type*} [CommRing R'] (φ : R →+* R') (ω : Finset W → R)
    (hω : ω ∅ = 1) (m : ℕ) (A : Finset W) :
    p2J_U (fun S ↦ φ (ω S)) m A = φ (p2J_U ω m A) := by
  rw [p2J_U, p2J_U, map_sum]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  have h : exAH_gen (fun S ↦ φ (ω S)) D = (exAH_gen ω D).map φ := by
    rw [exAH_gen, exAH_gen, Polynomial.map_sum]
    exact Finset.sum_congr rfl fun S _ ↦ (Polynomial.map_monomial φ).symm
  rw [h, p2B_H_map φ _ (by rw [exAH_gen_coeff_zero, hω]), map_zsmul]

end support

/-! ### Independent vertex fugacities: the exact support -/

section fugacities

variable {W : Type*} [DecidableEq W] {R : Type*} [CommRing R]

/-- The weight of `T` with vertex fugacities: `ω(T) ∏_{v ∈ T} t_v ∈ R[t_v : v ∈ W]`. The
polynomial `exAH_gen (p2J_mvWt ω) D` is `Q_D(t·𝐭)`, in which `t` records the total degree. -/
noncomputable def p2J_mvWt (ω : Finset W → R) (T : Finset W) : MvPolynomial W R :=
  MvPolynomial.C (ω T) * ∏ v ∈ T, MvPolynomial.X v

/-- Setting `t_v = 0` for `v ∉ D`, as a ring endomorphism of `R[t_v : v ∈ W]`. -/
noncomputable def p2J_restr (R : Type*) [CommRing R] (D : Finset W) :
    MvPolynomial W R →+* MvPolynomial W R :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    fun v ↦ if v ∈ D then (MvPolynomial.X v : MvPolynomial W R) else 0

/-- Setting `t_v = 1` for all `v`, as a ring map `R[t_v : v ∈ W] → R`. -/
noncomputable def p2J_evOne (W : Type*) (R : Type*) [CommRing R] : MvPolynomial W R →+* R :=
  MvPolynomial.eval₂Hom (RingHom.id R) fun _ ↦ 1

omit [DecidableEq W] in
/-- The weight with vertex fugacities specialises to `ω` at `t_v = 1`. -/
theorem p2J_evOne_mvWt (ω : Finset W → R) (T : Finset W) :
    p2J_evOne W R (p2J_mvWt ω T) = ω T := by
  simp [p2J_evOne, p2J_mvWt]

/-- "A monomial of support `U` survives the restriction to `D` precisely when `U ⊆ D`", for the
weights. -/
theorem p2J_restr_mvWt (ω : Finset W → R) (D T : Finset W) :
    p2J_restr R D (p2J_mvWt ω T) = if T ⊆ D then p2J_mvWt ω T else 0 := by
  rw [p2J_restr, p2J_mvWt, map_mul, MvPolynomial.eval₂Hom_C, map_prod]
  simp only [MvPolynomial.eval₂Hom_X']
  split_ifs with h
  · congr 1
    exact Finset.prod_congr rfl fun v hv ↦ by simp [h hv]
  · obtain ⟨v, hv, hvD⟩ := Finset.not_subset.mp h
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hv (by simp [hvD]))

/-- `Q_D = Q_A|_{t_v = 0, v ∉ D}` for `D ⊆ A`, with vertex fugacities. -/
theorem p2J_restr_gen (ω : Finset W → R) {D A : Finset W} (hDA : D ⊆ A) :
    (exAH_gen (p2J_mvWt ω) A).map (p2J_restr R D) = exAH_gen (p2J_mvWt ω) D := by
  rw [exAH_gen, exAH_gen, Polynomial.map_sum]
  simp only [Polynomial.map_monomial, p2J_restr_mvWt]
  have h : ∀ S ∈ A.powerset, (monomial S.card) (if S ⊆ D then p2J_mvWt ω S else 0) =
      if S ⊆ D then (monomial S.card) (p2J_mvWt ω S) else 0 := by
    intro S _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans hDA, h⟩⟩

/-- The coefficients of the restriction to `D`: a monomial survives iff its support lies in
`D`. -/
theorem p2J_coeff_restr (D : Finset W) (p : MvPolynomial W R) (e : W →₀ ℕ) :
    (p2J_restr R D p).coeff e = if e.support ⊆ D then p.coeff e else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    have hmon : p2J_restr R D (MvPolynomial.monomial u a) =
        if u.support ⊆ D then MvPolynomial.monomial u a else 0 := by
      rw [p2J_restr, MvPolynomial.eval₂Hom_monomial]
      split_ifs with h
      · rw [MvPolynomial.monomial_eq]
        congr 1
        exact Finset.prod_congr rfl fun v hv ↦ by simp [h hv]
      · obtain ⟨v, hv, hvD⟩ := Finset.not_subset.mp h
        refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hv ?_)
        simp [hvD, Finsupp.mem_support_iff.1 hv]
    rw [hmon]
    by_cases hue : u = e
    · subst hue
      by_cases hD : u.support ⊆ D <;> simp [hD]
    · have h0 : (MvPolynomial.monomial u a).coeff e = 0 := by
        rw [MvPolynomial.coeff_monomial]
        simp [hue]
      rw [h0]
      by_cases hD : u.support ⊆ D <;> simp [hD, h0]
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    split_ifs <;> simp

omit [DecidableEq W] in
/-- If the coefficient of `t^j` of `Q` is homogeneous of degree `j` in the vertex fugacities for
every `j`, then `H_m[Q]` is homogeneous of degree `m`. -/
theorem p2J_H_isHomogeneous (Q : (MvPolynomial W R)[X]) (hQ0 : Q.coeff 0 = 1)
    (hQ : ∀ j, (Q.coeff j).IsHomogeneous j) (m : ℕ) : (p2B_H Q m).IsHomogeneous m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rw [p2B_H_rec Q hQ0 m]
    refine MvPolynomial.IsHomogeneous.sub ?_ ?_
    · have h := (MvPolynomial.isHomogeneous_C W (m : R)).mul (hQ m)
      rwa [zero_add, map_natCast] at h
    · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have h := (hQ j).mul (ih (m - j) (by omega))
      rwa [show j + (m - j) = m by omega] at h

omit [DecidableEq W] in
/-- The weight of `T` with vertex fugacities is homogeneous of degree `|T|`. -/
theorem p2J_mvWt_isHomogeneous (ω : Finset W → R) (T : Finset W) :
    (p2J_mvWt ω T).IsHomogeneous T.card := by
  have h := (MvPolynomial.isHomogeneous_C W (ω T)).mul
    (MvPolynomial.IsHomogeneous.prod T (fun v ↦ (MvPolynomial.X v : MvPolynomial W R))
      (fun _ ↦ 1) fun v _ ↦ MvPolynomial.isHomogeneous_X R v)
  rwa [zero_add, Finset.sum_const, smul_eq_mul, mul_one] at h

omit [DecidableEq W] in
/-- The coefficient of `t^j` of `Q_D(t·𝐭)` is homogeneous of degree `j`. -/
theorem p2J_gen_mvWt_coeff_isHomogeneous (ω : Finset W → R) (D : Finset W) (j : ℕ) :
    ((exAH_gen (p2J_mvWt ω) D).coeff j).IsHomogeneous j := by
  rw [exAH_gen, Polynomial.finsetSum_coeff]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun S _ ↦ ?_
  by_cases h : S.card = j
  · subst h
    rw [Polynomial.coeff_monomial_same]
    exact p2J_mvWt_isHomogeneous ω S
  · rw [Polynomial.coeff_monomial_of_ne _ (by omega)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

/-- **Exact support (the content of (eq:supportsum) and (eq:ord)).** With independent vertex
fugacities, every monomial of `U_m(A)` has support exactly `A` and total degree `m`. -/
theorem p2J_coeff_mvU (ω : Finset W → R) (hω : ω ∅ = 1) (m : ℕ) (A : Finset W) (e : W →₀ ℕ)
    (he : (p2J_U (p2J_mvWt ω) m A).coeff e ≠ 0) : e.support = A ∧ e.degree = m := by
  have hω' : p2J_mvWt ω ∅ = 1 := by simp [p2J_mvWt, hω]
  have hgen0 : ∀ D : Finset W, (exAH_gen (p2J_mvWt ω) D).coeff 0 = 1 := fun D ↦ by
    rw [exAH_gen_coeff_zero, hω']
  have hF : ∀ D ∈ A.powerset, (p2B_H (exAH_gen (p2J_mvWt ω) D) m).coeff e =
      if e.support ⊆ D then (p2B_H (exAH_gen (p2J_mvWt ω) A) m).coeff e else 0 := by
    intro D hD
    rw [← p2J_restr_gen ω (Finset.mem_powerset.1 hD), p2B_H_map _ _ (hgen0 A), p2J_coeff_restr]
  have hsum : (p2J_U (p2J_mvWt ω) m A).coeff e =
      (∑ D ∈ A.powerset.filter (fun D ↦ e.support ⊆ D), (-1 : ℤ) ^ (A \ D).card) •
        (p2B_H (exAH_gen (p2J_mvWt ω) A) m).coeff e := by
    rw [p2J_U, MvPolynomial.coeff_sum, Finset.sum_smul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun D hD ↦ ?_
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hF D hD]
    split_ifs <;> simp
  rw [hsum] at he
  have hc : (p2B_H (exAH_gen (p2J_mvWt ω) A) m).coeff e ≠ 0 := fun h ↦ he (by rw [h, smul_zero])
  have hs : ∑ D ∈ A.powerset.filter (fun D ↦ e.support ⊆ D), (-1 : ℤ) ^ (A \ D).card ≠ 0 :=
    fun h ↦ he (by rw [h, zero_smul])
  have hdeg : e.degree = m := by
    by_contra hne
    exact hc ((p2J_H_isHomogeneous _ (hgen0 A)
      (p2J_gen_mvWt_coeff_isHomogeneous ω A) m).coeff_eq_zero hne)
  refine ⟨?_, hdeg⟩
  by_contra hne
  apply hs
  by_cases hsub : e.support ⊆ A
  · have hIcc : A.powerset.filter (fun D ↦ e.support ⊆ D) = Finset.Icc e.support A := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_Icc]
      exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩
    rw [hIcc, p2J_sum_Icc_neg_one_compl hsub]
    simp [hne]
  · exact Finset.sum_eq_zero fun D hD ↦ absurd ((Finset.mem_filter.1 hD).2.trans
      (Finset.mem_powerset.1 (Finset.mem_filter.1 hD).1)) hsub

/-- **(eq:ord), single-fugacity form.** `U_m(A) = 0` as soon as `|A| > m`: "each vertex of `A`
contributes at least one power of `t` after specialization". -/
theorem p2J_U_eq_zero_of_card (ω : Finset W → R) (hω : ω ∅ = 1) (m : ℕ) (A : Finset W)
    (h : m < A.card) : p2J_U ω m A = 0 := by
  have hω' : p2J_mvWt ω ∅ = 1 := by simp [p2J_mvWt, hω]
  have h0 : p2J_U (p2J_mvWt ω) m A = 0 := by
    ext e
    by_contra hne
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hne
    obtain ⟨hs, hd⟩ := p2J_coeff_mvU ω hω m A e hne
    have hcard : A.card ≤ e.degree := by
      rw [← hs, Finsupp.degree_apply, Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun v hv ↦ Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv)
    omega
  have h1 := p2J_U_map (p2J_evOne W R) (p2J_mvWt ω) hω' m A
  simp only [p2J_evOne_mvWt] at h1
  rw [h1, h0, map_zero]

open Classical in
/-- **`H_m[Q_G](y) = Σ_{A ⊆ Λ connected, 1 ≤ |A| ≤ m} U_m(A)`** (display after `lem:support`),
for a graph `G`, a finite vertex set `Λ` and any set weight with `ω(∅) = 1` that is
multiplicative over unions of two sets joined by no edge of `G`. -/
theorem p2J_H_eq_sum_conn (G : SimpleGraph W) (ω : Finset W → R) (hω : ω ∅ = 1)
    (hmul : ∀ S₁ S₂ : Finset W, Disjoint S₁ S₂ → (∀ a ∈ S₁, ∀ b ∈ S₂, ¬G.Adj a b) →
      ω (S₁ ∪ S₂) = ω S₁ * ω S₂)
    (m : ℕ) (Λ : Finset W) :
    p2B_H (exAH_gen ω Λ) m =
      ∑ A ∈ Λ.powerset.filter (fun A ↦ p2J_conn G A ∧ 1 ≤ A.card ∧ A.card ≤ m),
        p2J_U ω m A := by
  rw [p2J_H_eq_sum_U, Finset.sum_filter_of_ne]
  intro A _ hne
  have hc : p2J_conn G A := by
    by_contra h
    exact hne (p2J_U_eq_zero_of_not_conn G ω hω hmul m A h)
  refine ⟨hc, p2J_conn_card_pos hc, ?_⟩
  by_contra h
  exact hne (p2J_U_eq_zero_of_card ω hω m A (by omega))

end fugacities

end Ising3D
