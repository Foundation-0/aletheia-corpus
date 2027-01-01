import Ising.PaperII.DifferentialAlgebra.Closure.Elim

set_option autoImplicit false

/-!
# Paper II, Appendix I: D-finiteness of the torus integrals (lem:period, stage P2R)

Source: `appendices/I-differential-transcendence.tex`, l.386-436 (audit entries I.44, I.45).

* `p2R_parts`: integration by parts,
  `Res_z (u ∂_z^γ h) = (-1)^{|γ|} Res_z ((∂_z^γ u) h)`;
* `p2R_dz_monomial`: `∂_z^γ z^β = ∏_j β_j (β_j - 1) ⋯ (β_j - γ_j + 1) z^{β - γ}`, which is zero if
  `γ_j > β_j` for some `j` and `β!` for `γ = β`;
* `p2R_period`: **lem:period**, every period is D-finite over `E(ξ)`.
-/

open MvPolynomial

namespace Ising3D

noncomputable section

universe u

variable {E : Type u} [Field E] {𝒦 : p2R_GermField E} {m : ℕ} (S : p2R_TorusInt 𝒦 m)

/-! ## Residues -/

/-- The residue is linear over `E[ξ]`: powers of `ξ`. -/
theorem p2R_res_xi_pow (a : ℕ) (h : S.H) : S.res (S.v none ^ a * h) = 𝒦.x ^ a * S.res h := by
  induction a with
  | zero => rw [pow_zero, pow_zero, one_mul, one_mul]
  | succ a ih => rw [pow_succ', pow_succ', mul_assoc, mul_assoc, S.res_xi, ih]

/-- The residue commutes with the powers of `∂_ξ`. -/
theorem p2R_res_dxi_pow (b : ℕ) (h : S.H) :
    S.res (((S.D none).toLinearMap ^ b) h) = (⇑𝒦.d)^[b] (S.res h) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [pow_succ', Function.iterate_succ_apply', ← ih]
    exact S.res_dxi _

/-- Integration by parts in one angular variable. -/
theorem p2R_parts_one (j : Fin m) (k : ℕ) (u h : S.H) :
    S.res (u * ((S.D (some j)).toLinearMap ^ k) h) =
      (-1) ^ k * S.res (((S.D (some j)).toLinearMap ^ k) u * h) := by
  induction k generalizing u h with
  | zero => rw [pow_zero, pow_zero, one_mul]; rfl
  | succ k ih =>
    have h1 : ∀ a b : S.H, S.res (a * S.D (some j) b) = -S.res (S.D (some j) a * b) := by
      intro a b
      have h2 := S.res_dz j (a * b)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, mul_comm b] at h2
      exact eq_neg_of_add_eq_zero_left h2
    have h3 : ((S.D (some j)).toLinearMap ^ (k + 1)) h =
        S.D (some j) (((S.D (some j)).toLinearMap ^ k) h) := by
      rw [pow_succ']
      rfl
    have h4 : ((S.D (some j)).toLinearMap ^ (k + 1)) u =
        ((S.D (some j)).toLinearMap ^ k) (S.D (some j) u) := by
      rw [pow_succ]
      rfl
    rw [h3, h1, ih, h4, pow_succ]
    ring

/-- The angular derivative `∂_z^γ = ∏_j ∂_{z_j}^{γ_j}` (l.370-372). -/
def p2R_dz (γ : Fin m → ℕ) : Module.End E S.H :=
  ((List.finRange m).map fun j ↦ (S.D (some j)).toLinearMap ^ γ j).prod

/-- A mixed derivative is a power of `∂_ξ` after an angular derivative. -/
theorem p2R_mixed_eq (a : Option (Fin m) → ℕ) (h : S.H) :
    p2R_mixed S a h =
      ((S.D none).toLinearMap ^ a none) (p2R_dz S (fun j ↦ a (some j)) h) :=
  rfl

/-- **Integration by parts** (l.424-428): for every integrand `u`, in particular for
`u = z^β`, `Res_z (u ∂_z^γ h) = (-1)^{|γ|} Res_z ((∂_z^γ u) h)`. -/
theorem p2R_parts (γ : Fin m → ℕ) (u h : S.H) :
    S.res (u * p2R_dz S γ h) = (-1) ^ (∑ j, γ j) * S.res (p2R_dz S γ u * h) := by
  have hlist : ∀ (l : List (Fin m)) (u h : S.H),
      S.res (u * (l.map fun j ↦ (S.D (some j)).toLinearMap ^ γ j).prod h) =
        (-1) ^ (l.map γ).sum *
          S.res ((l.map fun j ↦ (S.D (some j)).toLinearMap ^ γ j).prod u * h) := by
    intro l
    induction l with
    | nil =>
      intro u h
      rw [List.map_nil, List.map_nil, List.sum_nil, pow_zero, one_mul]
      rfl
    | cons j l ih =>
      intro u h
      have hcomm : Commute ((S.D (some j)).toLinearMap ^ γ j)
          (l.map fun j ↦ (S.D (some j)).toLinearMap ^ γ j).prod := by
        refine Commute.list_prod_right _ _ fun x hx ↦ ?_
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
        exact (p2R_D_commute S (some j) (some i)).pow_pow _ _
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, hcomm.eq]
      have h1 : ((l.map fun j ↦ (S.D (some j)).toLinearMap ^ γ j).prod *
          (S.D (some j)).toLinearMap ^ γ j) h =
          ((S.D (some j)).toLinearMap ^ γ j)
            ((l.map fun j ↦ (S.D (some j)).toLinearMap ^ γ j).prod h) := by
        rw [← hcomm.eq]
        rfl
      rw [h1, p2R_parts_one, ih, pow_add, mul_assoc]
      rfl
  have h1 := hlist (List.finRange m) u h
  rwa [← Fin.sum_univ_def] at h1

/-! ## Monomials in the angular variables -/

/-- The monomial `z^β = ∏_j z_j^{β_j}`. -/
def p2R_zmon (β : Fin m → ℕ) : S.H := ∏ j, S.v (some j) ^ β j

/-- The Leibniz rule for a finite product. -/
theorem p2R_deriv_prod {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq ι]
    (D : Derivation R A A) (s : Finset ι) (f : ι → A) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) • D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Derivation.leibniz, ih, Finset.sum_insert has,
      Finset.erase_insert has, add_comm, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hai : a ≠ i := fun h ↦ has (h ▸ hi)
    rw [Finset.erase_insert_of_ne hai, Finset.prod_insert fun h ↦ has (Finset.mem_of_mem_erase h),
      smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- `∂_ξ z^β = 0`. -/
theorem p2R_dxi_zmon (β : Fin m → ℕ) : S.D none (p2R_zmon S β) = 0 := by
  classical
  rw [p2R_zmon, p2R_deriv_prod]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Derivation.leibniz_pow, S.D_v]
  simp

/-- `∂_{z_j} z^β = β_j z^{β - e_j}`. -/
theorem p2R_dzj_zmon (β : Fin m → ℕ) (j : Fin m) :
    S.D (some j) (p2R_zmon S β) =
      ((β j : ℕ) : S.H) * p2R_zmon S (Function.update β j (β j - 1)) := by
  classical
  rw [p2R_zmon, p2R_deriv_prod, Finset.sum_eq_single j]
  · rw [Derivation.leibniz_pow, S.D_v]
    simp only [↓reduceIte]
    rw [p2R_zmon, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      Function.update_self, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
    have h1 : ∏ i ∈ Finset.univ.erase j, S.v (some i) ^ Function.update β j (β j - 1) i =
        ∏ i ∈ Finset.univ.erase j, S.v (some i) ^ β i :=
      Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [h1]
    ring
  · intro i _ hij
    have h1 : ¬ (some j = some i) := fun h0 ↦ hij (Option.some_injective _ h0).symm
    rw [Derivation.leibniz_pow, S.D_v]
    simp only [h1, ↓reduceIte, smul_zero]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

/-- `∂_{z_j}^k z^β = β_j (β_j - 1) ⋯ (β_j - k + 1) z^{β - k e_j}`. -/
theorem p2R_dzj_pow_zmon (β : Fin m → ℕ) (j : Fin m) (k : ℕ) :
    ((S.D (some j)).toLinearMap ^ k) (p2R_zmon S β) =
      (((β j).descFactorial k : ℕ) : S.H) * p2R_zmon S (Function.update β j (β j - k)) := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change S.D (some j) (((S.D (some j)).toLinearMap ^ k) (p2R_zmon S β)) = _
    rw [ih, Derivation.leibniz, p2R_dzj_zmon, Derivation.map_natCast, smul_zero, add_zero,
      smul_eq_mul, Function.update_self, Function.update_idem, Nat.descFactorial_succ, Nat.sub_sub,
      Nat.cast_mul]
    ring

/-- **The derivatives of `z^β`** (l.429-431):
`∂_z^γ z^β = ∏_j β_j (β_j - 1) ⋯ (β_j - γ_j + 1) z^{β - γ}`. -/
theorem p2R_dz_monomial (β γ : Fin m → ℕ) :
    p2R_dz S γ (p2R_zmon S β) =
      ((∏ j, (β j).descFactorial (γ j) : ℕ) : S.H) * p2R_zmon S (fun j ↦ β j - γ j) := by
  classical
  have hlist : ∀ l : List (Fin m), l.Nodup →
      (l.map fun j ↦ (S.D (some j)).toLinearMap ^ γ j).prod (p2R_zmon S β) =
        (((l.map fun j ↦ (β j).descFactorial (γ j)).prod : ℕ) : S.H) *
          p2R_zmon S (fun j ↦ if j ∈ l then β j - γ j else β j) := by
    intro l
    induction l with
    | nil =>
      intro _
      simp
    | cons j l ih =>
      intro hl
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.prod_cons]
      change ((S.D (some j)).toLinearMap ^ γ j)
        ((l.map fun j ↦ (S.D (some j)).toLinearMap ^ γ j).prod (p2R_zmon S β)) = _
      have hcast : ∀ (n : ℕ) (h : S.H), ((S.D (some j)).toLinearMap ^ γ j) ((n : S.H) * h) =
          (n : S.H) * ((S.D (some j)).toLinearMap ^ γ j) h := by
        intro n h
        rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
      rw [ih hl.2, hcast, p2R_dzj_pow_zmon, ← mul_assoc]
      simp only [hl.1, ↓reduceIte, List.map_cons, List.prod_cons]
      rw [← Nat.cast_mul, mul_comm (l.map _).prod]
      congr 2
      funext i
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
  have h1 := hlist (List.finRange m) (List.nodup_finRange m)
  rw [← Fin.prod_univ_def] at h1
  simp only [List.mem_finRange, ↓reduceIte] at h1
  exact h1

/-- `∂_ξ` commutes with multiplication by `z^β`. -/
theorem p2R_dxi_pow_zmon (β : Fin m → ℕ) (b : ℕ) (h : S.H) :
    p2R_zmon S β * ((S.D none).toLinearMap ^ b) h =
      ((S.D none).toLinearMap ^ b) (p2R_zmon S β * h) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [pow_succ']
    change p2R_zmon S β * S.D none (((S.D none).toLinearMap ^ b) h) =
      S.D none (((S.D none).toLinearMap ^ b) (p2R_zmon S β * h))
    rw [← ih, Derivation.leibniz, p2R_dxi_zmon, smul_zero, add_zero, smul_eq_mul]

/-- **The residue of `z^β ∂_ξ^b ∂_z^γ h`** (l.424-434): it is
`(-1)^{|γ|} ∂_ξ^b Res_z ((∂_z^γ z^β) h)`. -/
theorem p2R_res_zmon_mixed (β : Fin m → ℕ) (a : Option (Fin m) → ℕ) (h : S.H) :
    S.res (p2R_zmon S β * p2R_mixed S a h) =
      (⇑𝒦.d)^[a none] ((-1) ^ (∑ j, a (some j)) *
        (((∏ j, (β j).descFactorial (a (some j)) : ℕ) : 𝒦.K) *
          S.res (p2R_zmon S (fun j ↦ β j - a (some j)) * h))) := by
  rw [p2R_mixed_eq, p2R_dxi_pow_zmon, p2R_res_dxi_pow, p2R_parts, p2R_dz_monomial, mul_assoc,
    ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

/-- Iterated derivatives of zero. -/
theorem p2R_iterate_zero (𝒦 : p2R_GermField E) (b : ℕ) : (⇑𝒦.d)^[b] 0 = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Function.iterate_succ_apply', ih, map_zero]

/-- Iterated derivatives are `E`-linear. -/
theorem p2R_iterate_eq_pow (𝒦 : p2R_GermField E) (b : ℕ) (f : 𝒦.K) :
    (⇑𝒦.d)^[b] f = ((𝒦.d : 𝒦.K →ₗ[E] 𝒦.K) ^ b) f := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    rfl

/-- The residue of `z^β ∂_ξ^b ∂_z^γ h` is zero if `γ_j > β_j` for some `j` (l.429-431). -/
theorem p2R_res_vanish (β : Fin m → ℕ) (a : Option (Fin m) → ℕ) (h : S.H) (j : Fin m)
    (hj : β j < a (some j)) : S.res (p2R_zmon S β * p2R_mixed S a h) = 0 := by
  rw [p2R_res_zmon_mixed, Finset.prod_eq_zero (Finset.mem_univ j)
    (Nat.descFactorial_eq_zero_iff_lt.mpr hj), Nat.cast_zero, zero_mul, mul_zero,
    p2R_iterate_zero]

/-- The residue of `z^β ∂_ξ^b ∂_z^β h` is `(-1)^{|β|} β! ∂_ξ^b Res_z h` (l.431-432). -/
theorem p2R_res_diag (β : Fin m → ℕ) (a : Option (Fin m) → ℕ) (h : S.H)
    (ha : ∀ j, a (some j) = β j) :
    S.res (p2R_zmon S β * p2R_mixed S a h) =
      ((-1) ^ (∑ j, β j) * ((∏ j, (β j).factorial : ℕ) : E)) • (⇑𝒦.d)^[a none] (S.res h) := by
  rw [p2R_res_zmon_mixed]
  have h1 : p2R_zmon S (fun j ↦ β j - a (some j)) = 1 := by
    rw [p2R_zmon]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [ha j, Nat.sub_self, pow_zero]
  have h2 : ∏ j, (β j).descFactorial (a (some j)) = ∏ j, (β j).factorial :=
    Finset.prod_congr rfl fun j _ ↦ by rw [ha j, Nat.descFactorial_self]
  have h3 : ∑ j, a (some j) = ∑ j, β j := Finset.sum_congr rfl fun j _ ↦ ha j
  rw [h1, h2, h3, one_mul, p2R_iterate_eq_pow, p2R_iterate_eq_pow, ← map_smul]
  congr 1
  rw [Algebra.smul_def, map_mul, map_pow, map_neg, map_one, map_natCast, mul_assoc]

/-! ## lem:period -/

/-- The product of the inverses of the angular variables, `(z_1 ⋯ z_m)⁻¹`. -/
def p2R_zinv : S.H := ∏ j, Ring.inverse (S.v (some j))

/-- `(z_1 ⋯ z_m)⁻¹ (z_1 ⋯ z_m) = 1`. -/
theorem p2R_zinv_mul : p2R_zinv S * ∏ j, S.v (some j) = 1 := by
  rw [p2R_zinv, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ ↦ Ring.inverse_mul_cancel _ (S.isUnit_z j)

/-- **The residue of a rational multiple of a jointly D-finite integrand is D-finite** (audit
I.45, the conclusion `L_β I = 0` of l.421-435): the componentwise minimal index `β` of a nonzero
operator in the relation of `p2R_elimination` gives, after multiplication by `z^β` and taking
residues, a nontrivial linear differential equation with coefficients in `E[ξ]`. -/
theorem p2R_residue_dfinite [CharZero E] (Φ : S.H) (hΦ : p2R_JointDFin S Φ) (g : S.H)
    (r : p2R_angRat S) (hg : p2R_fr S g = r * p2R_fr S Φ) : p2R_DFinx 𝒦 (S.res g) := by
  classical
  obtain ⟨q, c, hc0, hrel⟩ := p2R_elimination S Φ hΦ g r hg
  -- a minimal index `β` of a nonzero operator
  set B : Finset (Fin m → Fin (q + 1)) :=
    Finset.univ.filter fun γ ↦ ∃ a b, c (a, b, γ) ≠ 0 with hB
  have hBne : B.Nonempty := by
    obtain ⟨⟨a, b, γ⟩, hx⟩ := Function.ne_iff.mp hc0
    exact ⟨γ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, hx⟩⟩
  obtain ⟨β, hβB, hβmin⟩ := Finset.exists_min_image B (fun γ ↦ ∑ j, (γ j : ℕ)) hBne
  obtain ⟨a₀, b₀, hab⟩ := (Finset.mem_filter.mp hβB).2
  -- every other retained index exceeds `β` in some component
  have hother : ∀ γ ∈ B, γ ≠ β → ∃ j, (β j : ℕ) < γ j := by
    intro γ hγ hne
    by_contra hcon
    push Not at hcon
    have h1 := hβmin γ hγ
    have h2 : ∑ j, (γ j : ℕ) = ∑ j, (β j : ℕ) :=
      le_antisymm (Finset.sum_le_sum fun j _ ↦ hcon j) h1
    have h3 := (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hcon j).mp h2
    exact hne (funext fun j ↦ Fin.ext (h3 j (Finset.mem_univ j)))
  -- multiply by `z^β` and take residues
  set κ : E := (-1) ^ (∑ j, (β j : ℕ)) * ((∏ j, (β j : ℕ).factorial : ℕ) : E) with hκ
  have hκ0 : κ ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
    exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.factorial_ne_zero _)
  have hterm : ∀ x : Fin (q + 1) × Fin (q + 1) × (Fin m → Fin (q + 1)),
      S.res (p2R_zmon S (fun j ↦ (β j : ℕ)) *
        (c x • (S.v none ^ (x.1 : ℕ) * p2R_mixed S (p2R_idx x.2.1 x.2.2) g))) =
      if x.2.2 = β then (c x * κ) • (𝒦.x ^ (x.1 : ℕ) * (⇑𝒦.d)^[x.2.1] (S.res g)) else 0 := by
    rintro ⟨a, b, γ⟩
    have h1 : p2R_zmon S (fun j ↦ (β j : ℕ)) *
        (c (a, b, γ) • (S.v none ^ (a : ℕ) * p2R_mixed S (p2R_idx b γ) g)) =
        c (a, b, γ) • (S.v none ^ (a : ℕ) *
          (p2R_zmon S (fun j ↦ (β j : ℕ)) * p2R_mixed S (p2R_idx b γ) g)) := by
      rw [mul_smul_comm, mul_left_comm]
    dsimp only
    rw [h1, map_smul, p2R_res_xi_pow]
    by_cases hγ : γ = β
    · subst hγ
      simp only [↓reduceIte]
      rw [p2R_res_diag S (fun j ↦ (γ j : ℕ)) (p2R_idx b γ) g fun _ ↦ rfl, mul_smul_comm,
        smul_smul]
      rfl
    · simp only [hγ, ↓reduceIte]
      by_cases hc : c (a, b, γ) = 0
      · rw [hc, zero_smul]
      · obtain ⟨j, hj⟩ := hother γ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, hc⟩) hγ
        rw [p2R_res_vanish S (fun j ↦ (β j : ℕ)) (p2R_idx b γ) g j hj, mul_zero, smul_zero]
  have hres := congrArg (fun h ↦ S.res (p2R_zmon S (fun j ↦ (β j : ℕ)) * h)) hrel
  simp only [Finset.mul_sum, map_sum, mul_zero, map_zero] at hres
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Fintype.sum_prod_type] at hres
  simp only [Fintype.sum_prod_type] at hres
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hres
  -- the resulting differential equation
  refine (p2R_DFinx_iff_poly _).mpr ⟨q, fun b ↦ ∑ a, Polynomial.C (c (a, b, β)) *
    Polynomial.X ^ (a : ℕ), fun h0 ↦ hab ?_, ?_⟩
  · have h1 := congrArg (fun p : Polynomial E ↦ p.coeff (a₀ : ℕ)) (congrFun h0 b₀)
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Pi.zero_apply, Polynomial.coeff_zero, mul_ite, mul_one, mul_zero, Fin.val_inj] at h1
    simpa using h1
  · have h1 : κ • ∑ b : Fin (q + 1), Polynomial.aeval 𝒦.x (∑ a, Polynomial.C (c (a, b, β)) *
        Polynomial.X ^ (a : ℕ)) * (⇑𝒦.d)^[b] (S.res g) = 0 := by
      rw [← hres, Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, mul_comm (c _) κ,
        mul_smul κ (c (a, b, β)), Algebra.smul_def (c (a, b, β)), mul_assoc]
    exact (smul_eq_zero.mp h1).resolve_left hκ0

/-- **lem:period** (audit I.44; App. I l.386-388). Let `Φ` be an integrand whose mixed partial
derivatives in `ξ, z_1, …, z_m` span a finite-dimensional vector space over `E(ξ, z)`. Then the
angular integral `⟨Φ⟩_m` is D-finite over `E(ξ)`. -/
theorem p2R_period [CharZero E] (Φ : S.H) (hΦ : p2R_JointDFin S Φ) :
    p2R_DFinx 𝒦 (p2R_mean S Φ) := by
  -- the angular measure is absorbed into `g = Φ / (z_1 ⋯ z_m)`
  have hw := p2R_ev_mem S (∏ j, X (some j))
  have hev : p2R_ev S (∏ j, X (some j)) = ∏ j, S.v (some j) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ MvPolynomial.aeval_X _ _
  rw [hev] at hw
  refine p2R_residue_dfinite S Φ hΦ _ ⟨_, (p2R_angRat S).inv_mem hw⟩ ?_
  have h1 := congrArg (p2R_fr S) (p2R_zinv_mul S)
  rw [map_mul, map_one] at h1
  have h2 : p2R_fr S (p2R_zinv S) = (p2R_fr S (∏ j, S.v (some j)))⁻¹ :=
    eq_inv_of_mul_eq_one_left h1
  change p2R_fr S (Φ * p2R_zinv S) = (p2R_fr S (∏ j, S.v (some j)))⁻¹ * p2R_fr S Φ
  rw [map_mul, h2, mul_comm]

/-- lem:period for the set of periods of (eq:periods). -/
theorem p2R_periods_dfinite [CharZero E] (𝒦 : p2R_GermField E) :
    ∀ I ∈ p2R_periods 𝒦, p2R_DFinx 𝒦 I := by
  rintro _ ⟨m, S, Φ, hΦ, rfl⟩
  exact p2R_period S Φ hΦ

end

end Ising3D
