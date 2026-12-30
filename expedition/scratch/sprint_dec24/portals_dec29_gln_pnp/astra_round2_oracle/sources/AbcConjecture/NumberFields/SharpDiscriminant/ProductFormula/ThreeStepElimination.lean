module
public import AbcConjecture.NumberFields.SharpDiscriminant.ProductFormula.Statements

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Master
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem dLe_mono_right {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : weightedDegreeLE p dep K ω γ ≤ weightedDegreeLE p dep K ω γ' :=
  fun _ hQ => mem_dLe.2 fun a ha => (mem_dLe.1 hQ a ha).trans h

theorem one_mem_dLe {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : O K dep) ∈ weightedDegreeLE p dep K ω γ := by
  have h0 : (1 : O K dep) ∈ weightedDegreeLE p dep K ω 0 := by
    simpa using dLe_pow (p := p) (ω := ω) (γ := 0) (Q := (0 : O K dep)) (zero_mem _) 0
  exact dLe_mono_right h h0

theorem mem_mul_of_le {M M' N N' : Submodule K (O K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : O K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  (mul_le_mul' hM hN : M * N ≤ M' * N') hx

theorem dLe_mul_dLe_le {ω : ι → ℝ} (γ γ' : ℝ) :
    weightedDegreeLE p dep K ω γ * weightedDegreeLE p dep K ω γ' ≤ weightedDegreeLE p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ hQ _ hR => dLe_mul hQ hR

theorem mul_mem_mul_dLe {ω : ι → ℝ} {M : Submodule K (O K dep)} {s t : ℝ} {x y : O K dep}
    (hx : x ∈ M * weightedDegreeLE p dep K ω s) (hy : y ∈ weightedDegreeLE p dep K ω t) : x * y ∈ M * weightedDegreeLE p dep K ω (s + t) := by
  have := Submodule.mul_mem_mul hx hy
  rw [mul_assoc M] at this
  exact mem_mul_of_le le_rfl (dLe_mul_dLe_le s t) this

theorem mem_mul_dLe_of_le {ω : ι → ℝ} {M M' : Submodule K (O K dep)} {s s' : ℝ} {x : O K dep}
    (hM : M ≤ M') (hs : s ≤ s') (hx : x ∈ M * weightedDegreeLE p dep K ω s) : x ∈ M' * weightedDegreeLE p dep K ω s' :=
  mem_mul_of_le hM (dLe_mono_right hs) hx

theorem mem_mul_dLe_of_mem {ω : ι → ℝ} {M : Submodule K (O K dep)} {s : ℝ} (hs : 0 ≤ s) {x : O K dep}
    (hx : x ∈ M) : x ∈ M * weightedDegreeLE p dep K ω s := by
  have h := Submodule.mul_mem_mul hx (one_mem_dLe (p := p) (dep := dep) (K := K) (ω := ω) hs)
  rwa [mul_one] at h

omit [Fact p.Prime] in
theorem mem_span_one_sup_mul {ω : ι → ℝ} (S S' : Submodule K (O K dep)) {s : ℝ} {x : O K dep}
    (hx : x ∈ weightedDegreeLE p dep K ω s) : x ∈ (Submodule.span K {(1 : O K dep)} ⊔ S ⊔ S') * weightedDegreeLE p dep K ω s := by
  have h := Submodule.mul_mem_mul (Submodule.mem_sup_left (T := S') (Submodule.mem_sup_left (T := S)
    (Submodule.mem_span_singleton_self (R := K) (1 : O K dep)))) hx
  rwa [one_mul] at h

theorem mem_span_sup_mul_of_mul_mem {N M : Submodule K (O K dep)} (hNM : N ≤ M) {v a g Y : O K dep}
    {k q s b : ℝ} (hv : v - (1 + a * g) ∈ N * weightedDegreeLE p dep K 1 k) (ha : a ∈ weightedDegreeLE p dep K 1 1)
    (hY : Y ∈ weightedDegreeLE p dep K 1 q) (hgY : g * Y ∈ M * weightedDegreeLE p dep K 1 s) (hq : q ≤ b) (hs : s + 1 ≤ b)
    (hkq : k + q ≤ b) : Y ∈ (Submodule.span K {v} ⊔ M) * weightedDegreeLE p dep K 1 b := by
  have e : Y = v * Y - (g * Y) * a - (v - (1 + a * g)) * Y := by ring
  rw [e]
  refine sub_mem (sub_mem ?_ ?_) ?_
  · exact mem_mul_of_le le_sup_left (dLe_mono_right hq)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) hY)
  · exact mem_mul_dLe_of_le le_sup_right hs (mul_mem_mul_dLe hgY ha)
  · exact mem_mul_dLe_of_le (hNM.trans le_sup_right) hkq (mul_mem_mul_dLe hv hY)
end

section places
variable {φ R : Type} [One R] (v : R) (u : φ → R) (f : φ)
theorem places_zero_none : places v u 0 none = v := rfl
theorem places_zero_some : places v u 0 (some f) = 1 := rfl
theorem places_one_none : places v u 1 none = 1 := rfl
theorem places_one_some : places v u 1 (some f) = u f := rfl
theorem places_two_none : places v u 2 none = v := rfl
theorem places_two_some : places v u 2 (some f) = 1 := rfl
end places

theorem mem_null_succ {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {r : Pt p κ (O K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → O K fun _ : ι => n} {j : ℕ}
    {x : O K fun _ : ι => n} (h1 : x ∈ weightedDegreeLE p _ K 1 k) (h2 : x ∈ weightedDegreeLE p _ K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ null₀ p K n k r ⊔ null p K n k r τ γ U j) * weightedDegreeLE p _ K 1 k) :
    x ∈ null p K n k r τ γ U (j + 1) := by
  rw [null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem null₀_mono {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {n k k' : ℕ} (hk : k ≤ k')
    (r : Pt p κ (O K fun _ : ι => n)) : null₀ p K n k r ≤ null₀ p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (dLe_mono_right (Nat.cast_le.2 hk)))

theorem threeStages : ThreeStages := by
  intro p _ K _ ι κ φ n k k' r τ γ v a g h t w ℓ u 𝒳 hk _ hv ha hg ht hw _ hℓ hℓτ h𝒳 h𝒳τ hX hgh hℓth
  have hk' : (2 * k + 2 : ℝ) ≤ k' := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN := null₀_mono (K := K) (ι := ι) (n := n) (show k ≤ k' by omega) r
  have stage1 : ∀ f, ∀ X ∈ 𝒳, ∀ B ∈ weightedDegreeLE p _ K 1 k, X - u f * B ∈ weightedDegreeLE p _ K 1 k →
      X - u f * B ∈ weightedDegreeLE p _ K τ (γ 0) → g * (X - u f * B) ∈ null₀ p K n k r * weightedDegreeLE p _ K 1 k →
      X - u f * B ∈ null p K n k' r τ γ (places v u) 1 := by
    intro f X _ B _ hY hYτ hgY
    refine mem_null_succ (j := 0) (dLe_mono_right (by linarith) hY) hYτ ?_
    rintro (_ | f')
    · rw [places_zero_none]
      have := mem_span_sup_mul_of_mul_mem (b := k') le_rfl hv ha hY hgY (by linarith) (by linarith) (by linarith)
      exact mem_mul_dLe_of_le (sup_le (le_sup_left.trans le_sup_left) (hN.trans (le_sup_right.trans le_sup_left)))
        le_rfl this
    · rw [places_zero_some]
      exact mem_span_one_sup_mul _ _ (dLe_mono_right (by linarith) hY)
  have stage2 : 𝒳 ≤ null p K n k' r τ γ (places v u) 2 := by
    intro X hX𝒳
    refine mem_null_succ (j := 1) (dLe_mono_right (by linarith) (h𝒳 hX𝒳)) (h𝒳τ hX𝒳) ?_
    rintro (_ | f)
    · rw [places_one_none]
      exact mem_span_one_sup_mul _ _ (dLe_mono_right (by linarith) (h𝒳 hX𝒳))
    · obtain ⟨B, hB, hY, hYτ, hgY⟩ := hX f X hX𝒳
      rw [places_one_some]
      have e : X = u f * B + (X - u f * B) := by ring
      rw [e]
      refine add_mem ?_ ?_
      · exact mem_mul_of_le (le_sup_left.trans le_sup_left) (dLe_mono_right (by linarith))
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (u f)) hB)
      · exact mem_mul_dLe_of_le le_sup_right le_rfl
          (mem_mul_dLe_of_mem (by linarith) (stage1 f X hX𝒳 B hB hY hYτ hgY))
  refine mem_null_succ (j := 2) (dLe_mono_right (by linarith) hℓ) hℓτ ?_
  rintro (_ | f)
  · rw [places_two_none]
    have hgℓ : g * ℓ ∈ (𝒳 ⊔ null₀ p K n k r ⊔ Submodule.span K {v}) * weightedDegreeLE p _ K 1 (k + 1) := by
      have e : g * ℓ = (g * h) * t + v * (g * w) + (ℓ - (t * h + v * w)) * g := by ring
      rw [e]
      refine add_mem (add_mem ?_ ?_) ?_
      · exact mem_mul_dLe_of_le le_sup_left le_rfl (mul_mem_mul_dLe hgh ht)
      · exact mem_mul_of_le le_sup_right le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) (dLe_mul hg hw))
      · exact mem_mul_dLe_of_le ((le_sup_right).trans le_sup_left) (by linarith)
          (Submodule.mul_mem_mul hℓth hg)
    have := mem_span_sup_mul_of_mul_mem (b := k') (le_sup_right.trans le_sup_left) hv ha hℓ hgℓ
      (by linarith) (by linarith) (by linarith)
    refine mem_mul_dLe_of_le ?_ le_rfl this
    refine sup_le (le_sup_left.trans le_sup_left) (sup_le (sup_le ?_ ?_) (le_sup_left.trans le_sup_left))
    · exact stage2.trans le_sup_right
    · exact hN.trans (le_sup_right.trans le_sup_left)
  · rw [places_two_some]
    exact mem_span_one_sup_mul _ _ (dLe_mono_right (by linarith) hℓ)

end AbcNumberFields.SharpDiscriminant.Master
