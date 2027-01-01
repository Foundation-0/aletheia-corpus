import Ising.Shared.Theta.Series.Definitions

/-!
# Stage D (generic part): Artin–Schreier towers, the base case, Frobenius twist, stabilisation

Stages D1, D2, D4 (monotonicity), D7 and D8 of the characteristic-two field theorem (see
`ThetaTowerDefs.lean`); everything here is independent of the `q`-series identities.

* D1, `thetaTower_artinSchreier`: the Artin–Schreier tower lemma. If `c ∉ ℘(K)`
  (`℘ t = t² + t`) and `b₀ = 0`, `b₁ = 1`, `b_{n+2}² + b_{n+1} b_{n+2} = c^{4ⁿ} (b_{n+1} + b_n)²`
  with all `b_{n+1} ≠ 0`, then `[K(b₁, …, b_{n+1}) : K] = 2ⁿ`. The proof carries the two
  sibling-normalised parameters `c^{4ⁿ} (b'/b)²`, `c^{4ⁿ} (b/b')²` through the induction
  (`thetaTower_as_tower`); each step is a comparison of coefficients in the basis `{1, w}` of a
  quadratic extension (`thetaTower_as_repr`, `thetaTower_as_unique`, `thetaTower_as_finrank`,
  `thetaTower_as_not_wp`). No Galois theory is used.
* D2, `modTwo_beta_not_wp`, `modTwo_beta4_not_wp`: `β = z/(1+z)⁴` and `β⁴` are not of the form
  `t² + t` in `F₂(z)`. Proof by Laurent expansion at `z = 1` (`modTwo_exists_shift`), where the
  equation becomes `x² + z² x = z + z²`, which has no solution in `F₂((z))` by comparison of
  orders (`modTwo_laurent_no_root`).
* D4 (easy part), `thetaTower_mono`, `thetaTower_mono4`, `thetaTower_field4_le`.
* D7, `modTwo_frobenius_adjoin`: `a ∈ k(S) ⟹ a⁴ ∈ k(S⁴)`.
* D8, `thetaTower_stabilization`: the stabilisation lemma replacing the linear ordering of the
  subfields of a cyclic `2`-power extension.
-/

open PowerSeries

namespace Ising3D

/-! ## D1: the Artin–Schreier tower lemma -/

section ArtinSchreier

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]

/-- Uniqueness of the representation `a + b w` over a field `M` not containing a root of
`T² + T = A`: if `w² + w = A`, `A ∉ ℘(M)` and `a + b w = 0` with `a, b ∈ M`, then `a = b = 0`. -/
theorem thetaTower_as_unique (M : IntermediateField K Ω) (w A : Ω) (hw : w ^ 2 + w = A)
    (hnot : ∀ t ∈ M, t ^ 2 + t ≠ A) {a b : Ω} (ha : a ∈ M) (hb : b ∈ M)
    (h : a + b * w = 0) : a = 0 ∧ b = 0 := by
  have hb0 : b = 0 := by
    by_contra hb0
    have hwM : w ∈ M := by
      have : w = -a / b := by
        field_simp
        linear_combination h
      rw [this]
      exact M.div_mem (M.neg_mem ha) hb
    exact hnot w hwM hw
  rw [hb0, zero_mul, add_zero] at h
  exact ⟨h, hb0⟩

/-- Elements of a quadratic Artin–Schreier extension: if `w² + w = A` with `A ∉ ℘(M)` and every
element of `S` has the form `a + b w` with `a, b ∈ M`, so does every element of `K(S)`. -/
theorem thetaTower_as_repr (M : IntermediateField K Ω) (w A : Ω) (hw : w ^ 2 + w = A)
    (hA : A ∈ M) (hnot : ∀ t ∈ M, t ^ 2 + t ≠ A) (S : Set Ω)
    (hS : ∀ x ∈ S, ∃ a ∈ M, ∃ b ∈ M, x = a + b * w) (x : Ω)
    (hx : x ∈ IntermediateField.adjoin K S) : ∃ a ∈ M, ∃ b ∈ M, x = a + b * w := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r => exact ⟨algebraMap K Ω r, M.algebraMap_mem r, 0, M.zero_mem, by ring⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', rfl⟩ := hy
    exact ⟨a + a', M.add_mem ha ha', b + b', M.add_mem hb hb', by ring⟩
  | inv x _ hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    by_cases hN : a ^ 2 - a * b - b ^ 2 * A = 0
    · have hb0 : b = 0 := by
        by_contra hb0
        refine hnot (-a / b) (M.div_mem (M.neg_mem ha) hb) ?_
        field_simp
        linear_combination hN
      have ha0 : a = 0 := by
        rw [hb0] at hN
        simpa using hN
      exact ⟨0, M.zero_mem, 0, M.zero_mem, by rw [ha0, hb0]; simp⟩
    · refine ⟨(a - b) / (a ^ 2 - a * b - b ^ 2 * A), M.div_mem (M.sub_mem ha hb)
        (M.sub_mem (M.sub_mem (pow_mem ha 2) (M.mul_mem ha hb)) (M.mul_mem (pow_mem hb 2) hA)),
        -b / (a ^ 2 - a * b - b ^ 2 * A), M.div_mem (M.neg_mem hb)
        (M.sub_mem (M.sub_mem (pow_mem ha 2) (M.mul_mem ha hb)) (M.mul_mem (pow_mem hb 2) hA)),
        ?_⟩
      have key : (a + b * w) * (a - b + -b * w) = a ^ 2 - a * b - b ^ 2 * A := by
        linear_combination (-b ^ 2) * hw
      refine inv_eq_of_mul_eq_one_right ?_
      have e : (a - b) / (a ^ 2 - a * b - b ^ 2 * A) + -b / (a ^ 2 - a * b - b ^ 2 * A) * w =
          (a - b + -b * w) / (a ^ 2 - a * b - b ^ 2 * A) := by
        ring
      rw [e, ← mul_div_assoc, key, div_self hN]
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', rfl⟩ := hy
    refine ⟨a * a' + b * b' * A, M.add_mem (M.mul_mem ha ha') (M.mul_mem (M.mul_mem hb hb') hA),
      a * b' + a' * b - b * b', M.sub_mem (M.add_mem (M.mul_mem ha hb') (M.mul_mem ha' hb))
        (M.mul_mem hb hb'), ?_⟩
    linear_combination (b * b') * hw

/-- **Degree doubling** in a quadratic Artin–Schreier step: if `M ≤ M'`, `w ∈ M'`,
`w² + w = A ∉ ℘(M)` and every element of `M'` has the form `a + b w` with `a, b ∈ M`, then
`[M' : K] = 2 [M : K]`. -/
theorem thetaTower_as_finrank (M M' : IntermediateField K Ω) [FiniteDimensional K M] (w A : Ω)
    (hw : w ^ 2 + w = A) (hnot : ∀ t ∈ M, t ^ 2 + t ≠ A) (hMM' : M ≤ M') (hwM' : w ∈ M')
    (hrep : ∀ x ∈ M', ∃ a ∈ M, ∃ b ∈ M, x = a + b * w) :
    Module.finrank K M' = 2 * Module.finrank K M := by
  let φ : (M × M) →ₗ[K] M' :=
    { toFun := fun p ↦ ⟨(p.1 : Ω) + (p.2 : Ω) * w,
        M'.add_mem (hMM' p.1.2) (M'.mul_mem (hMM' p.2.2) hwM')⟩
      map_add' := fun p q ↦ Subtype.ext (by
        simp only [Prod.fst_add, Prod.snd_add, IntermediateField.coe_add]
        ring)
      map_smul' := fun c p ↦ Subtype.ext (by
        simp only [Prod.smul_fst, Prod.smul_snd, IntermediateField.coe_smul, RingHom.id_apply,
          smul_add, smul_mul_assoc]) }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ h
    have h0 : (a : Ω) + (b : Ω) * w = 0 := congrArg Subtype.val h
    obtain ⟨ha, hb⟩ := thetaTower_as_unique M w A hw hnot a.2 b.2 h0
    exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
  have hsurj : Function.Surjective φ := by
    rintro ⟨x, hx⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := hrep x hx
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  rw [← (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_prod]
  ring

/-- In characteristic two, `t² + t = θ²` implies `(t + θ)² + (t + θ) = θ`. -/
theorem thetaTower_as_shift [CharP Ω 2] {t θ : Ω} (h : t ^ 2 + t = θ ^ 2) :
    (t + θ) ^ 2 + (t + θ) = θ := by
  have h2 : (2 : Ω) = 0 := CharTwo.two_eq_zero
  linear_combination h + (θ ^ 2 + t * θ) * h2

/-- Propagation of non-solvability of Artin–Schreier equations through a quadratic step, by
comparison of the coefficients of `w`: if `w² + w = A`, `A, B ∉ ℘(M)` and `e, B ∈ M`, then no
`t = a + b w` with `a, b ∈ M` satisfies `t² + t = e + B w`. -/
theorem thetaTower_as_not_wp [CharP Ω 2] (M : IntermediateField K Ω) (w A B e : Ω)
    (hw : w ^ 2 + w = A) (hA : A ∈ M) (hnotA : ∀ t ∈ M, t ^ 2 + t ≠ A) (hB : B ∈ M)
    (hnotB : ∀ t ∈ M, t ^ 2 + t ≠ B) (he : e ∈ M) (t : Ω)
    (ht : ∃ a ∈ M, ∃ b ∈ M, t = a + b * w) : t ^ 2 + t ≠ e + B * w := by
  obtain ⟨a, ha, b, hb, rfl⟩ := ht
  intro hEq
  have h2 : (2 : Ω) = 0 := CharTwo.two_eq_zero
  have h0 : (a ^ 2 + a + b ^ 2 * A - e) + (b ^ 2 + b - B) * w = 0 := by
    linear_combination hEq - b ^ 2 * hw + (b ^ 2 * w - a * b * w) * h2
  have h1 := (thetaTower_as_unique M w A hw hnotA
    (M.sub_mem (M.add_mem (M.add_mem (pow_mem ha 2) ha) (M.mul_mem (pow_mem hb 2) hA)) he)
    (M.sub_mem (M.add_mem (pow_mem hb 2) hb) hB) h0).2
  exact hnotB b hb (sub_eq_zero.mp h1)

/-- The siblings `b_{n+1} + b_n` of an Artin–Schreier sequence do not vanish. -/
theorem thetaTower_as_sibling_ne_zero (γ : ℕ → Ω) (hγ : ∀ n, γ n ≠ 0) (b : ℕ → Ω) (h0 : b 0 = 0)
    (h1 : b 1 = 1)
    (hrec : ∀ n, b (n + 2) ^ 2 + b (n + 1) * b (n + 2) = γ n * (b (n + 1) + b n) ^ 2)
    (n : ℕ) : b (n + 1) + b n ≠ 0 := by
  induction n with
  | zero => rw [h0, h1]; simp
  | succ n ih =>
    intro h
    have h2 := hrec n
    have h3 : b (n + 2) ^ 2 + b (n + 1) * b (n + 2) = b (n + 2) * (b (n + 1 + 1) + b (n + 1)) := by
      ring
    rw [h3, h, mul_zero] at h2
    exact mul_ne_zero (hγ n) (pow_ne_zero _ ih) h2.symm

/-- If `w² + w = A` and `A B = G` then `G (w + 1)/w = (G + B) + B w`. -/
theorem thetaTower_as_theta {w A B G : Ω} (hw0 : w ≠ 0) (hw : w ^ 2 + w = A) (hAB : A * B = G) :
    G * ((w + 1) / w) = (G + B) + B * w := by
  field_simp
  linear_combination (-B) * hw - hAB

/-- In characteristic two, if `w² + w = A` and `A B = G` then `G w/(w + 1) = G + B w`. -/
theorem thetaTower_as_theta' [CharP Ω 2] {w A B G : Ω} (hw1 : w + 1 ≠ 0) (hw : w ^ 2 + w = A)
    (hAB : A * B = G) : G * (w / (w + 1)) = G + B * w := by
  have h2 : (2 : Ω) = 0 := CharTwo.two_eq_zero
  field_simp
  linear_combination (-B) * hw - hAB - G * h2

/-- **Artin–Schreier tower**, inductive form: the degree `[K(b₁, …, b_{n+1}) : K] = 2ⁿ` together
with the non-solvability in `K(b₁, …, b_{n+1})` of the two Artin–Schreier equations with the
sibling-normalised parameters `c^{4ⁿ} (b'_{n+1}/b_{n+1})²` and `c^{4ⁿ} (b_{n+1}/b'_{n+1})²`,
`b'_{n+1} = b_{n+1} + b_n`. -/
theorem thetaTower_as_tower [CharP Ω 2] (c : K) (hc : ∀ t : K, t ^ 2 + t ≠ c) (b : ℕ → Ω)
    (h0 : b 0 = 0) (h1 : b 1 = 1)
    (hrec : ∀ n, b (n + 2) ^ 2 + b (n + 1) * b (n + 2) =
      algebraMap K Ω c ^ (4 ^ n) * (b (n + 1) + b n) ^ 2)
    (hb : ∀ n, b (n + 1) ≠ 0) (n : ℕ) :
    Module.finrank K (IntermediateField.adjoin K (b '' Set.Iic (n + 1))) = 2 ^ n ∧
      (∀ t ∈ IntermediateField.adjoin K (b '' Set.Iic (n + 1)),
        t ^ 2 + t ≠ algebraMap K Ω c ^ (4 ^ n) * ((b (n + 1) + b n) / b (n + 1)) ^ 2) ∧
      (∀ t ∈ IntermediateField.adjoin K (b '' Set.Iic (n + 1)),
        t ^ 2 + t ≠ algebraMap K Ω c ^ (4 ^ n) * (b (n + 1) / (b (n + 1) + b n)) ^ 2) := by
  have hc0 : c ≠ 0 := fun h ↦ hc 0 (by rw [h]; ring)
  have hc' : algebraMap K Ω c ≠ 0 := (map_ne_zero _).mpr hc0
  have hsib := thetaTower_as_sibling_ne_zero (fun n ↦ algebraMap K Ω c ^ (4 ^ n))
    (fun n ↦ pow_ne_zero _ hc') b h0 h1 hrec
  induction n with
  | zero =>
    have hbot : IntermediateField.adjoin K (b '' Set.Iic (0 + 1)) = ⊥ := by
      rw [IntermediateField.adjoin_eq_bot_iff]
      rintro _ ⟨i, hi, rfl⟩
      have hi' : i = 0 ∨ i = 1 := by
        have := Set.mem_Iic.mp hi
        omega
      rcases hi' with rfl | rfl
      · rw [h0]
        exact zero_mem _
      · rw [h1]
        exact one_mem _
    have hno : ∀ t ∈ IntermediateField.adjoin K (b '' Set.Iic (0 + 1)),
        t ^ 2 + t ≠ algebraMap K Ω c := by
      intro t ht h
      rw [hbot, IntermediateField.mem_bot] at ht
      obtain ⟨t0, rfl⟩ := ht
      rw [← map_pow, ← map_add] at h
      exact hc t0 ((algebraMap K Ω).injective h)
    refine ⟨by rw [hbot, IntermediateField.finrank_bot, pow_zero], ?_, ?_⟩
    · simpa [h0, h1] using hno
    · simpa [h0, h1] using hno
  | succ n ih =>
    obtain ⟨hfin, hA, hB⟩ := ih
    obtain ⟨M, hM⟩ : ∃ M, M = IntermediateField.adjoin K (b '' Set.Iic (n + 1)) := ⟨_, rfl⟩
    obtain ⟨M', hM'⟩ : ∃ M', M' = IntermediateField.adjoin K (b '' Set.Iic (n + 2)) := ⟨_, rfl⟩
    obtain ⟨γ, hγ⟩ : ∃ γ, γ = algebraMap K Ω c ^ (4 ^ n) := ⟨_, rfl⟩
    obtain ⟨w, hwdef⟩ : ∃ w, w = b (n + 2) / b (n + 1) := ⟨_, rfl⟩
    obtain ⟨A, hAdef⟩ : ∃ A, A = γ * ((b (n + 1) + b n) / b (n + 1)) ^ 2 := ⟨_, rfl⟩
    obtain ⟨B, hBdef⟩ : ∃ B, B = γ * (b (n + 1) / (b (n + 1) + b n)) ^ 2 := ⟨_, rfl⟩
    rw [← hM, ← hγ, ← hAdef] at hA
    rw [← hM, ← hγ, ← hBdef] at hB
    rw [← hM] at hfin
    have hγ2 : algebraMap K Ω c ^ (4 ^ (n + 1)) = (γ ^ 2) ^ 2 := by
      rw [hγ, ← pow_mul, ← pow_mul, pow_succ]
    show Module.finrank K (IntermediateField.adjoin K (b '' Set.Iic (n + 2))) = 2 ^ (n + 1) ∧
      (∀ t ∈ IntermediateField.adjoin K (b '' Set.Iic (n + 2)),
        t ^ 2 + t ≠ algebraMap K Ω c ^ (4 ^ (n + 1)) * ((b (n + 2) + b (n + 1)) / b (n + 2)) ^ 2) ∧
      (∀ t ∈ IntermediateField.adjoin K (b '' Set.Iic (n + 2)),
        t ^ 2 + t ≠ algebraMap K Ω c ^ (4 ^ (n + 1)) * (b (n + 2) / (b (n + 2) + b (n + 1))) ^ 2)
    rw [← hM', hγ2]
    have hbn1 : b (n + 1) ∈ M := hM ▸
      IntermediateField.subset_adjoin _ _ ⟨n + 1, Set.mem_Iic.mpr le_rfl, rfl⟩
    have hbn : b n ∈ M := hM ▸
      IntermediateField.subset_adjoin _ _ ⟨n, Set.mem_Iic.mpr (Nat.le_succ n), rfl⟩
    have hγM : γ ∈ M := hγ ▸ pow_mem (M.algebraMap_mem c) _
    have hAM : A ∈ M :=
      hAdef ▸ M.mul_mem hγM (pow_mem (M.div_mem (M.add_mem hbn1 hbn) hbn1) 2)
    have hBM : B ∈ M :=
      hBdef ▸ M.mul_mem hγM (pow_mem (M.div_mem hbn1 (M.add_mem hbn1 hbn)) 2)
    have hbn1' := hb n
    have hbn2' := hb (n + 1)
    have hs1 := hsib n
    have hs2 := hsib (n + 1)
    have hw : w ^ 2 + w = A := by
      have h := hrec n
      rw [← hγ] at h
      rw [hwdef, hAdef]
      field_simp
      linear_combination h
    have hAB : A * B = γ ^ 2 := by
      rw [hAdef, hBdef]
      field_simp
    have hMM' : M ≤ M' := by
      rw [hM, hM']
      exact IntermediateField.adjoin.mono _ _ _
        (Set.image_mono (Set.Iic_subset_Iic.mpr (Nat.le_succ _)))
    have hbn2 : b (n + 2) ∈ M' := hM' ▸
      IntermediateField.subset_adjoin _ _ ⟨n + 2, Set.mem_Iic.mpr le_rfl, rfl⟩
    have hwM' : w ∈ M' := hwdef ▸ M'.div_mem hbn2 (hMM' hbn1)
    have hrep : ∀ x ∈ M', ∃ a ∈ M, ∃ b' ∈ M, x = a + b' * w := by
      intro x hx
      rw [hM'] at hx
      refine thetaTower_as_repr M w A hw hAM hA _ ?_ x hx
      rintro _ ⟨i, hi, rfl⟩
      rcases Nat.lt_or_ge i (n + 2) with hlt | hge
      · exact ⟨b i, hM ▸ IntermediateField.subset_adjoin _ _
          ⟨i, Set.mem_Iic.mpr (by omega), rfl⟩, 0, M.zero_mem, by ring⟩
      · have hi2 : i = n + 2 := le_antisymm (Set.mem_Iic.mp hi) hge
        subst hi2
        exact ⟨0, M.zero_mem, b (n + 1), hbn1, by rw [hwdef, zero_add]; field_simp⟩
    have hfd : FiniteDimensional K M := Module.finite_of_finrank_pos (by rw [hfin]; positivity)
    have hw0 : w ≠ 0 := hwdef ▸ div_ne_zero hbn2' hbn1'
    have hw1 : w + 1 ≠ 0 := by
      have : w + 1 = (b (n + 2) + b (n + 1)) / b (n + 1) := by
        rw [hwdef]
        field_simp
      rw [this]
      exact div_ne_zero hs2 hbn1'
    have hγ2M : γ ^ 2 ∈ M := pow_mem hγM 2
    refine ⟨?_, ?_, ?_⟩
    · rw [thetaTower_as_finrank M M' w A hw hA hMM' hwM' hrep, hfin, pow_succ]
      ring
    · intro t ht h
      have e1 : (b (n + 2) + b (n + 1)) / b (n + 2) = (w + 1) / w := by
        rw [hwdef]
        field_simp
      rw [e1, ← mul_pow, thetaTower_as_theta hw0 hw hAB] at h
      have hθM' : γ ^ 2 + B + B * w ∈ M' :=
        M'.add_mem (hMM' (M.add_mem hγ2M hBM)) (M'.mul_mem (hMM' hBM) hwM')
      exact thetaTower_as_not_wp M w A B (γ ^ 2 + B) hw hAM hA hBM hB (M.add_mem hγ2M hBM) _
        (hrep _ (M'.add_mem ht hθM')) (thetaTower_as_shift h)
    · intro t ht h
      have e1 : b (n + 2) / (b (n + 2) + b (n + 1)) = w / (w + 1) := by
        rw [hwdef]
        field_simp
      rw [e1, ← mul_pow, thetaTower_as_theta' hw1 hw hAB] at h
      have hθM' : γ ^ 2 + B * w ∈ M' :=
        M'.add_mem (hMM' hγ2M) (M'.mul_mem (hMM' hBM) hwM')
      exact thetaTower_as_not_wp M w A B (γ ^ 2) hw hAM hA hBM hB hγ2M _
        (hrep _ (M'.add_mem ht hθM')) (thetaTower_as_shift h)

/-- **Artin–Schreier tower lemma** (no Galois theory: coefficient comparison in the basis
`{1, w}`). If `c ∉ ℘(K)` (`℘ t = t² + t`) and `b₀ = 0`, `b₁ = 1`,
`b_{n+2}² + b_{n+1} b_{n+2} = c^{4ⁿ} (b_{n+1} + b_n)²` with all `b_{n+1} ≠ 0`, then
`[K(b₁, …, b_{n+1}) : K] = 2ⁿ`. -/
theorem thetaTower_artinSchreier {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [CharP Ω 2]
    (c : K) (hc : ∀ t : K, t ^ 2 + t ≠ c) (b : ℕ → Ω) (h0 : b 0 = 0) (h1 : b 1 = 1)
    (hrec : ∀ n, b (n + 2) ^ 2 + b (n + 1) * b (n + 2) =
      algebraMap K Ω c ^ (4 ^ n) * (b (n + 1) + b n) ^ 2)
    (hb : ∀ n, b (n + 1) ≠ 0) (n : ℕ) :
    Module.finrank K (IntermediateField.adjoin K (b '' Set.Iic (n + 1))) = 2 ^ n :=
  (thetaTower_as_tower c hc b h0 h1 hrec hb n).1

end ArtinSchreier

/-! ## D2: the base case `β ∉ ℘(F₂(z))` -/

/-- The field `F₂((z))` has characteristic two. -/
theorem modTwo_laurent_charP : CharP (LaurentSeries (ZMod 2)) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (LaurentSeries (ZMod 2))).injective 2

/-- The order of a sum of Laurent series of different orders is the smaller order. -/
theorem modTwo_order_add_eq_left {x y : LaurentSeries (ZMod 2)} (hx : x ≠ 0)
    (hxy : y = 0 ∨ x.order < y.order) : x + y ≠ 0 ∧ (x + y).order = x.order := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [add_zero]
    exact ⟨hx, rfl⟩
  · have hlt : x.order < y.order := hxy.resolve_left hy
    have h1 : x.orderTop < y.orderTop := by
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx,
        ← HahnSeries.order_eq_orderTop_of_ne_zero hy]
      exact WithTop.coe_lt_coe.mpr hlt
    have h2 := HahnSeries.orderTop_add_eq_left h1
    have hne : x + y ≠ 0 := by
      intro h0
      rw [h0, HahnSeries.orderTop_zero, ← HahnSeries.order_eq_orderTop_of_ne_zero hx] at h2
      exact WithTop.top_ne_coe h2
    refine ⟨hne, ?_⟩
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hx] at h2
    exact WithTop.coe_inj.mp h2

/-- The equation `x² + z² x = z + z²` has no solution in `F₂((z))`: the right-hand side has odd
order `1`, the left-hand side has order `≥ 2` or even order. -/
theorem modTwo_laurent_no_root (x : LaurentSeries (ZMod 2)) :
    x ^ 2 + (HahnSeries.single (1 : ℤ) (1 : ZMod 2)) ^ 2 * x ≠
      HahnSeries.single (1 : ℤ) (1 : ZMod 2) + (HahnSeries.single (1 : ℤ) (1 : ZMod 2)) ^ 2 := by
  obtain ⟨T, hT⟩ : ∃ T : LaurentSeries (ZMod 2), T = HahnSeries.single (1 : ℤ) (1 : ZMod 2) :=
    ⟨_, rfl⟩
  rw [← hT]
  have hT0 : T ≠ 0 := hT ▸ HahnSeries.single_ne_zero one_ne_zero
  have hTo : T.order = 1 := hT ▸ HahnSeries.order_single one_ne_zero
  have hT2o : (T ^ 2).order = 2 := by
    rw [HahnSeries.order_pow, hTo]
    rfl
  have hR := modTwo_order_add_eq_left hT0 (Or.inr (by rw [hTo, hT2o]; norm_num) :
    T ^ 2 = 0 ∨ T.order < (T ^ 2).order)
  intro h
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_pow two_ne_zero, mul_zero, add_zero] at h
    exact hR.1 h.symm
  · have hx2 : x ^ 2 ≠ 0 := pow_ne_zero _ hx
    have hTx : T ^ 2 * x ≠ 0 := mul_ne_zero (pow_ne_zero _ hT0) hx
    have hx2o : (x ^ 2).order = 2 * x.order := by
      rw [HahnSeries.order_pow]
      simp
    have hTxo : (T ^ 2 * x).order = 2 + x.order := by
      rw [HahnSeries.order_mul (pow_ne_zero _ hT0) hx, hT2o]
    have hRo : (x ^ 2 + T ^ 2 * x).order = 1 := by
      rw [h, hR.2, hTo]
    rcases lt_or_ge x.order 2 with hlt | hge
    · have h3 := (modTwo_order_add_eq_left hx2 (Or.inr (by rw [hx2o, hTxo]; omega) :
        T ^ 2 * x = 0 ∨ (x ^ 2).order < (T ^ 2 * x).order)).2
      rw [hRo, hx2o] at h3
      omega
    · have h3 := HahnSeries.min_order_le_order_add (x := x ^ 2) (y := T ^ 2 * x)
        (by rw [h]; exact hR.1)
      rw [hRo, hx2o, hTxo] at h3
      rcases min_le_iff.mp h3 with h4 | h4 <;> omega

/-- Laurent expansion at `z = 1`: a ring homomorphism `F₂(z) → F₂((z))` sending `z` to `1 + z`. -/
theorem modTwo_exists_shift : ∃ σ : RatFunc (ZMod 2) →+* LaurentSeries (ZMod 2),
    σ RatFunc.X = 1 + HahnSeries.single (1 : ℤ) (1 : ZMod 2) := by
  have hinj : Function.Injective ((algebraMap (Polynomial (ZMod 2)) (LaurentSeries (ZMod 2))).comp
      (Polynomial.taylorAlgHom (1 : ZMod 2)).toRingHom) := by
    refine (FaithfulSMul.algebraMap_injective (Polynomial (ZMod 2))
      (LaurentSeries (ZMod 2))).comp ?_
    exact Polynomial.taylor_injective 1
  refine ⟨RatFunc.liftRingHom _ (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj), ?_⟩
  rw [← RatFunc.algebraMap_X, RatFunc.liftRingHom_algebraMap]
  simp [Polynomial.taylor_X, add_comm]

/-- **Base case**: `β ∉ ℘(F₂(z))` (`β ≡ w³ + w`, `w = 1/(1+z)`; or: denominators force
`t = P/(1+z)²` and `P(P + (1+z)²) = z` has no solution in `F₂[z]`). -/
theorem modTwo_beta_not_wp : ∀ t : RatFunc (ZMod 2), t ^ 2 + t ≠ modTwoBeta := by
  intro t h
  have hchar := modTwo_laurent_charP
  have h2 : (2 : LaurentSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
  obtain ⟨σ, hσ⟩ := modTwo_exists_shift
  obtain ⟨T, hT⟩ : ∃ T : LaurentSeries (ZMod 2), T = HahnSeries.single (1 : ℤ) (1 : ZMod 2) :=
    ⟨_, rfl⟩
  rw [← hT] at hσ
  have hT0 : T ≠ 0 := hT ▸ HahnSeries.single_ne_zero one_ne_zero
  have hσ1 : σ (1 + RatFunc.X) = T := by
    rw [map_add, map_one, hσ]
    linear_combination h2
  have h1X : (1 + RatFunc.X : RatFunc (ZMod 2)) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hσ1
    exact hT0 hσ1.symm
  have h' : (1 + RatFunc.X) ^ 4 * (t ^ 2 + t) = RatFunc.X := by
    rw [h, modTwoBeta]
    field_simp
  have h3 := congrArg σ h'
  rw [map_mul, map_pow, hσ1, map_add, map_pow, hσ] at h3
  refine modTwo_laurent_no_root (T ^ 2 * σ t + 1) ?_
  rw [← hT]
  linear_combination h3 + (1 + T ^ 2 * σ t) * h2

/-- `β⁴ ∉ ℘(F₂(z))` (as `β⁴ - β = ℘(β² + β)`). -/
theorem modTwo_beta4_not_wp : ∀ t : RatFunc (ZMod 2), t ^ 2 + t ≠ modTwoBeta ^ 4 := by
  intro t h
  have hchar : CharP (RatFunc (ZMod 2)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (RatFunc (ZMod 2))).injective 2
  have h2 : (2 : RatFunc (ZMod 2)) = 0 := CharTwo.two_eq_zero
  refine modTwo_beta_not_wp (t + modTwoBeta ^ 2 + modTwoBeta) ?_
  linear_combination h + (modTwoBeta ^ 4 + modTwoBeta ^ 2 + t * modTwoBeta ^ 2 + t * modTwoBeta +
    modTwoBeta ^ 3) * h2

/-! ## D4: monotonicity of the theta fields -/

/-- The theta fields increase with the level. -/
theorem thetaTower_mono (g : (ZMod 2)⟦X⟧) : Monotone (thetaTowerField g) := by
  intro m n hmn
  refine IntermediateField.adjoin.mono _ _ _ ?_
  rintro u ⟨l, hl, r, hr, rfl⟩
  exact ⟨l, hl.trans hmn, r, hr, rfl⟩

/-- The twisted theta fields increase with the level. -/
theorem thetaTower_mono4 (g : (ZMod 2)⟦X⟧) : Monotone (thetaTowerField4 g) := by
  intro m n hmn
  refine IntermediateField.adjoin.mono _ _ _ (Set.image_mono ?_)
  rintro u ⟨l, hl, r, hr, rfl⟩
  exact ⟨l, hl.trans hmn, r, hr, rfl⟩

/-- The twisted field lies in the untwisted one. -/
theorem thetaTower_field4_le (g : (ZMod 2)⟦X⟧) (n : ℕ) :
    thetaTowerField4 g n ≤ thetaTowerField g n := by
  rw [thetaTowerField4, IntermediateField.adjoin_le_iff]
  rintro _ ⟨u, hu, rfl⟩
  exact pow_mem (IntermediateField.subset_adjoin _ _ hu) 4

/-! ## D7: Frobenius twist -/

/-- **Frobenius twist** of membership: `a ∈ k(S) ⟹ a⁴ ∈ k(S⁴)`. -/
theorem modTwo_frobenius_adjoin (S : Set (LaurentSeries (ZMod 2))) (a : LaurentSeries (ZMod 2))
    (ha : a ∈ IntermediateField.adjoin (RatFunc (ZMod 2)) S) :
    a ^ 4 ∈ IntermediateField.adjoin (RatFunc (ZMod 2)) ((fun u ↦ u ^ 4) '' S) := by
  have hchar := modTwo_laurent_charP
  have h2 : (2 : LaurentSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
  induction ha using IntermediateField.adjoin_induction with
  | mem x hx => exact IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩
  | algebraMap r =>
    rw [← map_pow]
    exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy =>
    have h4 : (x + y) ^ 4 = x ^ 4 + y ^ 4 := by
      linear_combination (2 * x ^ 3 * y + 3 * x ^ 2 * y ^ 2 + 2 * x * y ^ 3) * h2
    rw [h4]
    exact add_mem hx hy
  | inv x _ hx =>
    rw [inv_pow]
    exact inv_mem hx
  | mul x y _ _ hx hy =>
    rw [mul_pow]
    exact mul_mem hx hy

/-! ## D8: the stabilisation lemma -/

/-- **Stabilisation lemma** (replaces "subfields of a cyclic 2-power extension are linearly
ordered"). -/
theorem thetaTower_stabilization {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    (Jf Lf : ℕ → IntermediateField K Ω) (hJ : Monotone Jf) (hL : Monotone Lf)
    (hLfin : ∀ n, FiniteDimensional K (Lf n)) (hLge : ∀ n, 2 ^ n ≤ Module.finrank K (Lf n))
    (hle : ∀ n, Jf (2 ^ (n + 3)) ≤ Lf (n + 3))
    (hge : ∀ n, Lf (n + 3) ≤ Jf (2 ^ (n + 3)) ⊔ Lf n) :
    ∀ N : ℕ, ∃ K₀ : ℕ, N ≤ Module.finrank K (Jf K₀) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨N, hN⟩ := hcon
  have hpow : ∀ m n : ℕ, m ≤ n → m ≤ 2 ^ (n + 3) := fun m n hmn ↦
    hmn.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hJL : ∀ m, Jf m ≤ Lf (m + 3) := fun m ↦ (hJ (hpow m m le_rfl)).trans (hle m)
  have hJfin : ∀ m, FiniteDimensional K (Jf m) := fun m ↦ by
    have := hLfin (m + 3)
    exact FiniteDimensional.of_injective (IntermediateField.inclusion (hJL m)).toLinearMap
      (IntermediateField.inclusion (hJL m)).injective
  obtain ⟨N0, hN0⟩ : ∃ N0, ∀ m, Module.finrank K (Jf m) ≤ Module.finrank K (Jf N0) := by
    by_contra h
    push Not at h
    have hunb : ∀ k, ∃ m, k ≤ Module.finrank K (Jf m) := by
      intro k
      induction k with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ k ih =>
        obtain ⟨m, hm⟩ := ih
        obtain ⟨m', hm'⟩ := h m
        exact ⟨m', by omega⟩
    obtain ⟨m, hm⟩ := hunb N
    exact absurd (hN m) (by omega)
  have hstab : ∀ m, N0 ≤ m → Jf m = Jf N0 := fun m hm ↦ by
    have := hJfin m
    exact (IntermediateField.eq_of_le_of_finrank_le (hJ hm) (hN0 m)).symm
  have hstep : ∀ n, N0 + 3 ≤ n → Lf (n + 3) ≤ Lf n := fun n hn ↦ by
    refine (hge n).trans (sup_le ?_ le_rfl)
    rw [hstab (2 ^ (n + 3)) (hpow N0 n (by omega))]
    exact (hJL N0).trans (hL hn)
  have hall : ∀ i, Lf (N0 + 3 + 3 * i) ≤ Lf (N0 + 3) := by
    intro i
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (hstep (N0 + 3 + 3 * i) (by omega)).trans ih
  have := hLfin (N0 + 3)
  have h1 := IntermediateField.finrank_le_of_le_right
    (hall (Module.finrank K (Lf (N0 + 3))))
  have h2 := hLge (N0 + 3 + 3 * Module.finrank K (Lf (N0 + 3)))
  have h3 : Module.finrank K (Lf (N0 + 3)) <
      2 ^ (N0 + 3 + 3 * Module.finrank K (Lf (N0 + 3))) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  omega

end Ising3D
