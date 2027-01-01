import Ising.Shared.Theta.Integrality.Tower

/-!
# Stage C4 (integrality, part 2): embeddings of the tower `L_N` built step by step

Ring homomorphisms out of the fields `L_N = artTower_Ly n` (`N = 2ⁿ`, coordinate `y`) are built
along the Artin–Schreier tower `L_{2N} = L_N ⊕ L_N w_n`, `w_n² + w_n = A_n`
(`ArtTowerC4IntTower.lean`), as functions `F₂((y)) → F₂((y))` that are ring homomorphisms on
`L_N` (`artTowerC4I_HomOn`):

* `artTowerC4I_ext n f ω`: `a + b w_n ↦ f(a) + f(b) ω`; a ring homomorphism on `L_{2N}` when `f`
  is one on `L_N` and `ω² + ω = f(A_n)` (`artTowerC4I_ext_homOn`);
* `artTowerC4I_emb ι₀ β n`: the iterated extension of a base map `ι₀` (a ring homomorphism on
  `F₂(y)`) sending the generators `g_k` (`g_0 = 0`, `g_{k+1} = ũ_{k,1}`) to a prescribed
  sequence `β_k` solving the same recursion `β_{k+2}² + β_{k+1} β_{k+2} =
  ι₀(b)^{4^k} (β_{k+1} + β_k)²`, `β_0 = 0`, `β_1 = 1` (`artTowerC4I_Seq`, `artTowerC4I_emb_spec`);
* if `ι₀` commutes with the Hasse derivatives on `F₂(y)`, so does every `artTowerC4I_emb ι₀ β n`
  on `L_N` (`artTowerC4I_emb_comm`): both `D^{[j]} w_n` and `D^{[j]} ω` are determined by the
  recursion `D^{[j]} w = D^{[j]} A + [2 ∣ j] (D^{[j/2]} w)²` (characteristic two).
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

/-! ## Ring homomorphisms on an intermediate field -/

/-- `f : F₂((y)) → F₂((y))` is a ring homomorphism on the intermediate field `L`. -/
def artTowerC4I_HomOn (L : IntermediateField 𝔽 Ω) (f : Ω → Ω) : Prop :=
  f 1 = 1 ∧ (∀ x ∈ L, ∀ y ∈ L, f (x + y) = f x + f y) ∧ (∀ x ∈ L, ∀ y ∈ L, f (x * y) = f x * f y)

section HomOn

variable {L : IntermediateField 𝔽 Ω} {f : Ω → Ω}

/-- A ring homomorphism on `L` vanishes at `0`. -/
theorem artTowerC4I_HomOn_zero (hf : artTowerC4I_HomOn L f) : f 0 = 0 := by
  have h := hf.2.1 0 (zero_mem L) 0 (zero_mem L)
  rw [add_zero] at h
  linear_combination -h

/-- A ring homomorphism on `L` commutes with powers. -/
theorem artTowerC4I_HomOn_pow (hf : artTowerC4I_HomOn L f) {x : Ω} (hx : x ∈ L) (k : ℕ) :
    f (x ^ k) = f x ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, hf.1]
  | succ k ih => rw [pow_succ, hf.2.2 _ (pow_mem hx k) _ hx, ih, pow_succ]

/-- A ring homomorphism on `L` commutes with inverses. -/
theorem artTowerC4I_HomOn_inv (hf : artTowerC4I_HomOn L f) {x : Ω} (hx : x ∈ L) :
    f x⁻¹ = (f x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [inv_zero, artTowerC4I_HomOn_zero hf, inv_zero]
  · have h := hf.2.2 _ hx _ (inv_mem hx)
    rw [mul_inv_cancel₀ hx0, hf.1] at h
    exact (eq_inv_of_mul_eq_one_right h.symm)

/-- A ring homomorphism on `L` commutes with quotients. -/
theorem artTowerC4I_HomOn_div (hf : artTowerC4I_HomOn L f) {x y : Ω} (hx : x ∈ L) (hy : y ∈ L) :
    f (x / y) = f x / f y := by
  rw [div_eq_mul_inv, hf.2.2 _ hx _ (inv_mem hy), artTowerC4I_HomOn_inv hf hy, div_eq_mul_inv]

/-- A ring homomorphism on `L` commutes with finite sums. -/
theorem artTowerC4I_HomOn_sum (hf : artTowerC4I_HomOn L f) {ι : Type*} (s : Finset ι)
    (g : ι → Ω) (hg : ∀ i ∈ s, g i ∈ L) : f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, artTowerC4I_HomOn_zero hf]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      hf.2.1 _ (hg i (Finset.mem_insert_self i s))
        _ (sum_mem fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

/-- A ring homomorphism on a larger field is one on a smaller field. -/
theorem artTowerC4I_HomOn_mono {M : IntermediateField 𝔽 Ω} (h : L ≤ M)
    (hf : artTowerC4I_HomOn M f) : artTowerC4I_HomOn L f :=
  ⟨hf.1, fun x hx y hy ↦ hf.2.1 x (h hx) y (h hy), fun x hx y hy ↦ hf.2.2 x (h hx) y (h hy)⟩

end HomOn

/-! ## The coefficient of `w_n` -/

open Classical in
/-- The coefficient `b` in the representation `x = a + b w_n` (`a, b ∈ L_N`) of `x ∈ L_{2N}`
(`0` outside `L_{2N}`). -/
noncomputable def artTowerC4I_cB (n : ℕ) (x : Ω) : Ω :=
  if h : ∃ b ∈ artTower_Ly n, ∃ a ∈ artTower_Ly n, x = a + b * artTowerC4I_w n then h.choose
  else 0

/-- The defining property of `artTowerC4I_cB`. -/
theorem artTowerC4I_cB_spec (n : ℕ) {x : Ω} (hx : x ∈ artTower_Ly (n + 1)) :
    artTowerC4I_cB n x ∈ artTower_Ly n ∧
      x - artTowerC4I_cB n x * artTowerC4I_w n ∈ artTower_Ly n := by
  have h : ∃ b ∈ artTower_Ly n, ∃ a ∈ artTower_Ly n, x = a + b * artTowerC4I_w n := by
    obtain ⟨a, ha, b, hb, e⟩ := artTowerC4I_repr n hx
    exact ⟨b, hb, a, ha, e⟩
  simp only [artTowerC4I_cB, h, ↓reduceDIte]
  obtain ⟨hb, a, ha, e⟩ := h.choose_spec
  refine ⟨hb, ?_⟩
  convert ha using 1
  linear_combination e

/-- The coefficient of `w_n` is determined by any representation `x = a + b w_n`. -/
theorem artTowerC4I_cB_eq (n : ℕ) {x a b : Ω} (ha : a ∈ artTower_Ly n) (hb : b ∈ artTower_Ly n)
    (hx : x = a + b * artTowerC4I_w n) : artTowerC4I_cB n x = b := by
  have hle := artTowerC4I_mono (Nat.le_succ n)
  have hxL : x ∈ artTower_Ly (n + 1) :=
    hx ▸ add_mem (hle ha) (mul_mem (hle hb) (artTowerC4I_w_mem n))
  obtain ⟨hb', ha'⟩ := artTowerC4I_cB_spec n hxL
  have h0 := (artTowerC4I_repr_unique n (sub_mem ha' ha) (sub_mem hb' hb)
    (by linear_combination hx)).2
  exact sub_eq_zero.mp h0

/-! ## One extension step -/

/-- The extension `a + b w_n ↦ f(a) + f(b) ω` of a map `f` defined on `L_N`. -/
noncomputable def artTowerC4I_ext (n : ℕ) (f : Ω → Ω) (ω : Ω) (x : Ω) : Ω :=
  f (x - artTowerC4I_cB n x * artTowerC4I_w n) + f (artTowerC4I_cB n x) * ω

/-- The extension on a representation `a + b w_n`. -/
theorem artTowerC4I_ext_apply (n : ℕ) (f : Ω → Ω) (ω : Ω) {a b : Ω} (ha : a ∈ artTower_Ly n)
    (hb : b ∈ artTower_Ly n) :
    artTowerC4I_ext n f ω (a + b * artTowerC4I_w n) = f a + f b * ω := by
  rw [artTowerC4I_ext, artTowerC4I_cB_eq n ha hb rfl, add_sub_cancel_right]

/-- The extension agrees with `f` on `L_N`. -/
theorem artTowerC4I_ext_of_mem (n : ℕ) {f : Ω → Ω} (hf : artTowerC4I_HomOn (artTower_Ly n) f)
    (ω : Ω) {a : Ω} (ha : a ∈ artTower_Ly n) : artTowerC4I_ext n f ω a = f a := by
  have h := artTowerC4I_ext_apply n f ω ha (zero_mem _)
  rwa [zero_mul, add_zero, artTowerC4I_HomOn_zero hf, zero_mul, add_zero] at h

/-- The extension sends `w_n` to `ω`. -/
theorem artTowerC4I_ext_w (n : ℕ) {f : Ω → Ω} (hf : artTowerC4I_HomOn (artTower_Ly n) f)
    (ω : Ω) : artTowerC4I_ext n f ω (artTowerC4I_w n) = ω := by
  have h := artTowerC4I_ext_apply n f ω (zero_mem _) (one_mem _)
  rwa [zero_add, one_mul, artTowerC4I_HomOn_zero hf, hf.1, zero_add, one_mul] at h

/-- **The extension is a ring homomorphism** on `L_{2N}` when `ω² + ω = f(A_n)`
(characteristic two: `(a + b w)(a' + b' w) = (a a' + b b' A) + (a b' + a' b + b b') w`). -/
theorem artTowerC4I_ext_homOn (n : ℕ) {f : Ω → Ω} (hf : artTowerC4I_HomOn (artTower_Ly n) f)
    {ω : Ω} (hω : ω ^ 2 + ω = f (artTowerC4I_A n)) :
    artTowerC4I_HomOn (artTower_Ly (n + 1)) (artTowerC4I_ext n f ω) := by
  have h2 := artTowerC4I_two
  have hA := artTowerC4I_A_mem n
  refine ⟨by rw [artTowerC4I_ext_of_mem n hf ω (one_mem _), hf.1], ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := artTowerC4I_repr n hx
    obtain ⟨a', ha', b', hb', rfl⟩ := artTowerC4I_repr n hy
    rw [show a + b * artTowerC4I_w n + (a' + b' * artTowerC4I_w n) =
        (a + a') + (b + b') * artTowerC4I_w n by ring,
      artTowerC4I_ext_apply n f ω (add_mem ha ha') (add_mem hb hb'),
      artTowerC4I_ext_apply n f ω ha hb, artTowerC4I_ext_apply n f ω ha' hb',
      hf.2.1 _ ha _ ha', hf.2.1 _ hb _ hb']
    ring
  · intro x hx y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := artTowerC4I_repr n hx
    obtain ⟨a', ha', b', hb', rfl⟩ := artTowerC4I_repr n hy
    have hw := artTowerC4I_w_sq n
    have e : (a + b * artTowerC4I_w n) * (a' + b' * artTowerC4I_w n) =
        (a * a' + b * b' * artTowerC4I_A n) +
          (a * b' + a' * b + b * b') * artTowerC4I_w n := by
      linear_combination (b * b') * hw - (b * b' * artTowerC4I_w n) * h2
    rw [e, artTowerC4I_ext_apply n f ω
        (add_mem (mul_mem ha ha') (mul_mem (mul_mem hb hb') hA))
        (add_mem (add_mem (mul_mem ha hb') (mul_mem ha' hb)) (mul_mem hb hb')),
      artTowerC4I_ext_apply n f ω ha hb, artTowerC4I_ext_apply n f ω ha' hb',
      hf.2.1 _ (mul_mem ha ha') _ (mul_mem (mul_mem hb hb') hA),
      hf.2.2 _ ha _ ha', hf.2.2 _ (mul_mem hb hb') _ hA, hf.2.2 _ hb _ hb',
      hf.2.1 _ (add_mem (mul_mem ha hb') (mul_mem ha' hb)) _ (mul_mem hb hb'),
      hf.2.1 _ (mul_mem ha hb') _ (mul_mem ha' hb), hf.2.2 _ ha _ hb', hf.2.2 _ ha' _ hb,
      hf.2.2 _ hb _ hb', ← hω]
    linear_combination (f b * f b' * ω) * h2

/-! ## Commutation with the Hasse derivatives through one step -/

/-- The Hasse derivatives of `w_n`: `D^{[j]} w_n = D^{[j]} A_n + D^{[j]}(w_n²)`. -/
theorem artTowerC4I_D_w (n j : ℕ) :
    artTowerC4I_D j (artTowerC4I_w n) =
      artTowerC4I_D j (artTowerC4I_A n) + artTowerC4I_D j (artTowerC4I_w n ^ 2) := by
  have h2 := artTowerC4I_two
  rw [← artTowerC4I_w_sq n, artTowerC4I_D_add]
  linear_combination (-artTowerC4I_D j (artTowerC4I_w n ^ 2)) * h2

/-- The same recursion for any root of `ω² + ω = c`. -/
theorem artTowerC4I_D_root {ω c : Ω} (h : ω ^ 2 + ω = c) (j : ℕ) :
    artTowerC4I_D j ω = artTowerC4I_D j c + artTowerC4I_D j (ω ^ 2) := by
  have h2 := artTowerC4I_two
  rw [← h, artTowerC4I_D_add]
  linear_combination (-artTowerC4I_D j (ω ^ 2)) * h2

/-- `f` commutes with the Hasse derivatives on `L`. -/
def artTowerC4I_Comm (L : IntermediateField 𝔽 Ω) (f : Ω → Ω) : Prop :=
  ∀ x ∈ L, ∀ j, f (artTowerC4I_D j x) = artTowerC4I_D j (f x)

/-- **Commutation propagates through one Artin–Schreier step.** -/
theorem artTowerC4I_ext_comm (n : ℕ) {f : Ω → Ω} (hf : artTowerC4I_HomOn (artTower_Ly n) f)
    (hc : artTowerC4I_Comm (artTower_Ly n) f) {ω : Ω} (hω : ω ^ 2 + ω = f (artTowerC4I_A n)) :
    artTowerC4I_Comm (artTower_Ly (n + 1)) (artTowerC4I_ext n f ω) := by
  have hF := artTowerC4I_ext_homOn n hf hω
  have hle := artTowerC4I_mono (Nat.le_succ n)
  have hwL := artTowerC4I_w_mem n
  have hAL := artTowerC4I_A_mem n
  -- the derivatives of `w_n`
  have hw : ∀ j, artTowerC4I_ext n f ω (artTowerC4I_D j (artTowerC4I_w n)) =
      artTowerC4I_D j ω := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [artTowerC4I_D_zero, artTowerC4I_D_zero, artTowerC4I_ext_w n hf]
    · rw [artTowerC4I_D_w n j, artTowerC4I_D_root hω j,
        hF.2.1 _ (hle (artTowerC4I_hasse n hAL j)) _
          (artTowerC4I_hasse (n + 1) (pow_mem hwL 2) j),
        artTowerC4I_ext_of_mem n hf ω (artTowerC4I_hasse n hAL j), hc _ hAL j,
        artTowerC4I_D_sq, artTowerC4I_D_sq]
      split_ifs with hd
      · rw [artTowerC4I_HomOn_pow hF (artTowerC4I_hasse (n + 1) hwL _),
          ih _ (Nat.div_lt_self hj (by norm_num))]
      · rw [artTowerC4I_HomOn_zero hF]
  intro x hx j
  obtain ⟨a, ha, b, hb, rfl⟩ := artTowerC4I_repr n hx
  have hDa := artTowerC4I_hasse n ha
  have hDb := artTowerC4I_hasse n hb
  have hDw := artTowerC4I_hasse (n + 1) hwL
  rw [artTowerC4I_ext_apply n f ω ha hb, artTowerC4I_D_add, artTowerC4I_D_mul,
    artTowerC4I_D_add, artTowerC4I_D_mul,
    hF.2.1 _ (hle (hDa j)) _ (sum_mem fun i _ ↦ mul_mem (hle (hDb i)) (hDw _)),
    artTowerC4I_ext_of_mem n hf ω (hDa j), hc a ha j,
    artTowerC4I_HomOn_sum hF _ _ fun i _ ↦ mul_mem (hle (hDb i)) (hDw _)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hF.2.2 _ (hle (hDb i)) _ (hDw _), artTowerC4I_ext_of_mem n hf ω (hDb i), hc b hb i, hw]

/-! ## Iterated extensions -/

/-- The iterated extension of a base map `ι₀`, sending `w_k` to `β_{k+2}/β_{k+1}`. -/
noncomputable def artTowerC4I_emb (ι₀ : Ω → Ω) (β : ℕ → Ω) : ℕ → Ω → Ω
  | 0 => ι₀
  | n + 1 => artTowerC4I_ext n (artTowerC4I_emb ι₀ β n) (β (n + 2) / β (n + 1))

/-- The data of an embedding of the tower: `ι₀` is a ring homomorphism on `F₂(y)` and `β`
solves the recursion of the generators `g_k`. -/
structure artTowerC4I_Seq (ι₀ : Ω → Ω) (β : ℕ → Ω) : Prop where
  base : artTowerC4I_HomOn ⊥ ι₀
  zero : β 0 = 0
  one : β 1 = 1
  ne : ∀ k, β (k + 1) ≠ 0
  recur : ∀ k, β (k + 2) ^ 2 + β (k + 1) * β (k + 2) =
    ι₀ artTowerC4I_b ^ (4 ^ k) * (β (k + 1) + β k) ^ 2

/-- `g_k ∈ L_{2ⁿ}` for `k ≤ n + 1`. -/
theorem artTowerC4I_g_mem_le {n k : ℕ} (hk : k ≤ n + 1) : artTowerC4I_g k ∈ artTower_Ly n := by
  rcases k with _ | k
  · rw [artTowerC4I_g_zero]
    exact zero_mem _
  · exact artTowerC4I_mono (by omega) (artTowerC4I_g_mem k)

/-- `b ∈ L_N`. -/
theorem artTowerC4I_b_mem (L : IntermediateField 𝔽 Ω) : artTowerC4I_b ∈ L :=
  IntermediateField.algebraMap_mem L _

/-- **The iterated extension** is a ring homomorphism on `L_N`, extends `ι₀`, and sends `g_k`
to `β_k` (`k ≤ n + 1`). -/
theorem artTowerC4I_emb_spec {ι₀ : Ω → Ω} {β : ℕ → Ω} (h : artTowerC4I_Seq ι₀ β) (n : ℕ) :
    artTowerC4I_HomOn (artTower_Ly n) (artTowerC4I_emb ι₀ β n) ∧
      (∀ x ∈ (⊥ : IntermediateField 𝔽 Ω), artTowerC4I_emb ι₀ β n x = ι₀ x) ∧
      ∀ k ≤ n + 1, artTowerC4I_emb ι₀ β n (artTowerC4I_g k) = β k := by
  induction n with
  | zero =>
    refine ⟨artTowerC4I_L_zero ▸ h.base, fun x _ ↦ rfl, fun k hk ↦ ?_⟩
    rcases k with _ | k
    · rw [artTowerC4I_g_zero, h.zero]
      exact artTowerC4I_HomOn_zero h.base
    · have hk0 : k = 0 := by omega
      subst hk0
      have h1 := thetaTowerField_U_zero artTowerC4_s artTowerC4_s_constantCoeff
      rw [Nat.cast_one] at h1
      rw [artTowerC4I_g_succ, h1, h.one]
      exact h.base.1
  | succ n ih =>
    obtain ⟨hhom, hbot, hgen⟩ := ih
    have hω : (β (n + 2) / β (n + 1)) ^ 2 + β (n + 2) / β (n + 1) =
        artTowerC4I_emb ι₀ β n (artTowerC4I_A n) := by
      have hg1 := artTowerC4I_g_mem_le (n := n) (k := n + 1) le_rfl
      have hg0 := artTowerC4I_g_mem_le (n := n) (k := n) (by omega)
      rw [artTowerC4I_A_eq, hhom.2.2 _ (pow_mem (artTowerC4I_b_mem _) _) _
          (pow_mem (div_mem (add_mem hg1 hg0) hg1) 2),
        artTowerC4I_HomOn_pow hhom (artTowerC4I_b_mem _),
        artTowerC4I_HomOn_pow hhom (div_mem (add_mem hg1 hg0) hg1),
        artTowerC4I_HomOn_div hhom (add_mem hg1 hg0) hg1, hhom.2.1 _ hg1 _ hg0,
        hbot _ (artTowerC4I_b_mem ⊥), hgen n (by omega), hgen (n + 1) le_rfl]
      have hne := h.ne n
      field_simp
      linear_combination h.recur n
    have hF := artTowerC4I_ext_homOn n hhom hω
    refine ⟨hF, fun x hx ↦ ?_, fun k hk ↦ ?_⟩
    · show artTowerC4I_ext n _ _ x = ι₀ x
      rw [artTowerC4I_ext_of_mem n hhom _ ((bot_le : ⊥ ≤ artTower_Ly n) hx), hbot x hx]
    · show artTowerC4I_ext n _ _ (artTowerC4I_g k) = β k
      rcases Nat.lt_or_ge k (n + 2) with hlt | hge
      · rw [artTowerC4I_ext_of_mem n hhom _ (artTowerC4I_g_mem_le (by omega)),
          hgen k (by omega)]
      · have hk2 : k = n + 2 := by omega
        subst hk2
        have h0 := artTowerC4I_ext_apply n (artTowerC4I_emb ι₀ β n) (β (n + 2) / β (n + 1))
          (zero_mem _) (artTowerC4I_g_mem_le (n := n) (k := n + 1) le_rfl)
        rw [zero_add, artTowerC4I_HomOn_zero hhom, zero_add, hgen _ le_rfl] at h0
        rw [artTowerC4I_g_w, h0]
        field_simp [h.ne n]

/-- The iterated extension at level `n + 1` agrees with the one at level `n` on `L_N`. -/
theorem artTowerC4I_emb_succ {ι₀ : Ω → Ω} {β : ℕ → Ω} (h : artTowerC4I_Seq ι₀ β) (n : ℕ)
    {x : Ω} (hx : x ∈ artTower_Ly n) :
    artTowerC4I_emb ι₀ β (n + 1) x = artTowerC4I_emb ι₀ β n x :=
  artTowerC4I_ext_of_mem n (artTowerC4I_emb_spec h n).1 _ hx

/-- The `ω` of the step `n` solves `ω² + ω = f(A_n)`. -/
theorem artTowerC4I_emb_omega {ι₀ : Ω → Ω} {β : ℕ → Ω} (h : artTowerC4I_Seq ι₀ β) (n : ℕ) :
    (β (n + 2) / β (n + 1)) ^ 2 + β (n + 2) / β (n + 1) =
      artTowerC4I_emb ι₀ β n (artTowerC4I_A n) := by
  obtain ⟨hhom, hbot, hgen⟩ := artTowerC4I_emb_spec h n
  have hg1 := artTowerC4I_g_mem_le (n := n) (k := n + 1) le_rfl
  have hg0 := artTowerC4I_g_mem_le (n := n) (k := n) (by omega)
  rw [artTowerC4I_A_eq, hhom.2.2 _ (pow_mem (artTowerC4I_b_mem _) _) _
      (pow_mem (div_mem (add_mem hg1 hg0) hg1) 2),
    artTowerC4I_HomOn_pow hhom (artTowerC4I_b_mem _),
    artTowerC4I_HomOn_pow hhom (div_mem (add_mem hg1 hg0) hg1),
    artTowerC4I_HomOn_div hhom (add_mem hg1 hg0) hg1, hhom.2.1 _ hg1 _ hg0,
    hbot _ (artTowerC4I_b_mem ⊥), hgen n (by omega), hgen (n + 1) le_rfl]
  have hne := h.ne n
  field_simp
  linear_combination h.recur n

/-- **Commutation with the Hasse derivatives**: if `ι₀` commutes with `D^{[j]}` on `F₂(y)`, so
does the iterated extension on `L_N`. -/
theorem artTowerC4I_emb_comm {ι₀ : Ω → Ω} {β : ℕ → Ω} (h : artTowerC4I_Seq ι₀ β)
    (hc : artTowerC4I_Comm ⊥ ι₀) (n : ℕ) :
    artTowerC4I_Comm (artTower_Ly n) (artTowerC4I_emb ι₀ β n) := by
  induction n with
  | zero => exact artTowerC4I_L_zero ▸ hc
  | succ n ih =>
    exact artTowerC4I_ext_comm n (artTowerC4I_emb_spec h n).1 ih (artTowerC4I_emb_omega h n)

/-- **Range**: if `ι₀` maps `F₂(y)` into itself and `β_{k+1} ∈ L_{2^k}`, the iterated extension
maps `L_N` into itself. -/
theorem artTowerC4I_emb_mem {ι₀ : Ω → Ω} {β : ℕ → Ω}
    (h0 : ∀ x ∈ (⊥ : IntermediateField 𝔽 Ω), ι₀ x ∈ (⊥ : IntermediateField 𝔽 Ω))
    (hβ : ∀ k, β (k + 1) ∈ artTower_Ly k) (n : ℕ) {x : Ω} (hx : x ∈ artTower_Ly n) :
    artTowerC4I_emb ι₀ β n x ∈ artTower_Ly n := by
  induction n generalizing x with
  | zero =>
    rw [artTowerC4I_L_zero] at hx ⊢
    exact h0 x hx
  | succ n ih =>
    have hle := artTowerC4I_mono (Nat.le_succ n)
    obtain ⟨hb, ha⟩ := artTowerC4I_cB_spec n hx
    exact add_mem (hle (ih ha)) (mul_mem (hle (ih hb))
      (div_mem (hβ (n + 1)) (hle (hβ n))))

end Ising3D
