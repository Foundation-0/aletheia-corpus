import PCurvature.Hull.Discs.Strips
import PCurvature.Hull.Words.Basic

noncomputable section
namespace PCurvatureTheory.Hull.Discs
open Filter Finset NumberField Real
open Fintype (card)

variable {F : Type} [Field F] [NumberField F] {σ κ γ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] {D β : F} {ε : ℝ}

def size (l : ℕ) : ℕ × ℕ := if l = 0 then (0, 1) else (1, 0)

def stripWord (s : σ) (a ρ β : F) (j k n : ℕ × ℕ) : Word F σ (ℕ × ℕ) Empty :=
  .of (.band s k (k + n)) * (.of (.rem s β n) * (.of (.band s j (j + n)) * (.of (.rem s (a + ρ) n) * (.of (.rem s a (k + n)) - .of (.rem s a k)))))

def legWord (s : σ) (a ρ β : F) (K i : ℕ) : Word F σ (ℕ × ℕ) Empty := ∑ l ∈ range (K + 1), stripWord s a ρ β (i, 0) (∑ j ∈ range l, size j) (size l)

def word (a ρ : σ → F) (β : F) (K i : ℕ) : Word F σ (ℕ × ℕ) Empty := (univ.toList.map fun s => legWord s (a s) (ρ s) β K i).prod

def degrees (n r : ℕ) : ℕ × ℕ →+ ℕ := ⟨⟨fun c => c.1 * n + c.2 * r, by simp⟩, fun _ _ => by simp; ring⟩

def env (n r : ℕ) : Env F (ℕ × ℕ) Empty := ⟨1, degrees n r, Empty.elim⟩

omit [NumberField F] in
theorem onLeg_sum {M : ℕ} (s : σ) (S : Finset γ) (A : γ → Matrix (Fin M) (Fin M) F) : onLeg s (∑ i ∈ S, A i) = ∑ i ∈ S, onLeg s (A i) :=
  map_sum (AddMonoidHom.ofMapSub (onLeg (F := F) (M := M) s) (onLeg_sub s)) A S

theorem eventually_le_mul (hε : 0 < ε) (c : ℝ) : ∀ᶠ K : ℕ in atTop, c ≤ ε * K :=
  (tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop c

theorem eventually_mul_le (hε : 0 < ε) (c : ℝ) : ∀ᶠ K : ℕ in atTop, ∀ n M : ℕ, K * n ≤ M → c * n ≤ ε * M :=
  (eventually_le_mul hε c).mono fun K h n M hM => by grw [h, ← hM, Nat.cast_mul, mul_assoc]

theorem alike_legWord {a ρ : F} (h : Clears D a ρ) (hβ : Clears D 0 β) (hε : 0 < ε) (s : σ) :
    ∀ᶠ K in atTop, ∀ i < K, ∀ n r M : ℕ, r < n → M = K * n + r →
      ∃ A, Word.eval (env n r) M (legWord s a ρ β K i) = onLeg s A ∧ Alike (D ^ (3 * n)) (exp (ε * M)) A (β ^ (i * n) • aff M a ρ) := by
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨c, _, hc⟩ := alike_block h hβ h3
  filter_upwards [eventually_mul_le h3 c, eventually_le_mul (pow_pos h3 2) 2] with K hK hK' i hi n r M hr hM
  let m l := degrees n r (size l)
  have hm l : m l ≤ n := by by_cases h : l = 0 <;> simp [m, size, degrees, h, hr.le]
  have total : ∑ l ∈ range (K + 1), m l = M := by simp [sum_range_succ', m, size, degrees, hM]
  have hk l (hl : l ∈ range (K + 1)) : ∑ j ∈ range l, m j + m l ≤ M := by
    rw [← total, ← sum_range_succ]; exact sum_le_sum_of_subset (range_mono (mem_range.1 hl))
  have hj l : i * n + m l ≤ M := by nlinarith [hm l]
  refine ⟨∑ l ∈ range (K + 1), strip M a ρ β (i * n) (∑ j ∈ range l, m j) (m l), ?_, ?_⟩
  · rw [legWord, map_sum, onLeg_sum]
    refine sum_congr rfl fun l _ => ?_
    have : degrees n r (i, 0) = i * n := by simp [degrees]
    simp only [stripWord, strip, map_mul, map_sub, Word.eval_of, Letter.eval, env, map_add, map_sum, this, AlgEquiv.one_apply,
      onLeg_mul, onLeg_sub, m]
  rw [sum_congr rfl fun l hl => strip_eq h.ne_zero hβ.ne_zero (hj l) (hk l hl), ← sum_mul]
  conv => enter [4]; rw [← one_mul (_ • _)]
  refine ((alike_place (r := exp (ε / 3 * M + ε / 3 * M)) total fun l hl => ?_).mul_right _).mono ?_
  · refine (hc M _ _ _ (le_of_add_le_left (hj l)) (le_of_add_le_left (hk l hl))).pow_mono h.integral (by grw [hm]) ?_
    grw [hm, hK n M (by omega)]
  have : (K + 1 : ℕ) ≤ exp (ε / 3 * M) := by
    grw [← show K ≤ M by nlinarith, ← quadratic_le_exp_of_nonneg (by positivity)]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hK' K.cast_nonneg, mul_nonneg h3.le K.cast_nonneg]
  grw [this, ← exp_add]
  exact exp_le_exp.2 (by linarith)

theorem _root_.PCurvatureTheory.Hull.Alike.pow {r : ℝ} {A : Matrix κ κ F} (h : Alike D r A (β • 1)) (n : ℕ) : Alike (D ^ n) (r ^ n) (A ^ n) (β ^ n • 1) := by
  induction n with
  | zero => simpa using .refl 1
  | succ n ih => simpa only [pow_succ, smul_smul] using ih.mul h

theorem Clears.alike_pow (h : Clears D 0 β) {j k m : ℕ} (hj : j ≤ k + m) (hk : k ≤ j + m) (B : Matrix κ κ F) :
    Alike (D ^ m) (exp ((house β + house β⁻¹) * m)) (β ^ j • B) (β ^ k • B) := by
  wlog le : j ≤ k generalizing j k
  · exact (this hk hj (by omega)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  have digits x (hx : IsIntegral ℤ (D * x)) (h : house x ≤ house β + house β⁻¹) : Digits D (house β + house β⁻¹) (x • 1 : Matrix κ κ F) := by
    simpa using Digits.one.smul hx h
  have := Alike.of_inv (by simp [smul_smul, h.ne_zero]) (digits β (h.mul _ (by simp)) (by simp [house_nonneg]))
    (digits β⁻¹ (h.mul _ (by simp)) (by simp [house_nonneg]))
  simpa [smul_smul, pow_add] using ((this.symm.pow d).mul_right (β ^ j • B)).pow_mono h.integral (n := m) (by omega)
    (pow_le_exp (n := m) (add_nonneg (house_nonneg _) (house_nonneg _)) (by omega))

variable [Nonempty σ] {a ρ : σ → F}

theorem alike_word (h : ∀ s, Clears D (a s) (ρ s)) (hβ : Clears D 0 β) (hε : 0 < ε) : ∀ᶠ K in atTop, ∀ i < K, ∀ n r M : ℕ, r < n → M = K * n + r →
    Alike (D ^ (3 * n * card σ)) (exp (ε * M)) (Word.eval (env n r) M (word a ρ β K i)) (β ^ (i * n * card σ) • disc M a ρ) := by
  filter_upwards [eventually_all.2 fun s => alike_legWord (ε := ε / card σ) (h s) hβ (by positivity) s] with K hK i hi n r M hr hM
  choose A e hA using fun s => hK s i hi n r M hr hM
  simp only [word, map_list_prod, List.map_map, Function.comp_def, e, prod_onLeg]
  have := Alike.tensor hA
  rw [tensor_smul, ← pow_mul, ← pow_mul, ← exp_nat_mul] at this
  exact this.mono (le_of_eq (by congr 1; field_simp))

theorem exists_word (α : Type) (l : ℕ × ℕ → γ) (hρ : ∀ s, Clears D (a s) (ρ s)) (hβ : Clears D 0 β) {h : ℝ} (hh : 0 ≤ h) :
    ∃ c : ℕ, ∀ ε > 0, ∀ᶠ K : ℕ in atTop, ∃ W : Word F σ γ α, ∀ (e : Env F γ α) (M k : ℕ), Grid K M (e.cut ∘ l) → |k - h * M| ≤ M / K →
      Alike (e.conj D ^ (c * (M / K))) (exp (ε * M)) (Word.eval e M W) (e.conj β ^ k • disc M (e.conj ∘ a) (e.conj ∘ ρ)) := by
  obtain ⟨c, hc⟩ := exists_nat_ge h
  obtain ⟨s, hs⟩ : ∃ s, s = (c + 1) * card σ := ⟨_, rfl⟩
  have hhs : h < s := hc.trans_lt (Nat.cast_lt.2 (by nlinarith [Fintype.card_pos (α := σ)]))
  have s0 := hh.trans_lt hhs
  have one : Clears D 0 1 := ⟨one_ne_zero, hβ.integral, by simp [hβ.integral, isIntegral_zero]⟩
  refine ⟨5 * s + 2, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ > 0, ε = (c + 2) * δ := ⟨ε / (c + 2), by positivity, by field_simp⟩
  filter_upwards [alike_word hρ hβ hδ, alike_word (fun _ : σ => one) hβ hδ, eventually_gt_atTop 0,
    eventually_mul_le hδ ((house β + house β⁻¹) * (2 * s + 2))] with K h1 h0 hK small
  have K0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
  obtain ⟨i, lo, hi⟩ : ∃ i : ℕ, i * s ≤ h * K ∧ h * K < (i + 1) * s :=
    ⟨⌊h * K / s⌋₊, (le_div_iff₀ s0).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ s0).1 (Nat.lt_floor_add_one _)⟩
  have iK : i < K := (Nat.cast_lt (α := ℝ)).1 (by nlinarith)
  refine ⟨Word.rename l Empty.elim (word (fun _ => 0) (fun _ => 1) β K i ^ c * word a ρ β K i), fun e M k ⟨n, r, hr, hM, cut⟩ hk => ?_⟩
  have near : i * s * n ≤ k + (2 * s + 2) * n ∧ k ≤ i * s * n + (2 * s + 2) * n := by
    have : (M / K : ℝ) ≤ 2 * n := (div_le_iff₀ K0).2 (by norm_cast; nlinarith)
    replace hk := abs_le.1 (hk.trans this)
    have : h * r ≤ s * n := by gcongr
    rify [hM] at hk ⊢
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right lo n.cast_nonneg, mul_le_mul_of_nonneg_right hi.le n.cast_nonneg, mul_nonneg hh r.cast_nonneg]
  replace h0 := h0 i iK n r M hr hM
  rw [show disc M (fun _ : σ => (0 : F)) (fun _ => 1) = 1 from (congr_arg tensor (funext fun _ => aff_zero_one)).trans tensor.map_one] at h0
  have key := (h0.pow c).mul (h1 i iK n r M hr hM)
  rw [smul_smul, show (β ^ (i * n * card σ)) ^ c * β ^ (i * n * card σ) = β ^ (i * s * n) by rw [hs]; ring] at key
  replace key := key.trans (hβ.alike_pow near.1 near.2 _)
  simp only [← pow_mul, ← pow_add, ← exp_nat_mul, ← exp_add] at key
  have hn : n ≤ M / K := (Nat.le_div_iff_mul_le hK).2 (by linarith)
  replace key := (key.pow_mono (n := (5 * s + 2) * (M / K)) (r' := exp ((c + 2) * δ * M)) hβ.integral (by grw [← hn, hs]; linarith)
    (exp_le_exp.2 (by push_cast; linarith [small n M (by omega)]))).map e.conj
  have : e.comap l Empty.elim = (env n r).map e.conj := by
    rw [Env.comap, Env.map]; congr 1; exacts [funext cut, funext (·.elim)]
  rw [Word.eval_rename, this, Word.eval_map, map_mul, map_pow, ← map_pow e.conj D]
  convert key using 1
  ext q p
  have (f : Polynomial F) q := (f.coeff_map (e.conj : F →+* F) q).symm
  simp only [RingHom.coe_coe] at this
  simp [disc, this, -Polynomial.coeff_map]

end PCurvatureTheory.Hull.Discs
