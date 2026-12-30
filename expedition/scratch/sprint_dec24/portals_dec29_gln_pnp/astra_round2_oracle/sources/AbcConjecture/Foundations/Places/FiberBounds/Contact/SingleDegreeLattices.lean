module

public import AbcConjecture.Foundations.Places.Torsion
public import AbcConjecture.Foundations.Places.FiberBounds.Contact.LocalIndices

@[expose] public section

open scoped ENNReal
open Polynomial
noncomputable section
namespace AbcFoundations.Contact
open PP PP.Sub Closed HarderNarasimhan Arith

abbrev ev (u : ℤ) (e : ℕ) : Matrix Unit (Fin e) ℤ := evRow (u, 1) e
abbrev shift (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := mulBy X n n

theorem ev_apply (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : ev u e k i = u ^ (i : ℕ) := by simp [evRow]
theorem mulBy_X_apply {R : Type} [CommRing R] {n : ℕ} (r i : Fin n) :
    mulBy (X : R[X]) n n r i = if (r : ℕ) = i + 1 then 1 else 0 := by
  rw [mulBy, ← pow_succ', coeff_X_pow]
theorem cast_ev (u : ℤ) (e : ℕ) : intCastMatrix₂ ℚ (ev u e) = evRow ((u : ℚ), 1) e := by
  ext k i
  simp [evRow]
theorem cast_shift (n : ℕ) : intCastMatrix₂ ℚ (shift n) = mulBy X n n := by
  ext r i
  simp [mulBy_X_apply]
theorem cast_trunc (n e : ℕ) : intCastMatrix₂ ℚ (trunc ℤ n e) = trunc ℚ n e := by
  ext r i
  simp [trunc]

theorem dvd_ev_sub_ev (u : ℤ) {e : ℕ} (k : Unit) (i : Fin e) : u ∣ ev u e k i - ev 0 e k i := by
  simpa only [ev_apply, sub_zero] using sub_dvd_pow_sub_pow u 0 i
private theorem dvd_sum_sub (u : ℤ) (n m : ℕ) :
    u ^ n ∣ u ^ m - ∑ r : Fin n, u ^ (r : ℕ) * if (r : ℕ) = m then 1 else 0 := by
  rcases lt_or_ge m n with h | h
  · rw [Finset.sum_eq_single ⟨m, h⟩ (fun r _ hr => by rw [ite_eq_right fun e => hr (Fin.ext e), mul_zero]) (by simp)]
    simp
  · rw [Finset.sum_eq_zero fun r _ => by rw [ite_eq_right (r.2.trans_le h).ne, mul_zero], sub_zero]
    exact pow_dvd_pow u h
theorem dvd_ev_sub_trunc (u : ℤ) {e : ℕ} (n : ℕ) (k : Unit) (i : Fin e) :
    u ^ n ∣ ev u e k i - (ev u n * trunc ℤ n e) k i := by
  simpa only [Matrix.mul_apply, ev_apply, trunc] using dvd_sum_sub u n i
theorem dvd_ev_mul_sub (u : ℤ) {n : ℕ} (k : Unit) (i : Fin n) :
    u ^ n ∣ (ev u n * (u • (1 : Matrix (Fin n) (Fin n) ℤ) - shift n)) k i - (0 : Matrix Unit (Fin n) ℤ) k i := by
  have := dvd_sum_sub u n (i + 1)
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, ev_apply, mulBy_X_apply, Matrix.zero_apply,
    sub_zero, smul_eq_mul, pow_succ'] using this

theorem map_row_le {R : Type} [CommRing R] {M : PP.{0} R} {ι : Type} [Fintype ι] (V : ι → M.Sub Unit)
    (c : Matrix Unit ι R) {Z : M.Sub Unit} (h : ∀ j, (V j).map (c () j • (1 : Matrix Unit Unit R)) ≤ Z) :
    (Finset.univ.inf fun j => (V j).comap (selectionMatrix₂ R fun _ : Unit => j)).map c ≤ Z := by
  rintro _ ⟨x, hx, rfl⟩
  have e : act M.W c x = ∑ j, act M.W (c () j • (1 : Matrix Unit Unit R)) fun _ => x j := by
    funext k
    simp [act_apply]
  rw [e]
  exact Z.1.sum_mem fun j hj => h j ⟨_, mem_comap_selectionMatrix.1 (mem_finset_inf.1 hx j hj), rfl⟩

theorem map_mulBy_X_directSum_le {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (U : ℕ → M.Sub Unit) (n i : ℕ) :
    (directSumSub fun j : Fin n => U (j + (i + 1))).map (mulBy X n n) ≤ directSumSub fun j : Fin n => U (j + i) := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_directSumSub _ _).2 fun r => ?_
  have e : (fun _ : Unit => act M.W (mulBy (X : K[X]) n n) x r) =
      ∑ j, mulBy (X : K[X]) n n r j • fun _ : Unit => x j := by
    funext
    simp [act_apply]
  rw [e]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [mulBy_X_apply]
  split_ifs with h
  · rw [one_smul, h, add_right_comm]
    exact (mem_directSumSub _ _).1 hx j
  · rw [zero_smul]
    exact Submodule.zero_mem _

variable {A : Arith} (ℓ : Nat.Primes) {u : ℤ} (hu : u ≠ 0) {e n : ℕ}

theorem padicValInt_pow (u : ℤ) (i : ℕ) : (padicValInt ℓ (u ^ i) : ℝ) = i * padicValInt ℓ u := by
  have := Fact.mk ℓ.2
  rw [padicValInt, Int.natAbs_pow, padicValNat.pow, Nat.cast_mul, padicValInt]

include hu

theorem rel_ev_le (Γ : A.M.Sub (Fin e)) (hlg : FiniteLengthSystem.lg (img (ev u e) Γ) = FiniteLengthSystem.lg (img (ev 0 e) Γ)) (n : ℕ) :
    (A.pl ℓ).T.rel (A.bar ℓ (img (ev u e) Γ)) ((A.bar ℓ Γ).map (ev u e) ⊔
      (A.pl ℓ).T.pw (n * padicValInt ℓ u) (A.bar ℓ (img (ev u e) Γ))) ≤ n * A.tauAtE ℓ (ev 0 e) Γ := by
  have hΓ := (A.bar_pure ℓ Γ).1
  refine (rel_sup_uniformizerPow_mul_le (A.bar_pure ℓ _).1.1 ((A.pl ℓ).T.map_mem'' _ _ hΓ.1) (Nat.cast_nonneg _) n).trans
    (mul_le_mul_right ?_ _)
  rw [rel_sup_uniformizerPow_congr (A.bar_pure ℓ _).1 (A.bar_pure ℓ (img (ev 0 e) Γ)).1
    (by rw [(A.bar_pure ℓ _).2, (A.bar_pure ℓ _).2, hlg]) (A.bar_map ℓ _ Γ) (A.bar_map ℓ _ Γ) (Nat.cast_nonneg _)
    (le_antisymm (sup_le (map_le_of_dvd (A.atPrime ℓ) hu (dvd_ev_sub_ev u) hΓ.2.1) le_sup_right)
      (sup_le (map_le_of_dvd (A.atPrime ℓ) hu (fun k i => dvd_sub_comm.1 (dvd_ev_sub_ev u k i)) hΓ.2.1)
        le_sup_right))]
  exact (A.pl ℓ).T.rel_anti_right _ le_sup_left

theorem map_ev_le {Γ : A.M.Sub (Fin e)} {H : A.M.Sub (Fin n)} (hJ : img (trunc ℤ n e) Γ ≤ H) :
    (A.bar ℓ Γ).map (ev u e) ≤ (A.bar ℓ H).map (ev u n) ⊔
      (A.pl ℓ).T.pw (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) := by
  rw [← padicValInt_pow]
  refine (map_le_of_dvd (A.atPrime ℓ) (pow_ne_zero n hu) (dvd_ev_sub_trunc u n) (A.bar_pure ℓ Γ).1.2.1).trans
    (sup_le_sup_right ?_ _)
  rw [← Sub.map_map]
  exact map_mono _ ((A.bar_map ℓ _ Γ).trans ((A.bar ℓ).mono hJ))

variable {U : ℕ → A.M.Sub Unit} (mono : Monotone U) (top : U n = ⊤) {𝔫 : (A.pl ℓ).T.Sub Unit}
  (h𝔫 : ∀ i : ℕ, (A.pl ℓ).T.pw (i * padicValInt ℓ u) (A.bar ℓ (U i)) ≤ 𝔫)
include mono top h𝔫

theorem rel_jet_le {H : A.M.Sub (Fin n)} (hN : img (shift n) H ≤ H) :
    (A.pl ℓ).T.rel ((A.bar ℓ H).map (ev u n)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * FiniteLengthSystem.lg (M := A.M) (H ⊓ directSumSub fun j : Fin n => U j)) ≤
      ENNReal.ofReal (padicValInt ℓ u * FiniteLengthSystem.lg H) := by
  set F : ℕ → A.M.Sub (Fin n) := fun i => H ⊓ directSumSub fun j : Fin n => U (j + i) with hF
  have last : F n = H := by
    have : (fun j : Fin n => U (j + n)) = fun _ => ⊤ := funext fun j => top_unique (top ▸ mono (Nat.le_add_left n j))
    simp only [hF, this, directSumSub_top, inf_top_eq]
  have low : (A.pl ℓ).T.pw (padicValInt ℓ (u ^ n)) ((A.pl ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [padicValInt_pow, ← bar_top, ← top]
    exact h𝔫 n
  have h := rel_le_of_chain (H := fun i => A.bar ℓ (F i)) (Z := 𝔫.comap (ev u n)) (q := padicValInt ℓ u)
    (fun i => (A.bar_pure ℓ _).1)
    (fun i => (A.bar ℓ).mono (inf_le_inf_left H (directSumSub_mono fun j => mono (by omega)))) ?_ (Nat.cast_nonneg _)
    (fun i => ?_) n
  · rwa [(A.bar_pure ℓ _).2, (A.bar_pure ℓ _).2, last, ← PreLen.rel_map_left] at h
  ·
    refine ((A.bar ℓ).mono inf_le_right).trans (map_le_iff.1 ?_)
    rw [bar_tensorDirectSum]
    refine map_row_le _ _ fun j => ?_
    rw [ev_apply, A.ell ℓ _ (A.bar_pure ℓ _).1.1 _ (pow_ne_zero _ hu), padicValInt_pow]
    exact h𝔫 j
  ·
    have pure := (A.bar_pure ℓ (F (i + 1))).1
    rw [← A.ell ℓ _ pure.1 u hu, ← add_sub_cancel (shift n) (u • 1)]
    refine (map_add_le _ _ _).trans (sup_le_sup ((A.bar_map ℓ _ _).trans ((A.bar ℓ).mono ?_)) (map_le_iff.1 ?_))
    · refine (map_inf_le _ _ _).trans (inf_le_inf hN ?_)
      rw [cast_shift]
      exact map_mulBy_X_directSum_le U n i
    · rw [Sub.map_map]
      refine (map_le_of_dvd (A.atPrime ℓ) (pow_ne_zero n hu) (dvd_ev_mul_sub u) pure.2.1).trans ?_
      rwa [map_zero_matrix, bot_sup_eq]

theorem rel_fibre_le {Γ : A.M.Sub (Fin e)} (hlg : FiniteLengthSystem.lg (img (ev u e) Γ) = FiniteLengthSystem.lg (img (ev 0 e) Γ))
    {H : A.M.Sub (Fin n)} (hJ : img (trunc ℤ n e) Γ ≤ H) (hN : img (shift n) H ≤ H) :
    (A.pl ℓ).T.rel (A.bar ℓ (img (ev u e) Γ)) 𝔫 +
      ENNReal.ofReal (padicValInt ℓ u * FiniteLengthSystem.lg (M := A.M) (H ⊓ directSumSub fun j : Fin n => U j)) ≤
      n * A.tauAtE ℓ (ev 0 e) Γ + ENNReal.ofReal (padicValInt ℓ u * FiniteLengthSystem.lg H) := by
  have low : (A.pl ℓ).T.pw (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) ≤ 𝔫 := by
    rw [← bar_top, ← top]
    exact h𝔫 n
  have pure := (A.bar_pure ℓ (img (ev u e) Γ)).1
  have mid : (A.bar ℓ Γ).map (ev u e) ⊔ (A.pl ℓ).T.pw (n * padicValInt ℓ u) (A.bar ℓ (img (ev u e) Γ)) ≤
      (A.pl ℓ).T.pw (n * padicValInt ℓ u) ((A.pl ℓ).T.o.pow Unit) ⊔ (A.bar ℓ H).map (ev u n) :=
    sup_le ((map_ev_le ℓ hu hJ).trans_eq (sup_comm _ _))
      (((uniformizerPow_le_uniformizerPow_iff _ pure.1 o_mem_C).2 pure.2.1).trans le_sup_left)
  have h₂ := (A.pl ℓ).T.rel_mono_left mid 𝔫
  rw [PreLen.rel_sup_of_le _ low] at h₂
  refine (add_le_add (((A.pl ℓ).T.rel_triangle _ _ 𝔫).trans (add_le_add (rel_ev_le ℓ hu Γ hlg n) h₂)) le_rfl).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (rel_jet_le ℓ hu mono top h𝔫 hN)

end AbcFoundations.Contact
