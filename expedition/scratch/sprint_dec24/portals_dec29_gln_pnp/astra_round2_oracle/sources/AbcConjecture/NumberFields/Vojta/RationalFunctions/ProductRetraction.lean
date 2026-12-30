module
public import AbcConjecture.NumberFields.Vojta.RationalFunctions.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Rational
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat

namespace FamilyRetraction
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem mem_dLe_of_le {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : Jet K n ι} (h : A ∈ weightedDegreeLE p _ K ω x) (hxy : x ≤ y) :
    A ∈ weightedDegreeLE p _ K ω y := mem_dLe.2 fun a ha => (mem_dLe.1 h a ha).trans hxy

theorem prod_mem_dLe {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → Jet K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ weightedDegreeLE p _ K ω (d i)) : ∏ i ∈ s, A i ∈ weightedDegreeLE p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dLe_pow (Submodule.zero_mem (weightedDegreeLE p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact dLe_mul (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem prod_fin_mem_dLe {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → Jet K n ι)
    (h : ∀ j, A j ∈ weightedDegreeLE p _ K ω γ) : ∏ j, A j ∈ weightedDegreeLE p _ K ω (a * γ) := by
  have := prod_mem_dLe Finset.univ A (fun _ => γ) fun j _ => h j
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this

theorem mul_mem_mul_dLe {ι : Type} {M : Submodule K (Jet K n ι)} {c c' : ℝ} {x y : Jet K n ι}
    (hx : x ∈ M * weightedDegreeLE p _ K 1 c) (hy : y ∈ weightedDegreeLE p _ K 1 c') : x * y ∈ M * weightedDegreeLE p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (dLe_mul hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz

theorem null₀_mul_dLe_mono {ι κ : Type} (r : Pt p κ (Jet K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k) (hc : c ≤ c') :
    null₀ p K n b r * weightedDegreeLE p _ K 1 c ≤ null₀ p K n k r * weightedDegreeLE p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h => mem_dLe_of_le h (by exact_mod_cast hb)))
    fun _ h => mem_dLe_of_le h hc

def coordinate {ι : Type} (l : ι) (j : ℕ) (h : j < n) : Var fun _ : ι => n := ⟨(l, j), h⟩

def towerBar (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : Jet K n ι :=
  (uni p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

def frobZero (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem frobZero_apply {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    frobZero p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

theorem towerBar_mem {ι : Type} (hn : 0 < n) (l : ι) : towerBar p K n l ∈ weightedDegreeLE p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (uni p (fun _ : ι => n) K l).coeff 0 = (X (coordinate l 0 hn) : Jet K n ι) := dif_pos hn
  rw [towerBar, hu, X_pow_eq_monomial]
  refine mem_dLe.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), deg, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [dv, coordinate, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

omit [Fact p.Prime] in
theorem pull_uni_coeff {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((uni p (fun _ : α => n) K a).coeff j) =
      (uni p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (uni p (fun _ : α => n) K a).coeff j = X (coordinate a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (uni p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (uni p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]

theorem vanishes_prod_sub {α β : Type} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {a : ℕ} (P R : Fin a → Jet K n (α ⊕ β)) (g : Jet K n (α ⊕ β))
    (h : ∀ j, Vanishes p K n den num (P j - g * R j)) :
    Vanishes p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    have := h j S x h0 hrel
    rwa [map_sub, map_mul, sub_eq_zero] at this
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj, Finset.prod_mul_distrib, Fin.prod_const,
    sub_self]

theorem vanishes_pow_sub {α β : Type} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {Y Z : Jet K n (α ⊕ β)} (a : ℕ) (h : Vanishes p K n den num (Y - Z)) :
    Vanishes p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]

theorem xBar_eq_pull {α β : Type} (u : α) :
    xBar p K n (β := β) u = pull p K n Sum.inl (towerBar p K n u) := by
  rw [towerBar, map_pow, pull_uni_coeff]
  rfl

theorem denBar_eq_pull {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    denBar p K n (β := β) den =
      pull p K n Sum.inl ((wittEval p K (uni p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1)) := by
  rw [map_pow, denBar]
  congr 1
  have hmap : (WittVector.map (pull p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (wittEval p K (uni p (fun _ : α => n) K)) = wittEval p K fun a => uni p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [wittEval, comp_eval₂Hom, wittEval]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff]
      exact pull_uni_coeff a j
  rw [← hmap, RingHom.comp_apply, WittVector.map_coeff]
  rfl

variable [CharP K p]

theorem denBar_mem_dLe {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)} {N : ℕ}
    (hden : den.totalDegree ≤ N) : denBar p K n (β := β) den ∈ weightedDegreeLE p (fun _ : α ⊕ β => n) K 1 N := by
  have key : denBar p K n (β := β) den =
      ((frobZero p n (Jet K n (α ⊕ β))).comp (wittEval p K fun a => uni p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, wittEval, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((frobZero p n (Jet K n (α ⊕ β))).comp (WittVector.map (algebraMap K (Jet K n (α ⊕ β))))) (den.coeff m) =
      algebraMap K (Jet K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, frobZero_apply, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_dLe_of_le (prod_mem_dLe _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => dLe_pow (towerBar_mem (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

end FamilyRetraction

open FamilyRetraction in
theorem familyKillableOf : FamilyRetractionReduction := by
  intro tools n N hn
  refine ⟨(n * N + N + 1) * 1, fun k κ a => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = a * (N + κ + 2 * k + 1) + 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  refine ⟨n * (b - 1) + n + a, b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1, ?_⟩
  intro p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum hbar hτ hfam
  classical
  obtain ⟨m, P, R, A, h, hPR, hh0, hhom, hY⟩ := hfam
  obtain ⟨hRet, -, -, hSourceGaloisDataForLargePrimes, -⟩ := tools p K n
  obtain ⟨T, hTpull, hT1, hTdeg, hTvan⟩ := hRet α β den num N 1 hn one_pos hden hnum hbar
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := denBar p K n (β := β) den with hDdef
  set H : Jet K n (α ⊕ β) := bar p _ K (rename (fun s => Sum.inl (e s)) h) with hHdef
  set xb : Jet K n (α ⊕ β) := xBar p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have hone : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ weightedDegreeLE p (fun _ : α ⊕ β => n) K 1 N := denBar_mem_dLe hn hden
  have hH : H ∈ weightedDegreeLE p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := bar_mem_dEq (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn) (hhom.rename_isHomogeneous
      (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact mem_dLe.2 fun c hc => le_of_eq (mem_dEq.1 h1 c hc)
  have hxbm : xb ∈ weightedDegreeLE p (fun _ : α ⊕ β => n) K 1 1 := towerBar_mem hn (Sum.inl u : α ⊕ β)
  have hpullA : ∀ x : Jet K n α, x ∈ weightedDegreeLE p _ K 1 (a * k) →
      pull p K n Sum.inl x ∈ weightedDegreeLE p (fun _ : α ⊕ β => n) K 1 (a * k) :=
    fun x hx => (hSourceGaloisDataForLargePrimes Sum.inl Sum.inl_injective).1 1 _ x hx
  have hTk : ∀ x : Jet K n (α ⊕ β), x ∈ weightedDegreeLE p _ K 1 (a * k) → T x ∈ weightedDegreeLE p _ K 1 k' := fun x hx =>
    mem_dLe_of_le (hTdeg 1 1 _ x zero_le_one hone hx) (by
      have h1 : a * k + (n * N + N + 1) * 1 ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith)
  let 𝒳 : Submodule K (Jet K n (α ⊕ β)) := Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have hthick : ∀ c : ℕ, thick p K n ((1 : ℕ) : ℝ) c (rel p K n den num) = null₀ p K n c (rel p K n den num) :=
    fun c => by simp only [thick, null₀, Nat.cast_one]
  refine ⟨𝒳, ?_, ?_, ?_, h, hh0, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact hTk _ (prod_fin_mem_dLe _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact hTdeg τ t₀ _ _ ht₀ hτ (prod_fin_mem_dLe _ fun j => (hPR (f j)).1)
  · have gen : ∀ f : Fin a → Fin m, ∃ B ∈ weightedDegreeLE p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - xb ^ a * B) ∈
          null₀ p K n k' (rel p K n den num) * weightedDegreeLE p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), hTk _ (prod_fin_mem_dLe _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have hvan := vanishes_prod_sub (den := den) (num := num) (fun j => P (f j)) (fun j => R (f j)) xb
        fun j => (hPR (f j)).2.2.2.2
      have hdeg : ∏ j, P (f j) - xb ^ a * ∏ j, R (f j) ∈ weightedDegreeLE p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (mem_dLe_of_le (prod_fin_mem_dLe _ fun j => (hPR (f j)).2.1) ?_)
          (mem_dLe_of_le (dLe_mul (dLe_pow hxbm a) (prod_fin_mem_dLe _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := hTvan b _ hb1 hdeg hvan
      rw [hthick] at hT
      have hTA : T (∏ j, P (f j) - xb ^ a * ∏ j, R (f j)) = T (∏ j, P (f j)) - xb ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, xBar_eq_pull, ← map_pow, hTpull]
      rw [hTA] at hT
      have hmul := mul_mem_mul_dLe hT (dLe_pow hD (n + a))
      have heq : D ^ (n * (b - 1)) * (T (∏ j, P (f j)) - xb ^ a * T (∏ j, R (f j))) * D ^ (n + a) =
          D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - xb ^ a * T (∏ j, R (f j))) := by ring
      rw [heq] at hmul
      refine null₀_mul_dLe_mono _ (by rw [hk']; omega) ?_ hmul
      have h1 : b + n * N * b + (a + n) * N ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact gen f
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨B₁, hB₁, h₁⟩ := hx
      obtain ⟨B₂, hB₂, h₂⟩ := hy
      refine ⟨B₁ + B₂, add_mem hB₁ hB₂, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (x + y - xb ^ a * (B₁ + B₂)) =
          D ^ (n * (b - 1) + n + a) * (x - xb ^ a * B₁) + D ^ (n * (b - 1) + n + a) * (y - xb ^ a * B₂) := by ring
      rw [e]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (c • x - xb ^ a * (c • B)) =
          c • (D ^ (n * (b - 1) + n + a) * (x - xb ^ a * B)) := by
        simp only [Algebra.smul_def]
        ring
      rw [e]
      exact Submodule.smul_mem _ c h₁
  · set Y : Jet K n (α ⊕ β) := ∑ i, pull p K n Sum.inl (A i) * P i with hYdef
    have hYa : Y ^ a = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * ∏ j, P (f j) := by
      rw [hYdef, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => pull p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
    have hvan : Vanishes p K n den num ((D * H) ^ a - Y ^ a) := vanishes_pow_sub a hY
    have hYm : Y ∈ weightedDegreeLE p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => dLe_mul ((hSourceGaloisDataForLargePrimes Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have hdeg : (D * H) ^ a - Y ^ a ∈ weightedDegreeLE p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (mem_dLe_of_le (dLe_pow (dLe_mul hD hH) a) ?_) (mem_dLe_of_le (dLe_pow hYm a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := hTvan b _ hb1 hdeg hvan
    rw [hthick] at hT
    have hDH : (D * H) ^ a = pull p K n Sum.inl
        (((wittEval p K (uni p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * bar p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (hSourceGaloisDataForLargePrimes Sum.inl Sum.inl_injective).2.2.2.1, rename_rename, ← denBar_eq_pull]
      rfl
    have hTDH : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), hDH, hTpull, hT1, ← hDH]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [hYa, map_sum]
      exact Finset.sum_congr rfl fun f _ => hTpull _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, hTDH, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m, D ^ (n * (b - 1)) * (pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) =
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        null₀ p K n k' (rel p K n den num) * weightedDegreeLE p _ K 1 k' ≤ (𝒳 ⊔ null₀ p K n k' (rel p K n den num)) * _) ?_
      refine null₀_mul_dLe_mono _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine mem_dLe_of_le (dLe_mul (dLe_pow hD _) (hpullA _ (prod_fin_mem_dLe _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : n * (b - 1) * N + a * k ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h3
      push_cast at h2 ⊢
      linarith

end AbcNumberFields.V.Rational
