module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.BlockLift.Factors
public import AbcConjecture.Foundations.WittJets.WittPolynomials.BlockLift.Weights

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.BlockLift
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]

variable (p) in
structure Blk (F : Fam K A (Var dep → ℕ)) (D : ℕ) (n : Var dep → ℕ → A) : Prop where
  mem : ∀ β i, n β i ∈ F.G (· = Pi.single β (p ^ i))
  nil : ∀ β i, n β i ^ p ^ (β.1.2 + 1) = 0
  cut : ∀ β : Var dep, ∀ x ∈ F.G fun w => p ^ (D + β.1.2 + 1) ≤ w β, x = 0

omit [Fact p.Prime] in
theorem p_eq_zero (K : Type) [Field K] [CharP K p] {A : Type} [CommRing A] [Algebra K A] : (p : A) = 0 := by
  rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]

variable {F : Fam K A (Var dep → ℕ)} {D : ℕ} {n : Var dep → ℕ → A}

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem Blk.pow_mem (h : Blk p F D n) (β : Var dep) (i s : ℕ) : n β i ^ s ∈ F.G (· = Pi.single β (s * p ^ i)) := by
  have := F.pow_mem addRel_eq (h.mem β i) s
  rwa [← Pi.single_smul, smul_eq_mul] at this

omit [Fintype ι] [CharP K p] in
theorem Blk.pow_eq_zero (h : Blk p F D n) (β : Var dep) {i k : ℕ} (hi : D + β.1.2 + 1 ≤ k + i) :
    n β i ^ p ^ k = 0 := by
  refine h.cut β _ (F.mono ?_ (h.pow_mem β i _))
  rintro w rfl
  rw [Pi.single_eq_same, ← pow_add]
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi

variable (p c) in
def corr (D : ℕ) (n : Var dep → ℕ → A) (β : Var dep) (z : ℤ) : A :=
  ∏ i ∈ Finset.range D, truncArtinHassePairing c (β.1.2 + 1) ((-z : ℤ) : WittVector p A) (n β i)

omit [Fintype ι] [CharP K p] in
theorem Blk.correction_mem_G_weight_le (h : Blk p F D n) (hc : IsArtinHasseCoeff p c) (β : Var dep) (z : ℤ) :
    corr p c D n β z ∈ F.G fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0 := by
  have hR : AddRel fun (m : ℕ) (w : Var dep → ℕ) => w β ≤ m ∧ ∀ β' ≠ β, w β' = 0 :=
    ⟨⟨le_rfl, fun _ _ => rfl⟩, fun a b w w' h h' => ⟨add_le_add h.1 h'.1, fun β' hβ => by
      rw [Pi.add_apply, h.2 β' hβ, h'.2 β' hβ]⟩⟩
  refine F.mono (fun w hw => ⟨hw.1.trans (sum_pow_le D β.1.2), hw.2⟩) (F.prod_mem hR _ fun i _ => ?_)
  refine truncArtinHassePairing_intCast_mem hc.zero (fun s => ?_) _ _
  by_cases hs : p ^ (β.1.2 + 1) ≤ s
  · rw [pow_eq_zero_of_le hs (h.nil β i)]
    exact zero_mem _
  · refine F.mono ?_ (h.pow_mem β i s)
    rintro w rfl
    exact ⟨by rw [Pi.single_eq_same]; exact Nat.mul_le_mul_right _ (not_le.1 hs).le,
      fun β' hβ => Pi.single_eq_of_ne hβ _⟩

omit [Fintype ι] in
theorem Blk.prod_mul_correction_eq_prod_artinHasse (h : Blk p F D n) (hc : IsArtinHasseCoeff p c) (β : Var dep) (z : ℤ) {M : ℕ}
    (hM : D + β.1.2 + 1 ≤ M) :
    (∏ i ∈ Finset.range M, truncArtinHassePairing c (β.1.2 + 1) (z : WittVector p A) (n β i)) * corr p c D n β z =
      ∏ k ∈ Finset.range (β.1.2 + 1), truncArtinHassePairing c (β.1.2 + 1) (z : WittVector p A) (n β (D + k)) := by
  have h1 : ∏ i ∈ Finset.range (D + (β.1.2 + 1)), truncArtinHassePairing c (β.1.2 + 1) (z : WittVector p A) (n β i) =
      ∏ i ∈ Finset.range M, truncArtinHassePairing c (β.1.2 + 1) (z : WittVector p A) (n β i) := by
    refine Finset.prod_subset (Finset.range_mono hM) fun i _ hi => ?_
    have h0 : n β i ^ p ^ 0 = 0 := h.pow_eq_zero β (by simp only [Finset.mem_range] at hi; omega)
    rw [pow_zero, pow_one] at h0
    rw [h0, truncArtinHassePairing_zero_right hc.zero]
  rw [← h1, Finset.prod_range_add, mul_right_comm, corr, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
  intro i _
  rw [Int.cast_neg]
  exact truncArtinHassePairing_mul_neg hc (p_eq_zero K) (h.nil β i) _

omit [Fintype ι] in
theorem Blk.prod_top (h : Blk p F D n) (hc : IsArtinHasseCoeff p c) (β : Var dep) :
    ∃ f : Polynomial K, f.coeff 0 = 1 ∧ ∏ k ∈ Finset.range (β.1.2 + 1),
      truncArtinHassePairing c (β.1.2 + 1) (((p : ℤ) ^ β.1.2 : ℤ) : WittVector p A) (n β (D + k)) =
        Polynomial.aeval (n β D ^ p ^ β.1.2) f := by
  refine ⟨∑ i ∈ Finset.range (p ^ (β.1.2 + 1)), (c i : Polynomial K) * Polynomial.X ^ i, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_finsetSum]
    simpa using sum_zero (S := K) hc.zero (p_pow_ne_zero (p := p) (β.1.2 + 1))
  · rw [Finset.prod_range_succ', Finset.prod_eq_one, one_mul, add_zero, truncArtinHassePairing_prime_pow K hc.zero (Nat.lt_succ_self _)]
    · simp
    · intro k _
      rw [truncArtinHassePairing_prime_pow K hc.zero (Nat.lt_succ_self _), h.pow_eq_zero β (by omega)]
      exact sum_zero hc.zero (p_pow_ne_zero _)

variable (p) in
def shift (D : ℕ) : Mon dep →+ (Var dep → ℕ) where
  toFun s β := p ^ D * s β
  map_zero' := by ext; simp
  map_add' s s' := by ext; simp [mul_add]

variable (dep) in
def pairs : Finset (Σ _ : Var dep, ℕ) := Finset.univ.sigma fun β => Finset.range (β.1.2 + 1)

omit [DecidableEq ι] in
theorem mem_pairs {a : Σ _ : Var dep, ℕ} : a ∈ pairs dep ↔ a.2 ≤ a.1.1.2 := by
  simp [pairs]

variable (p c) in
def chr (D : ℕ) (n : Var dep → ℕ → A) : O A dep :=
  ∏ a ∈ pairs dep, fac p dep c a.1.1.1 (dep a.1.1.1 - 1 - a.2) (n a.1 (D + (a.1.1.2 - a.2)))

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem Blk.mem_shift (h : Blk p F D n) (β : Var dep) (e : ℕ) :
    n β (D + e) ∈ (F.comap (shift p D)).G (· = Finsupp.single β (p ^ e)) := by
  refine F.mono ?_ (h.mem β _)
  rintro w rfl
  refine ⟨_, rfl, funext fun γ => ?_⟩
  by_cases hγ : γ = β
  · simp [shift, hγ, pow_add]
  · simp [shift, hγ]

omit [Fintype ι] [CharP K p] in
theorem Blk.mem_tow (h : Blk p F D n) (β : Var dep) {k : ℕ} (hk : k ≤ β.1.2) :
    n β (D + (β.1.2 - k)) ∈ (F.comap (shift p D)).G (Tow p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k)))) :=
  (F.comap _).mono (fun _ hs => hs ▸ tow_single β hk) (h.mem_shift β _)

omit [Fintype ι] [CharP K p] in
theorem Blk.nil' (h : Blk p F D n) (β : Var dep) (i : ℕ) : n β i ^ p ^ dep β.1.1 = 0 :=
  pow_eq_zero_of_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos β.2) (h.nil β i)

theorem Blk.isCharacter_chr (h : Blk p F D n) (hc : IsArtinHasseCoeff p c) : IsWittGroupCharacter p (chr p c D n) :=
  isCharacter_prod _ fun a _ => isCharacter_artinHasseFactor hc (p_eq_zero K) _ _ (h.nil' a.1 _)

theorem Blk.coeffSpanOfDegree_chr_le (h : Blk p F D n) (u : ι → ℕ) :
    coeffSpanOfDegree p K (chr p c D n) u ≤ (F.comap (shift p D)).G (Tow p u) := by
  have hg : (F.comap (shift p D)).Graded (fun I => Tow p (tw p I)) (chr p c D n) :=
    Fam.Graded.prod (addRel_tw addRel_tow) _
      fun a ha => graded_fac (p_eq_zero K) addRel_tow (h.mem_tow a.1 (mem_pairs.1 ha))
  refine Submodule.span_le.2 ?_
  rintro _ ⟨I, rfl, rfl⟩
  exact hg I

theorem Blk.ev_chr (h : Blk p F D n) (hc : IsArtinHasseCoeff p c) (z : ι → ℤ) :
    ev A dep (auxiliaryPoint p A z) (chr p c D n) =
      ∏ β : Var dep, ∏ k ∈ Finset.range (β.1.2 + 1), truncArtinHassePairing c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) := by
  rw [chr, map_prod, pairs, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun k hk => ?_
  have e : β.1.2 - (β.1.2 + 1 - 1 - k) = k := by
    rw [Finset.mem_range] at hk
    omega
  rw [ev_fac_int (p_eq_zero K), truncArtinHassePairing_eq_of_pow_eq_zero hc.zero β.2 _ (h.nil β _), e]

theorem Blk.coeff_chr_sub (h : Blk p F D n) (hc : IsArtinHasseCoeff p c) (β : Var dep) (hl : 0 < dep β.1.1) :
    (chr p c D n).coeff (Finsupp.single (vr β.1.1 0 hl) (p ^ (dep β.1.1 - 1 - β.1.2))) - n β D ∈
      (F.comap (shift p D)).G (Tow₂ p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2)))) := by
  classical
  have h1 := coeff_prod_fac_sub hc (p_eq_zero K) addRel_tow tow₂_add (pairs dep) (L := fun a => a.1.1.1)
    (e := fun a => dep a.1.1.1 - 1 - a.2) (ν := fun a => n a.1 (D + (a.1.1.2 - a.2)))
    (fun a ha => h.mem_tow a.1 (mem_pairs.1 ha)) (fun a _ => h.nil' a.1 _) hl (dep β.1.1 - 1 - β.1.2)
  have hm : (⟨β, β.1.2⟩ : Σ _ : Var dep, ℕ) ∈ pairs dep := mem_pairs.2 le_rfl
  rw [← Finset.add_sum_erase _ _ hm, ite_eq_left ⟨rfl, rfl⟩, Nat.sub_self, add_zero, ← sub_sub] at h1
  refine (Submodule.sub_mem_iff_left _ (Submodule.sum_mem _ ?_)).1 h1
  rintro ⟨γ, k⟩ ha
  obtain ⟨hne, ha⟩ := Finset.mem_erase.1 ha
  have hk : k ≤ γ.1.2 := mem_pairs.1 ha
  split_ifs with he
  swap
  · exact zero_mem _
  obtain ⟨he, he'⟩ : γ.1.1 = β.1.1 ∧ dep γ.1.1 - 1 - k = dep β.1.1 - 1 - β.1.2 := he
  have hγ := γ.2
  have hβ := β.2
  have hd : dep γ.1.1 = dep β.1.1 := by rw [he]
  have hkβ : k = β.1.2 := by omega
  have hlt : γ.1.2 - k ≠ 0 := fun e0 => hne (by
    have : γ = β := Subtype.ext (Prod.ext he (by omega))
    rw [this, hkβ])
  refine (F.comap _).mono ?_ (h.mem_shift γ _)
  rintro s rfl
  refine ⟨by rw [← he', ← he]; exact tow_single γ hk, ?_⟩
  rw [Finsupp.degree_single]
  exact Nat.one_lt_pow hlt (Fact.out : p.Prime).one_lt

end AbcFoundations.WittJets.WittPolynomials.BlockLift
