/- Reading edition
Combines symmetric valuation comparisons, Galois invariance and specialization hypotheses
to construct finite type valuation data for systems with bounded split fibers.
-/

import P.GeometricBounds.M.MonomialChartsAndAnalyticSectionBounds
import P.GeometricBounds.V.ValuationInputsForSolutionCounting

noncomputable section

open MvPolynomial

namespace ArithmeticCore.MilnorWood2.Cone

private def padWithZero {R : Type} [Zero R] {n : ℕ} (f : Fin n → R) (len : ℕ) (l : Fin len) : R :=
  if h : (l : ℕ) < n then f ⟨l, h⟩ else 0

private def System.symmetricRows (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (S : ι → Fin Q.r)
    (z : ι → Fin Q.N → R) (n₁ n₂ len : ℕ) : Fin 4 → Fin len → R :=
  ![padWithZero (symm (Q.coordProduct3 z) n₁) len, padWithZero (symm (Q.den z) n₁) len,
    padWithZero (symm (Q.badLocus S z) n₂) len, padWithZero (symm (Q.distinguishedDeltaProduct S z) n₂) len]

private lemma exists_valuationSubring_comap_eq3 {L M : Type} [Field L] [Field M] (f : L →+* M)
    (O : ValuationSubring L) : ∃ O' : ValuationSubring M, O'.comap f = O := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing (f.comp O.subtype)
  refine ⟨A, ValuationSubring.ext _ _ fun x => ⟨fun hfx => ?_, fun hx => hA ⟨x, hx⟩⟩⟩
  rw [ValuationSubring.mem_comap] at hfx
  by_contra hx
  have hx0 : x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
  have hunit : IsUnit ((f.comp O.subtype).codRestrict A.toSubring hA ⟨x⁻¹, hinv⟩) :=
    isUnit_iff_exists_inv.mpr ⟨⟨f x, hfx⟩, Subtype.ext (by
      simp [inv_mul_cancel₀ ((map_ne_zero f).mpr hx0)])⟩
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (IsUnit.of_map _ _ hunit)
  have : (u : L) = x := by
    have h := congrArg Subtype.val hu
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at h
    field_simp at h
    exact h
  exact hx (this ▸ u.2)

private lemma comap_valuation_le_iff6 {L M : Type} [Field L] [Field M] (f : L →+* M) (O : ValuationSubring M)
    (a b : L) : (O.comap f).valuation a ≤ (O.comap f).valuation b ↔ O.valuation (f a) ≤ O.valuation (f b) := by
  have key : ∀ {F : Type} [Field F] (A : ValuationSubring F) (a b : F), b ≠ 0 →
      (A.valuation a ≤ A.valuation b ↔ a / b ∈ A) := by
    intro F _ A a b hb
    rw [← A.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hb))]
  by_cases hb : b = 0
  · subst hb
    simp
  · rw [key _ _ _ hb, key _ _ _ ((map_ne_zero f).mpr hb), ValuationSubring.mem_comap, map_div₀]

private lemma exists_uniform_bound_iff {ι κ Γ : Type} [Finite κ] [Nonempty κ] [LinearOrder Γ] (f : ι → Γ) (g : κ → Γ) :
    (∃ j, ∀ i, f i ≤ g j) ↔ ∀ i, ∃ j, f i ≤ g j := by
  refine ⟨fun ⟨j, hj⟩ i => ⟨j, hj i⟩, fun h => ?_⟩
  obtain ⟨j, hj⟩ := Finite.exists_max g
  exact ⟨j, fun i => (h i).elim fun j' h' => h'.trans (hj j')⟩

private lemma padded_symm_valuation_le_iff (hS : SymmetricFunctionValuations) {M ι κ : Type} [Field M] [Fintype ι] [Fintype κ] [Nonempty ι]
    [Nonempty κ] (O : ValuationSubring M) (a : ι → M) (b : κ → M) (c : M) {n len : ℕ}
    (hι : Fintype.card ι ≤ n) (hκ : Fintype.card κ ≤ n) (hn : n ≤ len) :
    (∀ l, ∃ l', O.valuation (c ^ n.factorial * padWithZero (symm a n) len l) ≤
      O.valuation (padWithZero (symm b n) len l')) ↔ ∀ i, ∃ j, O.valuation (c * a i) ≤ O.valuation (b j) := by
  set v := O.valuation
  have hn₀ : 0 < n := Fintype.card_pos.trans_le hι
  have hfac : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  obtain ⟨hA₁, hA₂⟩ := (hS M ι a n hι).1 O
  obtain ⟨hB₁, hB₂⟩ := (hS M κ b n hκ).1 O
  have hLenEq : ∀ {e : Fin n → M} {k : Fin n}, padWithZero e len ⟨k, k.2.trans_le hn⟩ = e k := by
    intro e k
    simp [padWithZero]
  have hPowLe73 : ∀ s t : ValuationSubring.ValueGroup O, s ^ n.factorial ≤ t ^ n.factorial ↔ s ≤ t :=
    fun s t => pow_le_pow_iff_left₀ zero_le zero_le hfac
  calc (∀ l, ∃ l', v (c ^ n.factorial * padWithZero (symm a n) len l) ≤ v (padWithZero (symm b n) len l'))
      ↔ ∀ k, ∃ k', v (c ^ n.factorial * symm a n k) ≤ v (symm b n k') := by
        constructor
        · intro H k
          obtain ⟨l', hl'⟩ := H ⟨k, k.2.trans_le hn⟩
          rw [hLenEq] at hl'
          by_cases hl : (l' : ℕ) < n
          · exact ⟨⟨l', hl⟩, by simpa [padWithZero, hl] using hl'⟩
          · refine ⟨⟨0, hn₀⟩, hl'.trans ?_⟩
            simp [padWithZero, hl]
        · intro H l
          by_cases hl : (l : ℕ) < n
          · obtain ⟨k', hk'⟩ := H ⟨l, hl⟩
            exact ⟨⟨k', k'.2.trans_le hn⟩, by simpa [padWithZero, hl] using hk'⟩
          · exact ⟨⟨0, hn₀.trans_le hn⟩, by simp [padWithZero, hl]⟩
    _ ↔ ∀ i, ∃ j, v (c * a i) ≤ v (b j) := by
        constructor
        · intro H i
          obtain ⟨k, hk⟩ := hA₁ i
          obtain ⟨k', hk'⟩ := H k
          obtain ⟨j, hj⟩ := hB₂ k'
          refine ⟨j, (hPowLe73 _ _).mp ?_⟩
          calc v (c * a i) ^ n.factorial = v c ^ n.factorial * v (a i) ^ n.factorial := by rw [map_mul, mul_pow]
            _ ≤ v c ^ n.factorial * v (symm a n k) := by gcongr
            _ = v (c ^ n.factorial * symm a n k) := by rw [map_mul, map_pow]
            _ ≤ v (symm b n k') := hk'
            _ ≤ v (b j) ^ n.factorial := hj
        · intro H k
          obtain ⟨i, hi⟩ := hA₂ k
          obtain ⟨j, hj⟩ := H i
          obtain ⟨k', hk'⟩ := hB₁ j
          refine ⟨k', ?_⟩
          calc v (c ^ n.factorial * symm a n k) = v c ^ n.factorial * v (symm a n k) := by rw [map_mul, map_pow]
            _ ≤ v c ^ n.factorial * v (a i) ^ n.factorial := by gcongr
            _ = v (c * a i) ^ n.factorial := by rw [map_mul, mul_pow]
            _ ≤ v (b j) ^ n.factorial := (hPowLe73 _ _).mpr hj
            _ ≤ v (symm b n k') := hk'

private lemma exists_padded_symm_ne_zero (hS : SymmetricFunctionValuations) {M ι : Type} [Field M] [Fintype ι] [Nonempty ι]
    (a : ι → M) {n len : ℕ} (hι : Fintype.card ι ≤ n) (hn : n ≤ len) (ha : ∃ i, a i ≠ 0) :
    ∃ l, padWithZero (symm a n) len l ≠ 0 := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨k, hk⟩ := ((hS M ι a n hι).1 ⊤).1 i
  refine ⟨⟨k, k.2.trans_le hn⟩, fun h0 => hi ?_⟩
  simp only [padWithZero, k.2, dite_true, Fin.eta] at h0
  rw [h0, map_zero, le_zero_iff, pow_eq_zero_iff (Nat.factorial_ne_zero n)] at hk
  exact (Valuation.zero_iff _).mp hk

private lemma map_symm2 {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (f : R →+* R') (a : ι → R) (n : ℕ)
    (k : Fin n) : f (symm a n k) = symm (f ∘ a) n k := by
  simp only [symm, map_pow, Finset.esymm_map_val, map_sum, map_prod, Function.comp_apply]

private lemma map_aeval_eq_aeval_comp5 {R R' σ : Type} [CommRing R] [CommRing R'] (f : R →+* R') (z : σ → R)
    (P : MvPolynomial σ ℤ) : f (aeval z P) = aeval (f ∘ z) P :=
  comp_aeval_apply (f := z) f.toIntAlgHom P

private lemma System.map_coordinate_product (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (f : R →+* R')
    (z : ι → Fin Q.N → R) (t : ι → Fin Q.N) : f (Q.coordProduct3 z t) = Q.coordProduct3 (fun i => f ∘ z i) t := by
  simp only [System.coordProduct3, System.normalizedPower, map_prod, apply_ite f, map_pow, map_zero, Function.comp_apply]

private lemma System.map_den (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι]
    (f : R →+* R') (z : ι → Fin Q.N → R) (t : ι × (ι → Fin Q.N)) :
    f (Q.den z t) = Q.den (fun i => f ∘ z i) t := by
  simp only [System.den, System.normalizedPower, map_prod, apply_ite f, map_pow, map_zero, Function.comp_apply]

private lemma System.map_coordinate_delta_factor (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (i : ι) (p : Option (Fin Q.N) × Option (Fin Q.q)) :
    f (Q.optionalCoordDeltaFactor S z i p) = Q.optionalCoordDeltaFactor S (fun i => f ∘ z i) i p := by
  obtain ⟨p₁, p₂⟩ := p
  cases p₁ <;> cases p₂ <;> simp only [System.optionalCoordDeltaFactor, Option.elim, map_mul, map_one, map_aeval_eq_aeval_comp5] <;> rfl

private lemma System.map_coordinate_delta_product (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] (f : R →+* R')
    (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (t : ι → Option (Fin Q.N) × Option (Fin Q.q)) :
    f (Q.badLocus S z t) = Q.badLocus S (fun i => f ∘ z i) t := by
  simp only [System.badLocus, map_prod, Q.map_coordinate_delta_factor]

private lemma System.map_distinguished_delta_product (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι]
    (f : R →+* R') (S : ι → Fin Q.r) (z : ι → Fin Q.N → R)
    (t : (ι × Fin Q.q) × (ι → Option (Fin Q.N) × Option (Fin Q.q))) :
    f (Q.distinguishedDeltaProduct S z t) = Q.distinguishedDeltaProduct S (fun i => f ∘ z i) t := by
  simp only [System.distinguishedDeltaProduct, map_mul, map_prod, Q.map_coordinate_delta_factor, map_aeval_eq_aeval_comp5]

private lemma map_padWithZero {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {n : ℕ} (g : Fin n → R)
    (len : ℕ) (l : Fin len) : f (padWithZero g len l) = padWithZero (f ∘ g) len l := by
  unfold padWithZero
  split_ifs <;> simp

private lemma System.map_symmetric_rows (Q : System) {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι]
    [DecidableEq ι] (f : R →+* R') (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (n₁ n₂ len : ℕ) (k : Fin 4) (l : Fin len) :
    f (Q.symmetricRows S z n₁ n₂ len k l) = Q.symmetricRows S (fun i => f ∘ z i) n₁ n₂ len k l := by
  have hnum : f ∘ Q.coordProduct3 z = Q.coordProduct3 (fun i => f ∘ z i) := funext (Q.map_coordinate_product f z)
  have hden : f ∘ Q.den z = Q.den (fun i => f ∘ z i) := funext (Q.map_den f z)
  have hBadLocus : f ∘ Q.badLocus S z = Q.badLocus S (fun i => f ∘ z i) := funext (Q.map_coordinate_delta_product f S z)
  have hCurvePoint : f ∘ Q.distinguishedDeltaProduct S z = Q.distinguishedDeltaProduct S (fun i => f ∘ z i) := funext (Q.map_distinguished_delta_product f S z)
  fin_cases k <;>
    simp only [System.symmetricRows, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, map_padWithZero] <;>
    congr 1 <;> funext m <;> simp only [Function.comp_apply, map_symm2, hnum, hden, hBadLocus, hCurvePoint]

private lemma System.exists_forms_equiv_of_aut (hL : BaseChangeCompatibility2) (Q : System) {K L : Type} [Field K] [Field L]
    [Algebra K L] (x : Fin Q.N → K) (σ : L ≃ₐ[K] L) :
    ∃ e : Q.forms2 (algebraMap K L ∘ x) ≃ Q.forms2 (algebraMap K L ∘ x), ∀ i, (e i).1 = (i.1.1, σ ∘ i.1.2) := by
  have hmem : ∀ τ : L ≃ₐ[K] L, ∀ i : Q.forms2 (algebraMap K L ∘ x),
      (i.1.1, τ ∘ i.1.2) ∈ Q.forms2 (algebraMap K L ∘ x) := by
    intro τ i
    have h := (hL Q L L (τ : L →+* L) (algebraMap K L ∘ x)).2.1 i.1 i.2
    have hx : (τ : L →+* L) ∘ (algebraMap K L ∘ x) = algebraMap K L ∘ x := funext fun p => τ.commutes (x p)
    rw [hx] at h
    exact h
  refine ⟨⟨fun i => ⟨_, hmem σ i⟩, fun i => ⟨_, hmem σ.symm i⟩, fun i => ?_, fun i => ?_⟩, fun i => rfl⟩ <;>
    exact Subtype.ext (Prod.ext rfl (funext fun p => by simp))

private lemma System.coordinate_product_reindex (Q : System) {R ι : Type} [CommRing R] [Fintype ι] (z : ι → Fin Q.N → R)
    (e : ι ≃ ι) (t : ι → Fin Q.N) : Q.coordProduct3 (z ∘ e) t = Q.coordProduct3 z (t ∘ e.symm) :=
  Fintype.prod_equiv e _ _ fun i => by simp [System.normalizedPower]

private lemma System.den_reindex (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (z : ι → Fin Q.N → R) (e : ι ≃ ι) (t : ι × (ι → Fin Q.N)) :
    Q.den (z ∘ e) t = Q.den z (e t.1, t.2 ∘ e.symm) :=
  Finset.prod_equiv e (fun i => by simp [e.injective.ne_iff]) fun i _ => by simp [System.normalizedPower]

private lemma System.coordinate_delta_factor_reindex (Q : System) {R ι : Type} [CommRing R] (S : ι → Fin Q.r)
    (z : ι → Fin Q.N → R) (e : ι ≃ ι) (hS : ∀ i, S (e i) = S i) (i : ι)
    (p : Option (Fin Q.N) × Option (Fin Q.q)) : Q.optionalCoordDeltaFactor S (z ∘ e) i p = Q.optionalCoordDeltaFactor S z (e i) p := by
  simp [System.optionalCoordDeltaFactor, hS]

private lemma System.coordinate_delta_product_reindex (Q : System) {R ι : Type} [CommRing R] [Fintype ι] (S : ι → Fin Q.r)
    (z : ι → Fin Q.N → R) (e : ι ≃ ι) (hS : ∀ i, S (e i) = S i) (t : ι → Option (Fin Q.N) × Option (Fin Q.q)) :
    Q.badLocus S (z ∘ e) t = Q.badLocus S z (t ∘ e.symm) :=
  Fintype.prod_equiv e _ _ fun i => by simp [Q.coordinate_delta_factor_reindex S z e hS]

private lemma System.distinguished_delta_product_reindex (Q : System) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
    (S : ι → Fin Q.r) (z : ι → Fin Q.N → R) (e : ι ≃ ι) (hS : ∀ i, S (e i) = S i)
    (t : (ι × Fin Q.q) × (ι → Option (Fin Q.N) × Option (Fin Q.q))) :
    Q.distinguishedDeltaProduct S (z ∘ e) t = Q.distinguishedDeltaProduct S z ((e t.1.1, t.1.2), t.2 ∘ e.symm) := by
  unfold System.distinguishedDeltaProduct
  congr 1
  · simp [hS]
  · exact Finset.prod_equiv e (fun i => by simp [e.injective.ne_iff]) fun i _ => by
      simp [Q.coordinate_delta_factor_reindex S z e hS]

private lemma System.symmetric_rows_mem_base_range (hS : SymmetricFunctionValuations) (hL : BaseChangeCompatibility2) (Q : System) {K L : Type} [Field K]
    [Field L] [Algebra K L] [IsGalois K L] (x : Fin Q.N → K) [Fintype (Q.forms2 (algebraMap K L ∘ x))]
    [DecidableEq (Q.forms2 (algebraMap K L ∘ x))] [Nonempty (Q.forms2 (algebraMap K L ∘ x))] [Nonempty (Fin Q.N)]
    [Nonempty (Fin Q.q)] {n₁ n₂ len : ℕ}
    (h₁ : Fintype.card (Q.forms2 (algebraMap K L ∘ x) × (Q.forms2 (algebraMap K L ∘ x) → Fin Q.N)) ≤ n₁)
    (h₁' : Fintype.card (Q.forms2 (algebraMap K L ∘ x) → Fin Q.N) ≤ n₁)
    (h₂ : Fintype.card ((Q.forms2 (algebraMap K L ∘ x) × Fin Q.q) ×
      (Q.forms2 (algebraMap K L ∘ x) → Option (Fin Q.N) × Option (Fin Q.q))) ≤ n₂)
    (h₂' : Fintype.card (Q.forms2 (algebraMap K L ∘ x) → Option (Fin Q.N) × Option (Fin Q.q)) ≤ n₂)
    (k : Fin 4) (l : Fin len) :
    Q.symmetricRows (fun i : Q.forms2 (algebraMap K L ∘ x) => i.1.1) (fun i => i.1.2) n₁ n₂ len k l ∈
      (algebraMap K L).range := by
  set S : Q.forms2 (algebraMap K L ∘ x) → Fin Q.r := fun i => i.1.1
  set z : Q.forms2 (algebraMap K L ∘ x) → Fin Q.N → L := fun i => i.1.2
  have key : ∀ σ : L ≃ₐ[K] L, ∃ e : Q.forms2 (algebraMap K L ∘ x) ≃ Q.forms2 (algebraMap K L ∘ x),
      (∀ i, S (e i) = S i) ∧ (fun i => (σ : L →+* L) ∘ z i) = z ∘ e := by
    intro σ
    obtain ⟨e, he⟩ := Q.exists_forms_equiv_of_aut hL x σ
    exact ⟨e, fun i => by simp [S, he], funext fun i => by simp [z, he]⟩
  have hRangeMem9 : ∀ {n : ℕ} (a : Fin n → L), (∀ m, a m ∈ (algebraMap K L).range) →
      padWithZero a len l ∈ (algebraMap K L).range := by
    intro n a ha
    unfold padWithZero
    split_ifs
    · exact ha _
    · exact zero_mem _
  fin_cases k <;> simp only [System.symmetricRows, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
    refine hRangeMem9 _ fun m => ?_
  · refine (hS L _ (Q.coordProduct3 z) n₁ h₁').2 K (fun σ => ?_) m
    obtain ⟨e, -, he⟩ := key σ
    refine ⟨e.arrowCongr (Equiv.refl _), funext fun t => ?_⟩
    have h := Q.map_coordinate_product (σ : L →+* L) z t
    rw [he, Q.coordinate_product_reindex] at h
    exact h
  · refine (hS L _ (Q.den z) n₁ h₁).2 K (fun σ => ?_) m
    obtain ⟨e, -, he⟩ := key σ
    refine ⟨e.prodCongr (e.arrowCongr (Equiv.refl _)), funext fun t => ?_⟩
    have h := Q.map_den (σ : L →+* L) z t
    rw [he, Q.den_reindex] at h
    exact h
  · refine (hS L _ (Q.badLocus S z) n₂ h₂').2 K (fun σ => ?_) m
    obtain ⟨e, hPerm5, he⟩ := key σ
    refine ⟨e.arrowCongr (Equiv.refl _), funext fun t => ?_⟩
    have h := Q.map_coordinate_delta_product (σ : L →+* L) S z t
    rw [he, Q.coordinate_delta_product_reindex S z e hPerm5] at h
    exact h
  · refine (hS L _ (Q.distinguishedDeltaProduct S z) n₂ h₂).2 K (fun σ => ?_) m
    obtain ⟨e, hPerm5, he⟩ := key σ
    refine ⟨(e.prodCongr (Equiv.refl _)).prodCongr (e.arrowCongr (Equiv.refl _)), funext fun t => ?_⟩
    have h := Q.map_distinguished_delta_product (σ : L →+* L) S z t
    rw [he, Q.distinguished_delta_product_reindex S z e hPerm5] at h
    exact h

private lemma System.forms_encard_le_of_split (hL : BaseChangeCompatibility2) (Q : System) {K L : Type} [Field K] [Field L] [Algebra K L]
    (x : Fin Q.N → K) (hx : Q.IsSplitAlong (algebraMap K L ∘ x)) :
    (Q.forms2 (algebraMap K (AlgebraicClosure K) ∘ x)).encard ≤ (Q.forms2 (algebraMap K L ∘ x)).encard := by
  let φ : AlgebraicClosure K →+* AlgebraicClosure L :=
    (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
  have hφ : φ ∘ (algebraMap K (AlgebraicClosure K) ∘ x) = algebraMap L (AlgebraicClosure L) ∘ (algebraMap K L ∘ x) :=
    funext fun p => by
      change (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (algebraMap K _ (x p)) = _
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)]
      rfl
  calc _ ≤ (Q.forms2 (algebraMap L (AlgebraicClosure L) ∘ (algebraMap K L ∘ x))).encard := by
        refine Set.encard_le_encard_of_injOn (f := fun z => (z.1, φ ∘ z.2)) (fun z hz => ?_) ?_
        · have h := (hL Q _ _ φ (algebraMap K (AlgebraicClosure K) ∘ x)).2.1 z hz
          rw [hφ] at h
          exact h
        · intro z _ z' _ h
          simp only [Prod.mk.injEq] at h
          exact Prod.ext h.1 (funext fun p => φ.injective (congrFun h.2 p))
    _ = _ := ((hL Q L (AlgebraicClosure L) (algebraMap L _) _).2.2 hx).2.1

theorem finite_type_data_of_symm_and_split : InputsImplyFiniteTypeValuation := by
  intro hTranslate hProductBound hBoundedFibers hFiber hSplit Q K L _ _ _ _ c x hQ hx hxL hc
  classical
  let xBar : Fin Q.N → AlgebraicClosure K := algebraMap K (AlgebraicClosure K) ∘ x
  have hxb : Q.IsPoint2 xBar := (hSplit Q K (AlgebraicClosure K) (algebraMap K _) x).1.2 hx
  obtain ⟨hfin, T, hT⟩ := hBoundedFibers Q (AlgebraicClosure K) xBar hQ hxb
  have : Fintype (Q.forms2 xBar) := hfin.fintype
  have hcard : Fintype.card (Q.forms2 xBar) ≤ c := by
    have h := (Q.forms_encard_le_of_split hSplit x hxL).trans hc
    rwa [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, Nat.cast_le] at h
  have hbase := (hQ.point _ xBar hxb).1
  have : Nonempty (Q.forms2 xBar) := ⟨⟨_, hbase⟩⟩
  have : Nonempty (Fin Q.N) := ⟨((hQ.point _ xBar hxb).2.2.1 _ hbase).choose⟩
  have : Nonempty (Fin Q.q) := ⟨hx.2.choose⟩
  let S : Q.forms2 xBar → Fin Q.r := fun i => i.1.1
  let n₁ := (Q.N + 1) ^ (c + 1) * (c + 1)
  let n₂ := Fintype.card (Q.forms2 xBar → Option (Fin Q.N) × Option (Fin Q.q)) +
    Fintype.card ((Q.forms2 xBar × Fin Q.q) × (Q.forms2 xBar → Option (Fin Q.N) × Option (Fin Q.q)))
  let len := n₁ + n₂ + Q.N
  have hPowLe73 : Q.N ^ Fintype.card (Q.forms2 xBar) ≤ (Q.N + 1) ^ (c + 1) :=
    (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
  have h₁' : Fintype.card (Q.forms2 xBar → Fin Q.N) ≤ n₁ := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact hPowLe73.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have h₁ : Fintype.card (Q.forms2 xBar × (Q.forms2 xBar → Fin Q.N)) ≤ n₁ := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_comm]
    exact Nat.mul_le_mul hPowLe73 (by omega)
  have h₂' : Fintype.card (Q.forms2 xBar → Option (Fin Q.N) × Option (Fin Q.q)) ≤ n₂ := Nat.le_add_right _ _
  have h₂ : Fintype.card ((Q.forms2 xBar × Fin Q.q) × (Q.forms2 xBar → Option (Fin Q.N) × Option (Fin Q.q))) ≤ n₂ :=
    Nat.le_add_left _ _
  have hn₁ : n₁ ≤ len := by omega
  have hn₂ : n₂ ≤ len := by omega
  have hlen : 0 < len := lt_of_lt_of_le (by positivity) hn₁
  have : Nonempty (Fin len) := ⟨⟨0, hlen⟩⟩
  let A : Fin 4 → Fin len → AlgebraicClosure K := Q.symmetricRows S (fun i => i.1.2) n₁ n₂ len
  have hA : ∀ k l, A k l ∈ (algebraMap K (AlgebraicClosure K)).range :=
    Q.symmetric_rows_mem_base_range hTranslate hSplit x h₁ h₁' h₂ h₂'
  let y : AlgebraicClosure K → K := Function.invFun (algebraMap K (AlgebraicClosure K))
  have hy : ∀ k l, algebraMap K _ (y (A k l)) = A k l := fun k l => Function.invFun_eq (hA k l)
  obtain ⟨R₀, R, j, hR₀, hT₀, hTR, hj, hρ⟩ := hFiber K (AlgebraicClosure K)
    (Finset.univ.image x ∪ Finset.univ.image fun kl : Fin 4 × Fin len => y (A kl.1 kl.2)) T
  obtain ⟨xR, intToRealMatrix, hxR, hXRAux, hspec⟩ := hT R hTR
  have hx₀ : ∀ p, x p ∈ R₀ := fun p => hT₀ (by simp)
  have hw₀ : ∀ k l, y (A k l) ∈ R₀ := fun k l =>
    hT₀ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (k, l))))
  let x' : Fin Q.N → R₀ := fun p => ⟨x p, hx₀ p⟩
  let u : Fin Q.N → R₀ := fun p => if 0 < Q.wt p then x' p ^ (Q.W / (Q.wt p).toNat) else 0
  have hu : ∀ p, (u p : K) = Q.pow x p := fun p => by
    simp only [u, System.pow]; split_ifs <;> simp [x']
  have hPowMap : ∀ {F : Type} [Field F] (f : R₀ →+* F) p, f (u p) = Q.pow (f ∘ x') p := fun f p => by
    simp only [u, System.pow]; split_ifs <;> simp
  let wLift : Fin 4 → Fin len → R₀ := fun k l => ⟨y (A k l), hw₀ k l⟩
  let w : Fin 5 → Fin len → R₀ := ![wLift 0, wLift 1, wLift 2, wLift 3, padWithZero u len]
  have hw0 : w 0 = wLift 0 := rfl
  have hw1 : w 1 = wLift 1 := rfl
  have hW2 : w 2 = wLift 2 := rfl
  have hW3 : w 3 = wLift 3 := rfl
  have hRangeMem9 : ∀ {R' : Type} [Zero R'] {n : ℕ} (g : Fin n → R') (h : n ≤ len) (p : Fin n),
      padWithZero g len ⟨p, lt_of_lt_of_le p.2 h⟩ = g p := fun g h p => by simp [padWithZero]
  refine ⟨R₀, x', len, w, hR₀, fun p => rfl, ?_, ?_⟩
  swap
  · ext a
    simp only [Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro (rfl | ⟨l, rfl⟩)
      · exact Or.inl rfl
      · show ((padWithZero u len l : R₀) : K) = 0 ∨ ∃ p, Q.pow x p = ((padWithZero u len l : R₀) : K)
        unfold padWithZero
        split_ifs with h
        · exact Or.inr ⟨_, (hu _).symm⟩
        · exact Or.inl rfl
    · rintro (rfl | ⟨p, rfl⟩)
      · exact Or.inl rfl
      · refine Or.inr ⟨⟨p, by omega⟩, ?_⟩
        show ((padWithZero u len ⟨p, _⟩ : R₀) : K) = _
        rw [hRangeMem9 u (by omega) p, hu]
  intro L' _ _ ρ₀
  obtain ⟨ρ, hRhoComp⟩ := hρ (AlgebraicClosure L') ((algebraMap L' (AlgebraicClosure L')).comp ρ₀)
  have key : ∀ (r : R₀) (a : R), algebraMap K (AlgebraicClosure K) r = (a : AlgebraicClosure K) →
      algebraMap L' (AlgebraicClosure L') (ρ₀ r) = ρ a := by
    intro r a h
    have : j r = a := Subtype.ext ((hj r).trans h)
    rw [← this, ← RingHom.comp_apply ρ, hRhoComp]
    rfl
  let rhoInt : Q.forms2 xBar → Fin Q.N → AlgebraicClosure L' := fun i => ρ ∘ intToRealMatrix i
  obtain ⟨hSpecLeft2, hSpecRight⟩ := hspec (AlgebraicClosure L') ρ
  have hCompEq : ⇑(algebraMap L' (AlgebraicClosure L')) ∘ (⇑ρ₀ ∘ x') = ⇑ρ ∘ xR :=
    funext fun p => key _ _ (hxR p).symm
  have hzb : (fun i : Q.forms2 xBar => i.1.2) = fun i => R.val ∘ intToRealMatrix i :=
    funext fun i => funext fun p => (hXRAux i p).symm
  have hLiftEq : ∀ k l, algebraMap L' (AlgebraicClosure L') (ρ₀ (wLift k l)) = Q.symmetricRows S rhoInt n₁ n₂ len k l := by
    intro k l
    have h : algebraMap K _ ((wLift k l : R₀) : K) = ((Q.symmetricRows S intToRealMatrix n₁ n₂ len k l : R) : AlgebraicClosure K) := by
      show algebraMap K _ (y (A k l)) = _
      rw [hy]
      exact (congrArg (fun z => Q.symmetricRows S z n₁ n₂ len k l) hzb).trans
        (Q.map_symmetric_rows R.val.toRingHom S intToRealMatrix n₁ n₂ len k l).symm
    exact (key _ _ h).trans (Q.map_symmetric_rows _ _ _ _ _ _ _ _)
  have hQProp : Q.IsPoint2 (ρ₀ ∘ x') := (hSplit Q L' _ (algebraMap L' (AlgebraicClosure L')) (ρ₀ ∘ x')).1.1 (hCompEq ▸ hSpecLeft2)
  obtain ⟨hnum, hden, hCurvePoint, hSpecRest⟩ := hProductBound Q (AlgebraicClosure L') (Q.forms2 xBar) S rhoInt (ρ ∘ xR) hQ hSpecLeft2 hSpecRight
  have hRowNe : ∀ k, (∃ l, Q.symmetricRows S rhoInt n₁ n₂ len k l ≠ 0) → ∃ l, ρ₀ (wLift k l) ≠ 0 := by
    rintro k ⟨l, hl⟩
    exact ⟨l, fun h => hl (by rw [← hLiftEq, h, map_zero])⟩
  have hBadLocus : ∃ t, Q.badLocus S rhoInt t ≠ 0 := by
    obtain ⟨t, ht⟩ := hCurvePoint
    obtain ⟨t', h⟩ := (hSpecRest ⊤).1 t
    refine ⟨t', fun h0 => ht ?_⟩
    rw [h0, map_zero] at h
    exact (Valuation.zero_iff _).1 (le_antisymm h zero_le)
  refine ⟨hQProp, ?_, fun O => ?_⟩
  · intro i
    fin_cases i
    · exact hRowNe 0 (exists_padded_symm_ne_zero hTranslate _ h₁' hn₁ hnum)
    · exact hRowNe 1 (exists_padded_symm_ne_zero hTranslate _ h₁ hn₁ hden)
    · exact hRowNe 2 (exists_padded_symm_ne_zero hTranslate _ h₂' hn₂ hBadLocus)
    · exact hRowNe 3 (exists_padded_symm_ne_zero hTranslate _ h₂ hn₂ hCurvePoint)
    · obtain ⟨p, hp, hp0⟩ := (hQ.point L' _ hQProp).2.2.1 _ (hQ.point L' _ hQProp).1
      refine ⟨⟨p, by omega⟩, ?_⟩
      show ρ₀ (padWithZero u len ⟨p, _⟩) ≠ 0
      rw [hRangeMem9 u (by omega) p, hPowMap, System.pow, ite_eq_left (hQ.weights.2.2 p hp)]
      exact pow_ne_zero _ hp0
  obtain ⟨O', rfl⟩ := exists_valuationSubring_comap_eq3 (algebraMap L' (AlgebraicClosure L')) O
  obtain ⟨hgb, hbelow, hAbove⟩ := hSpecRest O'
  have hMapProp := comap_valuation_le_iff6 (algebraMap L' (AlgebraicClosure L')) O'
  refine ⟨fun l => ?_, fun hCond => ⟨fun a => ?_, ?_⟩⟩
  · have h := (padded_symm_valuation_le_iff hTranslate O' (Q.distinguishedDeltaProduct S rhoInt) (Q.badLocus S rhoInt) 1 h₂ h₂' hn₂).2
      (fun t => by simpa using hgb t)
    obtain ⟨l', hl'⟩ := h l
    refine ⟨l', (hMapProp _ _).2 ?_⟩
    rw [hW3, hW2, hLiftEq 3, hLiftEq 2]
    simp only [one_pow, one_mul] at hl'
    exact hl'
  all_goals
    have hs := ((hSplit Q L' _ (algebraMap L' (AlgebraicClosure L')) (ρ₀ ∘ x')).2.2 hCond).2.2 O'
  · rw [← hs.1 a, hCompEq, hbelow, System.valuationExponent, pow_mul]
    simp_rw [hMapProp, hw0, hw1, hLiftEq]
    have h := padded_symm_valuation_le_iff hTranslate O' (Q.den rhoInt) (Q.coordProduct3 rhoInt)
      (algebraMap L' (AlgebraicClosure L') a ^ Q.W) h₁ h₁' hn₁
    simp only [map_mul, map_pow, hLiftEq] at h ⊢
    exact h.symm
  · rw [← hs.2, hCompEq, hAbove, exists_uniform_bound_iff, exists_uniform_bound_iff]
    simp_rw [hMapProp, hW2, hW3, hLiftEq]
    have h := padded_symm_valuation_le_iff hTranslate O' (Q.badLocus S rhoInt) (Q.distinguishedDeltaProduct S rhoInt) 1 h₂' h₂ hn₂
    simp only [one_pow, one_mul] at h
    exact h.symm

end ArithmeticCore.MilnorWood2.Cone
