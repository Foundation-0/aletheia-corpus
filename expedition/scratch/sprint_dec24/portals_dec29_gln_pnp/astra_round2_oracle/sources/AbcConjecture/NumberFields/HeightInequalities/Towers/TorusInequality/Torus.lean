module
public import AbcConjecture.NumberFields.TorusDescent.PlaceClasses

@[expose] public section

noncomputable section
namespace AbcNumberFields.TorusTowers
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities
open AbcNumberFields.V.EffSharp.Adjunction (subst)

namespace TorusOf

section Algebra
variable {γ ι S : Type} [CommRing S]

lemma evalAt_eq_eval_subst (c : γ → S) (x : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    evalAt c x P = eval x (subst c P) := by
  simp only [subst]
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalAt]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rw [map_mul, hp, map_mul, map_mul]
    cases n <;> simp [evalAt]

lemma evalAt_pderiv (c : γ → S) (x : ι → S) (l : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    evalAt c x (pderiv (Sum.inr l) P) = eval x (pderiv l (subst c P)) := by
  simp only [subst]
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalAt]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    have e1 := evalAt_eq_eval_subst c x p
    simp only [subst] at e1
    rw [pderiv_mul, map_mul, pderiv_mul, map_add, map_add, map_mul, map_mul, map_mul, hp, e1]
    cases n with
    | inl k => simp [evalAt]
    | inr j =>
      by_cases h : j = l
      · subst h; simp [evalAt]
      · simp [evalAt, h]

lemma card_support_le {ι : Type} [Fintype ι] {D : ℕ} (P : MvPolynomial ι ℤ) (h : P.totalDegree ≤ D) :
    P.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ m ∈ P.support, ∀ v, m v < D + 1 := by
    intro m hm v
    have h1 := le_totalDegree hm
    have h2 : m v ≤ m.sum fun _ e => e := by
      show m v ≤ ∑ v ∈ m.support, m v
      by_cases hv : v ∈ m.support
      · exact Finset.single_le_sum (f := fun v => m v) (fun _ _ => Nat.zero_le _) hv
      · simp [Finsupp.notMem_support_iff.mp hv]
    omega
  calc P.support.card = Fintype.card P.support := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (ι → Fin (D + 1)) := Fintype.card_le_of_injective
        (fun m v => ⟨(m : ι →₀ ℕ) v, key m m.2 v⟩) (by
          intro m m' h
          apply Subtype.ext
          ext v
          simpa using congrArg Fin.val (congrFun h v))
    _ = (D + 1) ^ Fintype.card ι := by simp

lemma sum_natAbs_coeff_le {α τ : Type} (t : Finset α) (e : α → τ →₀ ℕ) :
    ∑ a ∈ (∑ j ∈ t, monomial (e j) (1 : ℤ)).support, ((∑ j ∈ t, monomial (e j) (1 : ℤ)).coeff a).natAbs
      ≤ t.card := by
  classical
  have hc : ∀ a, (∑ j ∈ t, monomial (e j) (1 : ℤ)).coeff a = ((t.filter (e · = a)).card : ℤ) := by
    intro a
    simp [coeff_monomial, Finset.sum_boole]
  have hsub : (∑ j ∈ t, monomial (e j) (1 : ℤ)).support ⊆ t.image e := by
    intro a ha
    rw [mem_support_iff, hc] at ha
    have hne : (t.filter (e · = a)).Nonempty := Finset.card_ne_zero.mp (by exact_mod_cast ha)
    obtain ⟨j, hj⟩ := hne
    rw [Finset.mem_filter] at hj
    exact Finset.mem_image.mpr ⟨j, hj.1, hj.2⟩
  calc _ ≤ ∑ a ∈ t.image e, ((∑ j ∈ t, monomial (e j) (1 : ℤ)).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset hsub
    _ = ∑ a ∈ t.image e, (t.filter (e · = a)).card := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hc]; simp
    _ = t.card := (Finset.card_eq_sum_card_image e t).symm

end Algebra

section Locus
variable {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)

abbrev Coeffs := Σ i : Fin r, (ρ i).support

def generic (i : Fin r) : MvPolynomial (Coeffs ρ ⊕ Fin s ⊕ Fin r) ℤ :=
  ∑ m ∈ (ρ i).support.attach, X (Sum.inl ⟨i, m⟩) * rename Sum.inr (monomial (m : Fin s ⊕ Fin r →₀ ℕ) 1)

def coeffs (k : Coeffs ρ) : ℚ := (ρ k.1).coeff k.2

def locus : Locus (Fin s) r where
  γ := Coeffs ρ
  c := coeffs ρ
  s := s
  e := Function.Embedding.refl _
  R _ := 0
  ρ := generic ρ

lemma subst_generic (i : Fin r) :
    subst (coeffs ρ) (generic ρ i) = map (Int.castRingHom ℚ) (ρ i) := by
  conv_rhs => rw [as_sum (ρ i), map_sum, ← Finset.sum_attach (ρ i).support]
  rw [generic, subst, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, Sum.elim_inl, aeval_monomial, map_monomial,
    monomial_eq (s := (m : Fin s ⊕ Fin r →₀ ℕ))]
  simp [coeffs, Finsupp.prod]

lemma evalAt_generic (x : Fin s ⊕ Fin r → ℚ) (i : Fin r) :
    evalAt (locus ρ).c x ((locus ρ).ρ i) = aeval x (ρ i) := by
  show evalAt (coeffs ρ) x (generic ρ i) = _
  rw [evalAt_eq_eval_subst, subst_generic, eval_map, aeval_def, algebraMap_int_eq]

lemma evalAt_pderiv_generic (x : Fin s ⊕ Fin r → ℚ) (i : Fin r) (l : Fin s ⊕ Fin r) :
    evalAt (locus ρ).c x (pderiv (Sum.inr l) ((locus ρ).ρ i)) = aeval x (pderiv l (ρ i)) := by
  show evalAt (coeffs ρ) x (pderiv (Sum.inr l) (generic ρ i)) = _
  rw [evalAt_pderiv, subst_generic, pderiv_map, eval_map, aeval_def, algebraMap_int_eq]

lemma aeval_jacobian_generic (x : Fin s ⊕ Fin r → ℚ) :
    aeval x (jacobian fun i => subst (locus ρ).c ((locus ρ).ρ i)) = aeval x (jacobian ρ) := by
  show aeval x (jacobian fun i => subst (coeffs ρ) (generic ρ i)) = _
  simp_rw [subst_generic]
  have h : jacobian (fun i => map (Int.castRingHom ℚ) (ρ i)) = map (Int.castRingHom ℚ) (jacobian ρ) := by
    unfold jacobian
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [pderiv_map]
  rw [h, ← algebraMap_int_eq, aeval_map_algebraMap]

lemma term_eq (k : Coeffs ρ) (m : Fin s ⊕ Fin r →₀ ℕ) :
    (X (Sum.inl k) * rename Sum.inr (monomial m 1) : MvPolynomial (Coeffs ρ ⊕ Fin s ⊕ Fin r) ℤ) =
      monomial (Finsupp.single (Sum.inl k) 1 + m.mapDomain Sum.inr) 1 := by
  rw [rename_monomial, X, monomial_mul_monomial, one_mul]

lemma bounded_generic (i : Fin r) {D : ℕ} (hD : (ρ i).totalDegree ≤ D) :
    (generic ρ i).totalDegree ≤ D + 1 ∧
      ∑ a ∈ (generic ρ i).support, ((generic ρ i).coeff a).natAbs ≤ (ρ i).support.card := by
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, add_comm]
    refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans ?_) 1
    rw [totalDegree_monomial _ one_ne_zero]
    exact (le_totalDegree m.2).trans hD
  · have h : generic ρ i = ∑ m ∈ (ρ i).support.attach,
        monomial (Finsupp.single (Sum.inl ⟨i, m⟩) 1 + (m : Fin s ⊕ Fin r →₀ ℕ).mapDomain Sum.inr) (1 : ℤ) :=
      Finset.sum_congr rfl fun m _ => term_eq ρ _ _
    rw [h]
    exact (sum_natAbs_coeff_le _ _).trans (Finset.card_attach).le

end Locus

section Growth

lemma le_tower (n : ℕ) : n ≤ 2 ^ 2 ^ n :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le)

lemma tower_mono {p q : ℕ} (h : p ≤ q) : 2 ^ 2 ^ p ≤ 2 ^ 2 ^ q :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

lemma tower_succ (p : ℕ) : 2 ^ 2 ^ (p + 1) = 2 ^ 2 ^ p * 2 ^ 2 ^ p := by
  rw [pow_succ, pow_mul, sq]

lemma tower_add {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x + y ≤ 2 ^ 2 ^ (p + 1) := by
  rw [tower_succ]
  have : 2 ≤ 2 ^ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ p := Nat.pow_le_pow_right two_pos Nat.one_le_two_pow
  nlinarith

lemma tower_mul {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x * y ≤ 2 ^ 2 ^ (p + 1) := by
  rw [tower_succ]
  exact Nat.mul_le_mul hx hy

lemma tower_pow {x e p q : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (he : e ≤ 2 ^ q) : x ^ e ≤ 2 ^ 2 ^ (p + q) := by
  calc x ^ e ≤ (2 ^ 2 ^ p) ^ e := Nat.pow_le_pow_left hx e
    _ ≤ (2 ^ 2 ^ p) ^ 2 ^ q := Nat.pow_le_pow_right (by positivity) he
    _ = 2 ^ 2 ^ (p + q) := by rw [← pow_mul, ← pow_add]

lemma start_le (L K l : ℕ) :
    2 ^ (l + 1) + (K * (2 ^ 2 ^ L + 1) ^ K + (2 ^ 2 ^ L + 1)) + 2 ≤ 2 ^ 2 ^ (L + K + l + 5) := by
  have one : ∀ p, 1 ≤ 2 ^ 2 ^ p := fun p => Nat.one_le_two_pow
  have hD : 2 ^ 2 ^ L + 1 ≤ 2 ^ 2 ^ (L + 1) := tower_add le_rfl (one L)
  have hDK : (2 ^ 2 ^ L + 1) ^ K ≤ 2 ^ 2 ^ (L + 1 + K) := tower_pow hD (Nat.lt_two_pow_self).le
  have hK : K ≤ 2 ^ 2 ^ (L + 1 + K) := (le_tower K).trans (tower_mono (by omega))
  have h1 : K * (2 ^ 2 ^ L + 1) ^ K ≤ 2 ^ 2 ^ (L + 1 + K + 1) := tower_mul hK hDK
  have h2 : 2 ^ 2 ^ L + 1 ≤ 2 ^ 2 ^ (L + 1 + K + 1) := hD.trans (tower_mono (by omega))
  have hg := (tower_add h1 h2).trans (tower_mono (p := L + 1 + K + 1 + 1) (q := L + K + l + 3) (by omega))
  have ha : 2 ^ (l + 1) ≤ 2 ^ 2 ^ (L + K + l + 3) :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le).trans (tower_mono (by omega))
  have hag := tower_add ha hg
  have htwo : 2 ≤ 2 ^ 2 ^ (L + K + l + 3 + 1) := (le_tower 2).trans (tower_mono (by omega))
  exact tower_add hag htwo

lemma iterate_le (hfair : PolyDominatingIterateLaws) (l g Z : ℕ) (hZ : 2 ^ (l + 1) + g + 2 ≤ 2 ^ 2 ^ Z) :
    (fair (2 ^ (l + 1)))^[9 ^ 8] g ≤ 2 ^ 2 ^ (Z + (l + 5) * (2 * 9 ^ 8)) := by
  refine ((hfair _).2.1 _ g).trans (tower_pow hZ ?_)
  rw [pow_mul (2 : ℕ) (l + 5)]
  refine Nat.pow_le_pow_left ?_ _
  have : 1 ≤ 2 ^ (l + 1) := Nat.one_le_two_pow
  have h : 2 ^ (l + 5) = 16 * 2 ^ (l + 1) := by rw [show l + 5 = (l + 1) + 4 by omega, pow_add]; ring
  omega

lemma exponent_le (K k L : ℕ) (hk : 0 < k) :
    let l := 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)
    L + K + l + 5 + (l + 5) * (2 * 9 ^ 8) + 2 ≤ nextLog K k L := by
  intro l
  set P := k * (K + 1) ^ 3 * (L + 1) with hP
  have hP1 : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hLP : L ≤ P := by
    have : 1 ≤ k * (K + 1) ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have hKP : K ≤ P := by
    have h1 : K + 1 ≤ (K + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h2 : (K + 1) ^ 3 ≤ P := by
      rw [hP]
      exact (Nat.le_mul_of_pos_left _ hk).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos L))
    omega
  have hy : 2 * L + 4 * K + 40 + K + 1 ≤ 41 * ((K + 1) * (L + 1)) := by nlinarith
  have hl : l ≤ 4100 * P := by
    calc l ≤ 100 * k * (K + 1) ^ 2 * (41 * ((K + 1) * (L + 1))) := Nat.mul_le_mul_left _ hy
      _ = 4100 * P := by rw [hP]; ring
  have hN : nextLog K k L = 10 ^ 12 * P := by rw [nextLog, hP]; ring
  rw [hN]
  norm_num
  omega

lemma final_le (m E s K g D B : ℕ) (hE : 1 ≤ E) (hgE : g ≤ E) (hD : D ≤ g) (hs : s ≤ K)
    (hB : (K + 3) * E ^ 2 ≤ B) : (m * (E + 1) ^ s + 2) ^ E * (2 + g * D) ≤ (m + 2) ^ B := by
  have hu : 2 ≤ m + 2 := by omega
  have h1 : 1 ≤ (E + 1) ^ s := Nat.one_le_pow _ _ (by omega)
  have hE2 : E + 1 ≤ (m + 2) ^ E :=
    Nat.succ_le_of_lt ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hu E))
  have hbase : m * (E + 1) ^ s + 2 ≤ (m + 2) ^ (1 + E * s) := by
    calc m * (E + 1) ^ s + 2 ≤ (m + 2) * (E + 1) ^ s := by nlinarith
      _ ≤ (m + 2) * ((m + 2) ^ E) ^ s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hE2 s)
      _ = (m + 2) ^ (1 + E * s) := by rw [← pow_mul, pow_add, pow_one]
  have hgD : 2 + g * D ≤ (m + 2) ^ (E * E + 1) := by
    have : g * D ≤ E * E := Nat.mul_le_mul hgE (hD.trans hgE)
    have h2 : E * E + 1 < 2 ^ (E * E + 1) := Nat.lt_two_pow_self
    have h3 : 2 ^ (E * E + 1) ≤ (m + 2) ^ (E * E + 1) := Nat.pow_le_pow_left hu _
    omega
  have hexp : (1 + E * s) * E + (E * E + 1) ≤ B := by
    have : E ≤ E * E := Nat.le_mul_self E
    have : E * s * E ≤ K * (E * E) := by nlinarith
    nlinarith
  calc (m * (E + 1) ^ s + 2) ^ E * (2 + g * D)
      ≤ ((m + 2) ^ (1 + E * s)) ^ E * (m + 2) ^ (E * E + 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hbase E) hgD
    _ = (m + 2) ^ ((1 + E * s) * E + (E * E + 1)) := by rw [← pow_mul, ← pow_add]
    _ ≤ (m + 2) ^ B := Nat.pow_le_pow_right (by omega) hexp

lemma y_le (K k L : ℕ) (hkL : k ≤ 2 ^ L) :
    (K + 1) * (2 * (100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)) + 2 ^ L + 10 * K + 20) ≤
      2 ^ (2 * L + 4 * K + 40) := by
  have h2 : 2 ^ (2 * L + 4 * K + 40) = 2 ^ 40 * (2 ^ L * 2 ^ L * (2 ^ K * 2 ^ K * (2 ^ K * 2 ^ K))) := by ring
  set A := 2 ^ L with hA
  set B := 2 ^ K with hB
  have hA1 : L + 1 ≤ A := Nat.lt_two_pow_self
  have hB1 : K + 1 ≤ B := Nat.lt_two_pow_self
  rw [h2]
  have hy : 2 * L + 4 * K + 40 + K + 1 ≤ 41 * (A * B) := by nlinarith
  have hk2 : (K + 1) ^ 2 ≤ B * B := by nlinarith
  have step : 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) ≤ 100 * A * (B * B) * (41 * (A * B)) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hkL) hk2) hy
  have hsmall : A + 10 * K + 20 ≤ 31 * (A * B) := by nlinarith
  calc (K + 1) * (2 * (100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)) + A + 10 * K + 20)
      ≤ B * (2 * (100 * A * (B * B) * (41 * (A * B))) + 31 * (A * B)) := by
        apply Nat.mul_le_mul hB1; omega
    _ ≤ 2 ^ 40 * (A * A * (B * B * (B * B))) := by
        have : 1 ≤ A := by omega
        have : 1 ≤ B := by omega
        have : A * B ≤ A * A * (B * B * B) := by
          have : 1 ≤ A * (B * B) := Nat.one_le_iff_ne_zero.mpr (by positivity)
          nlinarith
        nlinarith

end Growth

section Assembly
variable {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)

lemma totalDegree_map_le {σ : Type} (f : ℤ →+* ℚ) (P : MvPolynomial σ ℤ) :
    (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset f P)

lemma ht_intCast_le (n : ℤ) {B : ℕ} (hB : 1 ≤ B) (hn : n.natAbs ≤ B) : AbcVojtaHyperbolicity.ht (n : ℚ) ≤ Real.log B := by
  rw [AbcVojtaHyperbolicity.ht, Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max, Rat.num_intCast,
    Rat.den_intCast]
  have h0 : (0 : ℝ) < (max n.natAbs 1 : ℕ) := by exact_mod_cast lt_max_of_lt_right one_pos
  exact Real.log_le_log h0 (by exact_mod_cast max_le hn hB)

lemma card_coeffs_le {D K : ℕ} (hD : ∀ i, (ρ i).totalDegree ≤ D) (hK : s + r ≤ K) :
    Fintype.card (Coeffs ρ) ≤ K * (D + 1) ^ K := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe]
  calc ∑ i, (ρ i).support.card ≤ ∑ _i : Fin r, (D + 1) ^ K := Finset.sum_le_sum fun i _ =>
        (card_support_le _ (hD i)).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
          (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hK))
    _ = r * (D + 1) ^ K := by simp
    _ ≤ K * (D + 1) ^ K := Nat.mul_le_mul_right _ (by omega)

lemma height_le {X D : ℕ} (hX : 2 ≤ X) (hρ : ∀ i, SharpDiscriminant.StateDescentLemmas.Small X D (ρ i)) :
    (locus ρ).height ≤ 1 + Fintype.card (Coeffs ρ) * (D * Real.log X) := by
  show 1 + ∑ k : Coeffs ρ, AbcVojtaHyperbolicity.ht (coeffs ρ k) ≤ _
  have h : ∀ k : Coeffs ρ, AbcVojtaHyperbolicity.ht (coeffs ρ k) ≤ D * Real.log X := by
    intro k
    have hn : ((ρ k.1).coeff k.2).natAbs ≤ X ^ D :=
      (Finset.single_le_sum (f := fun a => ((ρ k.1).coeff a).natAbs) (fun _ _ => Nat.zero_le _) k.2.2).trans
        (hρ k.1).2
    have h1 := ht_intCast_le ((ρ k.1).coeff k.2) (Nat.one_le_pow _ _ (by omega)) hn
    rwa [Nat.cast_pow, Real.log_pow] at h1
  have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h k
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  linarith

lemma size_locus {D K : ℕ} (hr : 0 < r) (hD : ∀ i, (ρ i).totalDegree ≤ D) (hK : s + r ≤ K) :
    (locus ρ).Size (K * (D + 1) ^ K + (D + 1)) := by
  refine ⟨(card_coeffs_le ρ hD hK).trans (Nat.le_add_right _ _), fun _ => ?_, fun i => ?_⟩
  · show Bounded _ (0 : MvPolynomial (Coeffs ρ ⊕ Fin s) ℤ)
    exact ⟨by simp, by simp⟩
  · show Bounded _ (generic ρ i)
    obtain ⟨h1, h2⟩ := bounded_generic ρ i (hD i)
    refine ⟨h1.trans (Nat.le_add_left _ _), h2.trans ?_⟩
    have hc : (ρ i).support.card ≤ (D + 1) ^ K := (card_support_le _ (hD i)).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hK))
    have hK1 : (D + 1) ^ K ≤ K * (D + 1) ^ K := Nat.le_mul_of_pos_left _ (by omega)
    exact hc.trans (hK1.trans ((Nat.le_add_right _ _).trans (Nat.lt_two_pow_self).le))

lemma at_locus (x : Fin s ⊕ Fin r → ℚ) (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) (hx : ∀ l, x l ≠ 0)
    (hzero : ∀ i, aeval x (ρ i) = 0) (hjac : aeval x (jacobian ρ) ≠ 0) (htan : IsTangent ρ x V) :
    (locus ρ).At x V V where
  ne_zero := hx
  zero i := by rw [evalAt_generic]; exact hzero i
  jacobian_ne := by rw [aeval_jacobian_generic]; exact hjac
  etale := ⟨fun i hi => (hi (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim,
    fun v hv _ => funext fun l => hv l (Finset.mem_map.mpr ⟨l, Finset.mem_univ _, rfl⟩)⟩
  dual := htan.1
  tangent a := by
    unfold Locus.TangentTo
    intro i
    simp only [evalAt_pderiv_generic]
    exact htan.2 a i
  dual' a j := htan.1 a j
  tangent' a := by
    refine ⟨?_, fun i hi => (hi (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim⟩
    unfold Locus.TangentTo
    intro i
    simp only [evalAt_pderiv_generic]
    exact htan.2 a i

lemma normalFields_locus (x : Fin s ⊕ Fin r → ℚ) (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) (htan : IsTangent ρ x V)
    (g : ℕ) : (locus ρ).HasNormalFields x V g 0 := by
  refine ⟨Empty, inferInstance, Empty.elim, 0, 0, by simp, fun k => k.elim, Nat.zero_le _, fun b => b.elim0, ?_⟩
  refine ⟨fun b => b.elim0, fun z => ⟨z, 0, fun i => ?_⟩, 1, 1, one_pos, one_pos, by simp, fun _ => ⟨Sum.inl, ?_,
    fun b => b.elim0⟩⟩
  · have hd := htan.1
    simp only [Matrix.vecMul, dotProduct, Pi.add_apply, Matrix.zero_vecMul, Pi.zero_apply, add_zero]
    show z i = ∑ a : Fin s, z a * V a (Sum.inl i)
    simp [hd]
  · have h : V.submatrix id Sum.inl = 1 := by
      ext a b
      simp [htan.1, Matrix.one_apply]
    show (V.submatrix id Sum.inl).det ≠ 0
    rw [h, Matrix.det_one]
    exact one_ne_zero

end Assembly

end TorusOf

open TorusOf in
theorem torusOf : TorusOf := by
  intro hfair hint hgate K k L m hk hkL s r X ρ x V J hs hr hK hX hρ hjac hx htan hJ hsum hgain
  have hD : ∀ i, (ρ i).totalDegree ≤ 2 ^ 2 ^ L := fun i => (hρ i).1.1
  obtain ⟨l, hl⟩ : ∃ l, l = 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = K * (2 ^ 2 ^ L + 1) ^ K + (2 ^ 2 ^ L + 1) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, G = (fair (2 ^ (l + 1)))^[9 ^ 8] := ⟨_, rfl⟩
  have hgate' : TorusInequality (2 ^ (l + 1)) G := hG ▸ hgate _
  obtain ⟨W, hW⟩ : ∃ W, W = L + K + l + 5 + (l + 5) * (2 * 9 ^ 8) := ⟨_, rfl⟩
  have hgE : g ≤ G g := by
    have hid : id ≤ fair (2 ^ (l + 1)) := fun b => by
      show b ≤ fair _ b
      unfold fair
      exact le_trans ((Nat.le_add_left b (2 ^ (l + 1))).trans (Nat.le_add_right _ 2)) (Nat.le_self_pow (by positivity) _)
    rw [hG]
    exact Function.id_le_iterate_of_id_le hid _ g
  have le_preimage_slice_box : G g ≤ 2 ^ 2 ^ W := by
    rw [hG, hW]
    exact iterate_le hfair l g _ (hg ▸ start_le L K l)
  have hWN : W + 2 ≤ nextLog K k L := by
    subst hl hW
    exact exponent_le K k L hk
  have hKW : K + 3 ≤ W + 1 := by rw [hW]; omega
  clear hG hgate hW
  obtain ⟨E, hE⟩ : ∃ E, E = G g := ⟨_, rfl⟩
  rw [← hE] at hgE le_preimage_slice_box
  have hDg : 2 ^ 2 ^ L ≤ g := by rw [hg]; exact (Nat.le_succ _).trans (Nat.le_add_left _ _)
  have hE1 : 1 ≤ E := Nat.one_le_two_pow.trans (hDg.trans hgE)
  have hB : (K + 3) * E ^ 2 ≤ 2 ^ 2 ^ nextLog K k L := by
    have hE2 : E ^ 2 ≤ 2 ^ 2 ^ (W + 1) := by
      rw [sq]
      exact tower_mul le_preimage_slice_box le_preimage_slice_box
    have hK3 : K + 3 ≤ 2 ^ 2 ^ (W + 1) := (le_tower _).trans (tower_mono hKW)
    exact (tower_mul hK3 hE2).trans (tower_mono (by omega))
  have hnat := final_le m E s K g (2 ^ 2 ^ L) _ hE1 hgE hDg (by omega) hB
  have hlog2 : 1 ≤ 2 * Real.log X := by
    have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
    have := Real.log_two_gt_d9
    linarith
  have hlog0 : 0 ≤ Real.log X := by linarith
  have hT0 : (0 : ℝ) ≤ ((m + 2) ^ 2 ^ 2 ^ nextLog K k L : ℕ) * Real.log X :=
    mul_nonneg (Nat.cast_nonneg _) hlog0
  have hJ0 : 0 ≤ J := hT0.trans hJ
  have hheight : (locus ρ).height + 0 ≤ ((2 + g * 2 ^ 2 ^ L : ℕ) : ℝ) * Real.log X := by
    have hh := height_le ρ hX fun i => hρ i |>.1
    have hcard : (Fintype.card (Coeffs ρ) : ℝ) ≤ g := by
      exact_mod_cast (card_coeffs_le ρ hD hK).trans (by rw [hg]; exact Nat.le_add_right _ _)
    have hDX : (0 : ℝ) ≤ ((2 ^ 2 ^ L : ℕ) : ℝ) * Real.log X := mul_nonneg (Nat.cast_nonneg _) hlog0
    have := mul_le_mul_of_nonneg_right hcard hDX
    push_cast at hh this ⊢
    nlinarith
  have hJc : ((((m * (E + 1) ^ s : ℕ) : ℝ) + 2) ^ E * ((locus ρ).height + 0)) ≤ J := by
    calc ((((m * (E + 1) ^ s : ℕ) : ℝ) + 2) ^ E * ((locus ρ).height + 0))
        ≤ ((((m * (E + 1) ^ s : ℕ) : ℝ) + 2) ^ E * (((2 + g * 2 ^ 2 ^ L : ℕ) : ℝ) * Real.log X)) := by
          gcongr
      _ = (((m * (E + 1) ^ s + 2) ^ E * (2 + g * 2 ^ 2 ^ L) : ℕ) : ℝ) * Real.log X := by push_cast; ring
      _ ≤ (((m + 2) ^ 2 ^ 2 ^ nextLog K k L : ℕ) : ℝ) * Real.log X :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnat) hlog0
      _ ≤ J := hJ
  have hrel : HasRelation E (J / (((m * (E + 1) ^ s : ℕ) : ℝ) + 1)) fun i => x (.inl i) := by
    have h := hgate'  (Fin s) r (locus ρ) K k (2 ^ L) l (2 * L + 4 * K + 40) g (m * (E + 1) ^ s) x V V
      J 0 hr hs hk (by rw [Fintype.card_fin]; exact hK)
      (fun i => by
        show (subst (coeffs ρ) (generic ρ i)).totalDegree ≤ _
        rw [subst_generic]
        exact (totalDegree_map_le _ _).trans (hD i))
      (by rw [hl]; exact y_le K k L hkL) hl.symm.le le_rfl (hg ▸ size_locus ρ hr hD hK)
      (at_locus ρ x V hx (fun i => (hρ i).2) hjac htan) (normalFields_locus ρ x V htan g)
      (by rw [← hE]; exact hJc) hsum hgain
    rw [← hE] at h
    exact h
  obtain ⟨H, hH0, ⟨hdeg, hcoef⟩, hev⟩ := hint s E m J (fun i => x (.inl i)) hJ0 hrel
  have hκ : E ≤ 2 ^ 2 ^ nextLog K k L := by
    have : E ≤ (K + 3) * E ^ 2 := by nlinarith
    omega
  exact ⟨H, hH0, ⟨hdeg.trans hκ, hcoef⟩, hev⟩

end AbcNumberFields.TorusTowers
