module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Jets
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.TopWittComponent
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.TaylorBound
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.WittBall
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.HenselBall

@[expose] public section

noncomputable section

namespace AbcNumberFields.V.Four.InverseJetsAux

open MvPolynomial WittJetsTheory AbcFoundations.WittJets.WittPolynomials AbcNumberFields.SharpDiscriminant.Aux AbcNumberFields.SharpDiscriminant.Aux.HenselBall
open AbcNumberFields.SharpDiscriminant.Rat (wittEval)

section Jets

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {s : ℕ}

def levelZeroJacobian₂ (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) :
    Matrix (Fin s) (Fin s) (MvPolynomial (Fin s) K) :=
  Matrix.of fun i l => (pderiv l (f i)).map (WittVector.constantCoeff (p := p) (R := K))

variable {F : Type} [Field F] [Algebra (MvPolynomial (Fin s) K) F] [Algebra K F]
  [IsScalarTower K (MvPolynomial (Fin s) K) F]

def yVar (m k : ℕ) (l : Fin s) : JetPolynomial₂ F s m := if h : k < m then X (l, ⟨k, h⟩) else 0

def jetPt (m : ℕ) (e : ℕ → Fin s → JetPolynomial₂ F s m) (l : Fin s) : WittVector p (JetPolynomial₂ F s m) :=
  vec p (C (algebraMap _ F (X l : MvPolynomial (Fin s) K))) fun k : Fin m => e k l

def invCoeff (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (k : ℕ) (i l : Fin s) : F :=
  ((algebraMap _ F (levelZeroJacobian₂ p f).det)⁻¹ * algebraMap _ F ((levelZeroJacobian₂ p f).adjugate i l)) ^ p ^ (k + 1)

def invStep (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m : ℕ)
    (e : ℕ → Fin s → JetPolynomial₂ F s m) (k : ℕ) (i : Fin s) : JetPolynomial₂ F s m :=
  ∑ l, C (invCoeff p f k i l) * (yVar m k l -
    (eval₂ (cst p K (JetPolynomial₂ F s m)) (fun l' => Iso.tr k (jetPt (K := K) p m e l')) (f l)).coeff (k + 1))

def invJet (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m : ℕ) : ℕ → Fin s → JetPolynomial₂ F s m :=
  seqRec (invStep p f m)

omit [Fact p.Prime] [CharP K p] [Algebra K F] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem tr_jetPt_congr (m : ℕ) {e e' : ℕ → Fin s → JetPolynomial₂ F s m} {k : ℕ}
    (h : ∀ n < k, e n = e' n) (l : Fin s) :
    Iso.tr k (jetPt (K := K) p m e l) = Iso.tr k (jetPt (K := K) p m e' l) := by
  refine WittVector.ext fun n => ?_
  rw [tr_coeff_eq, tr_coeff_eq]
  split_ifs with hn
  · rcases n with _ | n
    · rfl
    · change (if h : n < m then e (⟨n, h⟩ : Fin m) l else 0) =
        (if h : n < m then e' (⟨n, h⟩ : Fin m) l else 0)
      split_ifs with hm
      · exact congrFun (h n (by omega)) l
      · rfl
  · rfl

omit [CharP K p] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem invJet_eq (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (m k : ℕ) :
    invJet (F := F) p f m k = invStep p f m (invJet p f m) k := by
  unfold invJet
  refine seqRec_eq _ (fun e e' k h => ?_) k
  unfold invStep
  have ht : (fun l' => Iso.tr k (jetPt (K := K) p m e l')) =
      fun l' => Iso.tr k (jetPt (K := K) p m e' l') :=
    funext (tr_jetPt_congr p m h)
  rw [ht]

omit [CharP K p] in
theorem rest_mem {S : Type} [CommRing S] [CharP S p] [Algebra K S] (Ψ : Fil S)
    (hΨm : Monotone Ψ.F) (hc : ∀ r : K, algebraMap K S r ∈ Ψ.F 0) (κ α β g : ℕ)
    (P : MvPolynomial (Fin s) (WittVector p K)) (hP : P.totalDegree ≤ g)
    (b : Fin s → WittVector p S)
    (j : ℕ) (hb0 : ∀ l, (b l).coeff 0 ∈ Ψ.F κ)
    (hb : ∀ l n, 1 ≤ n → n ≤ j → (b l).coeff n ∈ Ψ.F ((α * n - β : ℤ) * (p : ℤ) ^ n))
    (hbz : ∀ l n, j < n → (b l).coeff n = 0) (μ : ℤ) (h1 : (κ * g : ℤ) ≤ μ)
    (h2 : (κ * g - α + α * (j + 1) : ℤ) ≤ μ) (h3 : (κ * g - 2 * β + α * (j + 1) : ℤ) ≤ μ) :
    (eval₂ (cst p K S) b P).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
  classical
  obtain ⟨⟨Ψ₁, hΨ₁m, hΨ₁⟩, hI₁, hcarry⟩ := wittBall p S Ψ α (j + 1) hΨm
  obtain ⟨⟨Ψ₀, hΨ₀m, hΨ₀⟩, hI₀, -⟩ := wittBall p S Ψ 0 (j + 1) hΨm
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have toΨ₁ : ∀ (γ : ℤ) w, ComponentsInFiltration Ψ γ (j + 1) w → w ∈ Ψ₁.F γ := fun γ w h => (hΨ₁ γ w).2 (hI₁ γ w h).1
  have toΨ₀ : ∀ (γ : ℤ) w, ComponentsInFiltration Ψ γ (j + 1) w → w ∈ Ψ₀.F γ := fun γ w h => (hΨ₀ γ w).2 (hI₀ γ w h).1
  have shift : ∀ (γ : ℤ) w, ComponentsInFiltration Ψ γ (j + 1) w → w.coeff 0 = 0 → w ∈ Ψ₁.F (γ - α) :=
    fun γ w h h0 => (hΨ₁ _ w).2 ((hI₁ γ w h).2 h0)
  have ofΨ₀ : ∀ (γ : ℤ) w, w ∈ Ψ₀.F γ → ComponentsInFiltration Ψ γ (j + 1) w := fun γ w h k hk => by
    simpa using (hΨ₀ γ w).1 h k hk
  have teichI : ∀ (γ : ℤ) (t : S), t ∈ Ψ.F γ → ComponentsInFiltration Ψ γ (j + 1) (WittVector.teichmuller p t) := by
    intro γ t ht k _
    rcases k with _ | k
    · simpa using ht
    · simp
  have hcst : ∀ r : WittVector p K, ComponentsInFiltration Ψ 0 (j + 1) (cst p K S r) := by
    intro r k _
    rw [zero_mul, cst, WittVector.map_coeff]
    exact hc _
  set c := cst p K S with hc_def
  have hc₁ : ∀ r, c r ∈ Ψ₁.F 0 := fun r => toΨ₁ 0 _ (hcst r)
  have hc₀ : ∀ r, c r ∈ Ψ₀.F 0 := fun r => toΨ₀ 0 _ (hcst r)
  obtain ⟨a, ha⟩ : ∃ a : Fin s → WittVector p S,
      ∀ o, a o = WittVector.teichmuller p ((b o).coeff 0) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Fin s → WittVector p S, ∀ o,
      h o = WittVector.mk p fun k => if k = 0 then 0 else (b o).coeff k := ⟨_, fun _ => rfl⟩
  have hTah : ∀ o, b o = a o + h o := by
    intro o
    refine WittVector.ext fun k => ?_
    rw [WittVector.coeff_add_of_disjoint k (a o) (h o) ?_]
    · rcases k with _ | k
      · simp [ha, hh]
      · simp [ha, hh]
    · intro n
      rcases n with _ | n
      · right; simp [hh]
      · left; simp [ha]
  have ha₁ : ∀ o, a o ∈ Ψ₁.F ((κ : ℕ) : ℤ) := fun o => by
    rw [ha]; exact toΨ₁ _ _ (teichI _ _ (hb0 o))
  have ha₀ : ∀ o, a o ∈ Ψ₀.F ((κ : ℕ) : ℤ) := fun o => by
    rw [ha]; exact toΨ₀ _ _ (teichI _ _ (hb0 o))
  have hh₁ : ∀ o, h o ∈ Ψ₁.F (-((β : ℕ) : ℤ)) := by
    intro o
    refine (hΨ₁ _ _).2 fun k _ => ?_
    rw [hh]
    simp only [WittVector.coeff_mk]
    split_ifs with hk0
    · exact zero_mem _
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      by_cases hnj : n + 1 ≤ j
      · convert hb o (n + 1) (by omega) hnj using 2
        push_cast; ring
      · rw [hbz o (n + 1) (by omega)]
        exact zero_mem _
  obtain ⟨hPa, hrem⟩ := taylorBound (WittVector p K) (WittVector p S) (Fin s) c Ψ₁ κ β g a h P
    hΨ₁m hc₁ (fun o => ⟨ha₁ o, hh₁ o⟩) hP
  have hev₀ : ∀ Q : MvPolynomial (Fin s) (WittVector p K), Q.totalDegree ≤ g →
      eval₂ c a Q ∈ Ψ₀.F ((κ * g : ℕ) : ℤ) := fun Q hQ =>
    (taylorBound (WittVector p K) (WittVector p S) (Fin s) c Ψ₀ κ 0 g a 0 Q
      hΨ₀m hc₀ (fun o => ⟨ha₀ o, by simp⟩) hQ).1
  obtain ⟨tt, htt⟩ : ∃ tt : Fin s → WittVector p S, ∀ o,
      tt o = WittVector.teichmuller p ((eval₂ c a (pderiv o P)).coeff 0) := ⟨_, fun _ => rfl⟩
  have hPo : ∀ o, (pderiv o P).totalDegree ≤ g := fun o => (totalDegree_pderiv_le o P).trans hP
  have htt0 : ∀ o, ComponentsInFiltration Ψ ((κ * g : ℕ) : ℤ) (j + 1) (tt o) := fun o => by
    rw [htt]; exact teichI _ _ (by simpa using ofΨ₀ _ _ (hev₀ _ (hPo o)) 0 (Nat.zero_le _))
  have hd : ∀ o, eval₂ c a (pderiv o P) - tt o ∈ Ψ₁.F (((κ * g : ℕ) : ℤ) - α) := by
    intro o
    refine shift _ _ (ofΨ₀ _ _ (sub_mem (hev₀ _ (hPo o)) (toΨ₀ _ _ (htt0 o)))) ?_
    change WittVector.constantCoeff (p := p) (eval₂ c a (pderiv o P) - tt o) = 0
    rw [map_sub, htt]
    exact sub_eq_zero.2 rfl
  obtain ⟨piece, hp1, hp2, hp3, hp4⟩ : ∃ piece : Bool × Option (Fin s) → WittVector p S,
      piece (false, none) = eval₂ c a P ∧
      piece (true, none) = eval₂ c (a + h) P - eval₂ c a P - ∑ o, eval₂ c a (pderiv o P) * h o ∧
      (∀ o, piece (false, some o) = tt o * h o) ∧
      (∀ o, piece (true, some o) = (eval₂ c a (pderiv o P) - tt o) * h o) :=
    ⟨fun x => Option.elim x.2
      (cond x.1 (eval₂ c (a + h) P - eval₂ c a P - ∑ o, eval₂ c a (pderiv o P) * h o)
        (eval₂ c a P))
      (fun o => cond x.1 ((eval₂ c a (pderiv o P) - tt o) * h o) (tt o * h o)),
      rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hsum : eval₂ c (a + h) P = ∑ x, piece x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option (fun oo => piece (true, oo)),
      Fintype.sum_option (fun oo => piece (false, oo)), hp1, hp2]
    simp only [hp3, hp4]
    have e1 : ∑ o, eval₂ c a (pderiv o P) * h o =
        ∑ o, tt o * h o + ∑ o, (eval₂ c a (pderiv o P) - tt o) * h o := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => by ring
    linear_combination e1
  have hκg : (((κ * g : ℕ) : ℤ)) = (κ * g : ℤ) := by push_cast; ring
  have hβ0 : (0 : ℤ) ≤ β := Int.natCast_nonneg β
  have hα0 : (0 : ℤ) ≤ α := Int.natCast_nonneg α
  have hball : ∀ x ∈ (Finset.univ : Finset (Bool × Option (Fin s))),
      InBall p Ψ α ((κ * g : ℕ) : ℤ) (j + 1) (piece x) := by
    rintro ⟨_ | _, _ | o⟩ _
    · rw [hp1]; exact (hΨ₁ _ _).1 hPa
    · rw [hp3]
      exact (hΨ₁ _ _).1 (hΨ₁m (by linarith) (Ψ₁.mul (toΨ₁ _ _ (htt0 o)) (hh₁ o)))
    · rw [hp2]; exact (hΨ₁ _ _).1 (hΨ₁m (by linarith) hrem)
    · rw [hp4]; exact (hΨ₁ _ _).1 (hΨ₁m (by linarith) (Ψ₁.mul (hd o) (hh₁ o)))
  have hcar := hcarry ((κ * g : ℕ) : ℤ) _ Finset.univ piece hball (j + 1) (by omega) le_rfl
  have lev : ∀ (γ : ℤ) w, w ∈ Ψ₁.F γ → γ + α * ((j + 1 : ℕ) : ℤ) ≤ μ →
      w.coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
    intro γ w hw hγ
    exact hΨm (mul_le_mul_of_nonneg_right hγ (pow_nonneg hp _)) ((hΨ₁ γ w).1 hw (j + 1) le_rfl)
  have hcoef : ∀ x, (piece x).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) := by
    rintro ⟨_ | _, _ | o⟩
    · rw [hp1]
      have h0 := ofΨ₀ _ _ (hev₀ P hP) (j + 1) le_rfl
      exact hΨm (mul_le_mul_of_nonneg_right (by rw [hκg]; exact h1) (pow_nonneg hp _)) h0
    · rw [hp3, htt, WittJetsTheory.teich_mul_coeff, hh]
      simp [hbz o (j + 1) (by omega)]
    · rw [hp2]; exact lev _ _ hrem (by push_cast at h3 ⊢; linarith)
    · rw [hp4]; exact lev _ _ (Ψ₁.mul (hd o) (hh₁ o)) (by push_cast at h2 ⊢; linarith)
  have hle : (((κ * g : ℕ) : ℤ) - α + α * ((j + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (j + 1) ≤
      μ * (p : ℤ) ^ (j + 1) :=
    mul_le_mul_of_nonneg_right (by push_cast at h2 ⊢; linarith) (pow_nonneg hp _)
  have hsumc : (∑ x, piece x).coeff (j + 1) - ∑ x, (piece x).coeff (j + 1) +
      ∑ x, (piece x).coeff (j + 1) ∈ Ψ.F (μ * (p : ℤ) ^ (j + 1)) :=
    add_mem (hΨm hle hcar) (sum_mem fun x _ => hcoef x)
  rw [sub_add_cancel] at hsumc
  rw [show b = a + h from funext hTah, hsum]
  exact hsumc

omit [CharP K p] [IsScalarTower K (MvPolynomial (Fin s) K) F] in
theorem invJet_mem (f : Fin s → MvPolynomial (Fin s) (WittVector p K)) (g : ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ g) (m : ℕ) [CharP (JetPolynomial₂ F s m) p] (Ψ : Fil (JetPolynomial₂ F s m))
    (hΨm : Monotone Ψ.F) (hc : ∀ r : K, algebraMap K (JetPolynomial₂ F s m) r ∈ Ψ.F 0) (κ α β τ : ℕ)
    (h0 : ∀ l, C (algebraMap _ F (X l : MvPolynomial (Fin s) K)) ∈ Ψ.F κ)
    (hM : ∀ k i l, C (invCoeff p f k i l) ∈ Ψ.F (τ * (p : ℤ) ^ (k + 1)))
    (hY : ∀ k l, k < m → yVar m k l ∈ Ψ.F ((α * (k + 1) - β - τ : ℤ) * (p : ℤ) ^ (k + 1)))
    (hα : κ * g + β + τ ≤ α) (hβ : κ * g + τ ≤ β) :
    ∀ k < m, ∀ i, invJet p f m k i ∈ Ψ.F ((α * (k + 1) - β : ℤ) * (p : ℤ) ^ (k + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk i
  have hαZ : (κ * g + β + τ : ℤ) ≤ α := by exact_mod_cast hα
  have hβZ : (κ * g + τ : ℤ) ≤ β := by exact_mod_cast hβ
  have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hα0 : (0 : ℤ) ≤ α := Int.natCast_nonneg α
  rw [invJet_eq, invStep]
  have hsplit : ((α * (k + 1) - β : ℤ)) * (p : ℤ) ^ (k + 1) =
      (τ : ℤ) * (p : ℤ) ^ (k + 1) + (α * (k + 1) - β - τ : ℤ) * (p : ℤ) ^ (k + 1) := by ring
  rw [hsplit]
  refine sum_mem fun l _ => Ψ.mul (hM k i l) (sub_mem (hY k l hk) ?_)
  refine rest_mem p Ψ hΨm hc κ α β g (f l) (hf l) _ k ?_ ?_ ?_ _ ?_ ?_ ?_
  · intro l'
    rw [tr_coeff_eq, ite_eq_left_of_eq_true _ _ (eq_true (Nat.zero_le k))]
    exact h0 l'
  · intro l' n hn1 hnk
    rw [tr_coeff_eq, ite_eq_left_of_eq_true _ _ (eq_true hnk)]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hn'm : n' < m := by omega
    have e : (jetPt (K := K) p m (invJet (F := F) p f m) l').coeff (n' + 1) =
        invJet (F := F) p f m n' l' := by
      change (if h : n' < m then invJet p f m ((⟨n', h⟩ : Fin m) : ℕ) l' else 0) = _
      simp only [hn'm, dite_true]
    rw [e]
    convert ih n' (by omega) hn'm l' using 2
    push_cast
    ring
  · intro l' n hn
    rw [tr_coeff_eq, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  · nlinarith
  · linarith
  · linarith

end Jets

section Universal

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] {s : ℕ}

omit [CharP K p] in
theorem coeff_zero_wittEval {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) :
    (wittEval p K x P).coeff 0 =
      aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) := by
  change WittVector.constantCoeff (p := p) (eval₂ (WittVector.map (algebraMap K A)) x P) = _
  rw [eval₂_comp_left, aeval_def, eval₂_map]
  congr 1

omit [CharP K p] in
theorem map_wittEval {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (ψ : A →ₐ[K] B) (x : σ → WittVector p A) (P : MvPolynomial σ (WittVector p K)) :
    WittVector.map (ψ : A →+* B) (wittEval p K x P) =
      wittEval p K (fun l => WittVector.map (ψ : A →+* B) (x l)) P := by
  change WittVector.map _ (eval₂ _ x P) = eval₂ _ _ P
  rw [eval₂_comp_left]
  congr 1
  refine RingHom.ext fun r => WittVector.ext fun n => ?_
  simp [WittVector.map_coeff]

theorem frobenius_inverse {L : Type} [Field L] [CharP L p] (n : ℕ) (d : L) (hd : d ≠ 0)
    (A J : Matrix (Fin s) (Fin s) L) (hAJ : A * J = d • 1) (z : Fin s → L) (i : Fin s) :
    ∑ l, (d⁻¹ * A i l) ^ p ^ n * ∑ l', J l l' ^ p ^ n * z l' = z i := by
  classical
  have key : ∀ l', ∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n = if i = l' then 1 else 0 := by
    intro l'
    have e1 : ∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n =
        (∑ l, d⁻¹ * A i l * J l l') ^ p ^ n := by
      rw [sum_pow_char_pow]
      exact Finset.sum_congr rfl fun l _ => (mul_pow _ _ _).symm
    have e2 : ∑ l, d⁻¹ * A i l * J l l' = d⁻¹ * (A * J) i l' := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e1, e2, hAJ, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · rw [mul_one, inv_mul_cancel₀ hd, one_pow]
    · rw [mul_zero, mul_zero, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  calc ∑ l, (d⁻¹ * A i l) ^ p ^ n * ∑ l', J l l' ^ p ^ n * z l'
      = ∑ l', (∑ l, (d⁻¹ * A i l) ^ p ^ n * J l l' ^ p ^ n) * z l' := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = z i := by simp [key]

theorem invJet_universal (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    {F : Type} [Field F] [Algebra (MvPolynomial (Fin s) K) F] [Algebra K F]
    [IsScalarTower K (MvPolynomial (Fin s) K) F]
    {L : Type} [Field L] [Algebra K L] (φF : F →+* L) (x : Fin s → WittVector p L)
    (hφF : ∀ a : MvPolynomial (Fin s) K, φF (algebraMap _ F a) = aeval (fun l => (x l).coeff 0) a)
    (hΔ : aeval (fun l => (x l).coeff 0) (levelZeroJacobian₂ p f).det ≠ 0) (m : ℕ) :
    ∀ k < m, ∀ i, eval₂ φF (fun v : Fin s × Fin m => (wittEval p K x (f v.1)).coeff (v.2 + 1))
      (invJet (F := F) p f m k i) = (x i).coeff (k + 1) := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  set y : Fin s × Fin m → L := fun v => (wittEval p K x (f v.1)).coeff (v.2 + 1) with hy
  set φ : JetPolynomial₂ F s m →+* L := eval₂Hom φF y with hφ
  have hφe : ∀ Q, eval₂ φF y Q = φ Q := fun Q => rfl
  have hφC : ∀ r, φ (C r) = φF r := fun r => eval₂_C _ _ _
  have hφX : ∀ v, φ (X v) = y v := fun v => eval₂_X _ _ _
  have hφK : ∀ r : K, φF (algebraMap K F r) = algebraMap K L r := by
    intro r
    rw [IsScalarTower.algebraMap_apply K (MvPolynomial (Fin s) K) F, hφF,
      MvPolynomial.algebraMap_eq, aeval_C]
  have hmap : ∀ w : WittVector p K, WittVector.map φ (cst p K (JetPolynomial₂ F s m) w) = cst p K L w := by
    intro w
    refine WittVector.ext fun n => ?_
    rw [cst, cst, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      MvPolynomial.algebraMap_apply, hφC, hφK]
  set ψ0 : MvPolynomial (Fin s) K →+* L := (aeval fun l => (x l).coeff 0).toRingHom with hψ0
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk i
  rw [hφe]
  have hagree : ∀ l', Iso.tr k (x l') =
      WittVector.map φ (Iso.tr k (jetPt (K := K) p m (invJet (F := F) p f m) l')) := by
    intro l'
    refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff, tr_coeff_eq, tr_coeff_eq]
    split_ifs with hn
    · rcases n with _ | n
      · change (x l').coeff 0 = φ (C (algebraMap _ F (X l' : MvPolynomial (Fin s) K)))
        rw [hφC, hφF, aeval_X]
      · have hnm : n < m := by omega
        change (x l').coeff (n + 1) = φ (if h : n < m then invJet (F := F) p f m n l' else 0)
        simp only [hnm, ↓reduceDIte]
        rw [← hφe, ih n (by omega) hnm l']
    · rw [map_zero]
  have hL := topCoeffLinearOf p taylorBound (WittVector p K) L (Fin s) (cst p K L) x
  have hrest : ∀ l, φ ((eval₂ (cst p K (JetPolynomial₂ F s m))
      (fun l' => Iso.tr k (jetPt (K := K) p m (invJet (F := F) p f m) l')) (f l)).coeff (k + 1)) =
      (eval₂ (cst p K L) (fun l' => Iso.tr k (x l')) (f l)).coeff (k + 1) := by
    intro l
    rw [← WittVector.map_coeff, eval₂_comp_left]
    congr 2
    · exact RingHom.ext hmap
    · funext l'
      exact (hagree l').symm
  have hJ : ∀ l l', (eval₂ (cst p K L) x (pderiv l' (f l))).coeff 0 = ψ0 (levelZeroJacobian₂ p f l l') :=
    fun l l' => coeff_zero_wittEval p x _
  have hyl : ∀ l, y (l, ⟨k, hk⟩) -
      (eval₂ (cst p K L) (fun l' => Iso.tr k (x l')) (f l)).coeff (k + 1) =
      ∑ l', ψ0 (levelZeroJacobian₂ p f l l') ^ p ^ (k + 1) * (x l').coeff (k + 1) := by
    intro l
    have h := hL (f l) k
    simp only [hJ] at h
    change (eval₂ (cst p K L) x (f l)).coeff (k + 1) - _ = _
    rw [h]
    ring
  have hAJ : ((levelZeroJacobian₂ p f).adjugate.map ψ0) * ((levelZeroJacobian₂ p f).map ψ0) = ψ0 (levelZeroJacobian₂ p f).det • 1 := by
    have h := congrArg (RingHom.mapMatrix ψ0) (Matrix.adjugate_mul (levelZeroJacobian₂ p f))
    rw [map_mul] at h
    refine h.trans ?_
    ext a b
    by_cases hab : a = b <;> simp [hab]
  rw [invJet_eq, invStep, map_sum]
  have hterm : ∀ l, φ (C (invCoeff p f k i l) * (yVar m k l -
      (eval₂ (cst p K (JetPolynomial₂ F s m))
        (fun l' => Iso.tr k (jetPt (K := K) p m (invJet (F := F) p f m) l'))
        (f l)).coeff (k + 1))) =
      ((ψ0 (levelZeroJacobian₂ p f).det)⁻¹ * ((levelZeroJacobian₂ p f).adjugate.map ψ0) i l) ^ p ^ (k + 1) *
        ∑ l', ((levelZeroJacobian₂ p f).map ψ0) l l' ^ p ^ (k + 1) * (x l').coeff (k + 1) := by
    intro l
    rw [map_mul, map_sub, hrest, hφC, yVar]
    simp only [hk, ↓reduceDIte]
    rw [hφX, hyl, invCoeff, map_pow, map_mul, map_inv₀, hφF, hφF]
    rfl
  simp only [hterm]
  exact frobenius_inverse p (k + 1) _ hΔ _ _ hAJ _ i

def genPt (s : ℕ) : Fin s → WittVector p (MvPolynomial (Fin s × ℕ) K) :=
  fun l => WittVector.mk p fun n => X (l, n)

theorem invJet_generic (f : Fin s → MvPolynomial (Fin s) (WittVector p K))
    (hΔ : (levelZeroJacobian₂ p f).det ≠ 0) (m : ℕ) (k : ℕ) (hk : k < m) (i : Fin s) :
    letI U := MvPolynomial (Fin s × ℕ) K
    letI F := FractionRing (MvPolynomial (Fin s) K)
    letI L := FractionRing U
    letI ι₀ : MvPolynomial (Fin s) K →+* L :=
      (algebraMap U L).comp (rename fun l : Fin s => (l, 0)).toRingHom
    ∃ hι : Function.Injective ι₀,
      eval₂ (IsFractionRing.lift hι) (fun v : Fin s × Fin m =>
          algebraMap U L ((wittEval p K (genPt p s) (f v.1)).coeff (v.2 + 1)))
        (invJet (F := F) p f m k i) = algebraMap U L (X (i, k + 1)) := by
  classical
  have hren : Function.Injective (rename fun l : Fin s => ((l, 0) : Fin s × ℕ) :
      MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin s × ℕ) K) :=
    rename_injective _ fun a b h => by simpa using congrArg Prod.fst h
  have hι : Function.Injective ((algebraMap (MvPolynomial (Fin s × ℕ) K)
      (FractionRing (MvPolynomial (Fin s × ℕ) K))).comp
      (rename fun l : Fin s => ((l, 0) : Fin s × ℕ)).toRingHom) :=
    (IsFractionRing.injective _ _).comp hren
  refine ⟨hι, ?_⟩
  set U := MvPolynomial (Fin s × ℕ) K
  set L := FractionRing U
  let xL : Fin s → WittVector p L := fun l => WittVector.map (algebraMap U L) (genPt p s l)
  have hx0 : ∀ l, (xL l).coeff 0 = algebraMap U L (X (l, 0)) := fun l => by
    simp [xL, genPt, WittVector.map_coeff]
  have hev : ∀ a : MvPolynomial (Fin s) K, aeval (fun l => (xL l).coeff 0) a =
      algebraMap U L (rename (fun l : Fin s => ((l, 0) : Fin s × ℕ)) a) := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C r => rw [aeval_C, rename_C, IsScalarTower.algebraMap_apply K U L]; rfl
    | add a b ha hb => simp [ha, hb]
    | mul_X a l ha =>
      simp only [map_mul, aeval_X, rename_X]
      rw [ha, hx0]
  have hφF : ∀ a : MvPolynomial (Fin s) K,
      IsFractionRing.lift hι (algebraMap _ (FractionRing (MvPolynomial (Fin s) K)) a) =
      aeval (fun l => (xL l).coeff 0) a := by
    intro a
    rw [IsFractionRing.lift_algebraMap, hev]
    rfl
  have hΔ' : aeval (fun l => (xL l).coeff 0) (levelZeroJacobian₂ p f).det ≠ 0 := by
    rw [← hφF]
    exact fun h => hΔ ((injective_iff_map_eq_zero
      (algebraMap _ (FractionRing (MvPolynomial (Fin s) K)))).1
      (IsFractionRing.injective _ _) _ ((map_eq_zero _).1 h))
  have hy : (fun v : Fin s × Fin m =>
      algebraMap U L ((wittEval p K (genPt p s) (f v.1)).coeff (v.2 + 1)))
      = fun v => (wittEval p K xL (f v.1)).coeff (v.2 + 1) := by
    funext v
    change _ = (wittEval p K (fun l => WittVector.map ((IsScalarTower.toAlgHom K U L : U →ₐ[K] L) :
      U →+* L) (genPt p s l)) (f v.1)).coeff _
    rw [← map_wittEval, WittVector.map_coeff]
    rfl
  rw [hy, invJet_universal p f _ xL hφF hΔ' m k hk i]
  change (WittVector.map (algebraMap U L) (genPt p s i)).coeff (k + 1) = _
  rw [WittVector.map_coeff]
  rfl

end Universal

end AbcNumberFields.V.Four.InverseJetsAux
