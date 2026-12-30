module
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.Statements

@[expose] public section

noncomputable section

namespace AbcNumberFields.SharpDiscriminant.Aux

namespace HenselBall

open MvPolynomial WittJetsTheory

section Recursion

def seqRec {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S) (j : ℕ) : S :=
  step (fun k => if _h : k < j then seqRec step k else 0) j
termination_by j

theorem seqRec_eq {S : Type} [Zero S] (step : (ℕ → S) → ℕ → S)
    (hstep : ∀ e e' j, (∀ k < j, e k = e' k) → step e j = step e' j) (j : ℕ) :
    seqRec step j = step (seqRec step) j := by
  rw [seqRec]
  exact hstep _ _ _ fun k hk => by simp [hk]

end Recursion

section Degree

variable {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem deg_pow_mem (Φ : Deg K R s H) {x : R} {a : ℕ} (hx : x ∈ Φ.F a) (n : ℕ) :
    x ^ n ∈ Φ.F (n * a) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact Φ.mul ih hx

theorem deg_eval₂_mem (Φ : Deg K R s H) {Λ σ : Type} [CommRing Λ] (c : Λ →+* R)
    (hc : ∀ r, c r ∈ Φ.F 0) (x : σ → R) (hx : ∀ v, x v ∈ Φ.F 1) {Q : MvPolynomial σ Λ} {d : ℕ}
    (hQ : Q.totalDegree ≤ d) : eval₂ c x Q ∈ Φ.F d := by
  classical
  rw [eval₂_eq]
  refine Submodule.sum_mem _ fun b hb => ?_
  have hprod : ∀ t : Finset σ, ∏ v ∈ t, x v ^ b v ∈ Φ.F (∑ v ∈ t, b v) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using Φ.one
    | insert v t hv ih =>
      rw [Finset.prod_insert hv, Finset.sum_insert hv]
      simpa using Φ.mul (deg_pow_mem Φ (hx v) (b v)) ih
  have hle : ∑ v ∈ b.support, b v ≤ d := (le_totalDegree hb).trans hQ
  exact Φ.mono hle (by simpa using Φ.mul (hc (Q.coeff b)) (hprod b.support))

theorem totalDegree_pderiv_le {σ Λ : Type} [CommRing Λ] (i : σ) (Q : MvPolynomial σ Λ) :
    (pderiv i Q).totalDegree ≤ Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hb))
  have e := tsub_add_cancel_of_le (tsub_le_self : b - Finsupp.single i 1 ≤ b)
  conv_rhs => rw [← e]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_left _ _

end Degree

section Basic

theorem coeff_zero_evalWitt_eq_evalLevelZero (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {R : Type} [CommRing R]
    [Algebra K R] {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A)
    (b : σ → WittVector p A) (x : σ → R) (hb : ∀ v, (b v).coeff 0 = f (x v))
    (Q : MvPolynomial σ (WittVector p K)) : (evW p K b Q).coeff 0 = f (ev0 p K x Q) := by
  change WittVector.constantCoeff (eval₂ (cst p K A) b Q) = f.toRingHom (eval₂ _ x Q)
  rw [eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext r
    show (WittVector.map (algebraMap K A) r).coeff 0 = f (algebraMap K R (r.coeff 0))
    rw [WittVector.map_coeff, AlgHom.commutes]
  · funext v
    exact hb v

theorem tr_coeff_eq {p : ℕ} {S : Type} [CommRing S] (j n : ℕ) (a : WittVector p S) :
    (Iso.tr j a).coeff n = if n ≤ j then a.coeff n else 0 := rfl

end Basic

section Witt

variable (p : ℕ) {K : Type} [Field K] {R : Type} [CommRing R] [Algebra K R]

variable {s : ℕ}

def jetPoint (y : R) (ξ : Fin s → R) (m : ℕ) (e : ℕ → JetPolynomial₂ R s m) (o : Option (Fin s)) :
    WittVector p (JetPolynomial₂ R s m) :=
  o.elim (vec p (C y) fun k : Fin m => e k) fun i => vec p (C (ξ i)) fun k => X (i, k)

theorem jetPoint_coeff_zero (y : R) (ξ : Fin s → R) (m : ℕ) (e : ℕ → JetPolynomial₂ R s m) (o : Option (Fin s)) :
    (jetPoint p y ξ m e o).coeff 0 = C (o.elim y ξ) := by
  rcases o with _ | i <;> rfl

theorem jetPoint_none_coeff_succ (y : R) (ξ : Fin s → R) {m : ℕ} (e : ℕ → JetPolynomial₂ R s m) {n : ℕ}
    (hn : n < m) : (jetPoint p y ξ m e none).coeff (n + 1) = e n := by
  show (if h : n < m then e (⟨n, h⟩ : Fin m) else 0) = e n
  simp [hn]

theorem jetPoint_some_coeff_succ (y : R) (ξ : Fin s → R) {m : ℕ} (e : ℕ → JetPolynomial₂ R s m) (i : Fin s)
    {n : ℕ} (hn : n < m) : (jetPoint p y ξ m e (some i)).coeff (n + 1) = X (i, ⟨n, hn⟩) := by
  show (if h : n < m then (X (i, ⟨n, h⟩) : JetPolynomial₂ R s m) else 0) = _
  simp [hn]

theorem tr_jetPoint_congr (y : R) (ξ : Fin s → R) {m : ℕ} {e e' : ℕ → JetPolynomial₂ R s m} {j : ℕ}
    (h : ∀ k < j, e k = e' k) (o : Option (Fin s)) :
    Iso.tr j (jetPoint p y ξ m e o) = Iso.tr j (jetPoint p y ξ m e' o) := by
  rcases o with _ | i
  · refine WittVector.ext fun n => ?_
    rw [tr_coeff_eq, tr_coeff_eq]
    split_ifs with hn
    · rcases n with _ | n
      · rfl
      · show (if h : n < m then e (⟨n, h⟩ : Fin m) else 0) =
          (if h : n < m then e' (⟨n, h⟩ : Fin m) else 0)
        split_ifs with hm
        · exact h n (by omega)
        · rfl
    · rfl
  · rfl

variable [Fact p.Prime] {H g : ℕ} {Φ : Deg K R s H} {y : R} {ξ : Fin s → R}

def henselStep (E : Edge p K Φ g y ξ) (m : ℕ) (e : ℕ → JetPolynomial₂ R s m) (j : ℕ) : JetPolynomial₂ R s m :=
  -C (E.u ^ p ^ (j + 1)) *
    (∑ i, C (ev0 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) ^ p ^ (j + 1)) *
        (jetPoint p y ξ m e (some i)).coeff (j + 1) +
      (evW p K (fun o => Iso.tr j (jetPoint p y ξ m e o)) E.P).coeff (j + 1))

def henselJet (E : Edge p K Φ g y ξ) (m : ℕ) : ℕ → JetPolynomial₂ R s m :=
  seqRec (henselStep p E m)

theorem henselStep_congr (E : Edge p K Φ g y ξ) (m : ℕ) (e e' : ℕ → JetPolynomial₂ R s m) (j : ℕ)
    (h : ∀ k < j, e k = e' k) : henselStep p E m e j = henselStep p E m e' j := by
  unfold henselStep
  have ht : (fun o => Iso.tr j (jetPoint p y ξ m e o)) = fun o => Iso.tr j (jetPoint p y ξ m e' o) :=
    funext (tr_jetPoint_congr p y ξ h)
  rw [ht]
  rfl

theorem henselJet_eq (E : Edge p K Φ g y ξ) (m j : ℕ) :
    henselJet p E m j = henselStep p E m (henselJet p E m) j :=
  seqRec_eq _ (henselStep_congr p E m) j

theorem rest_mem (hW : WittBall p) (hT : TaylorBound) [CharP R p] (E : Edge p K Φ g y ξ)
    {α : ℕ} (hα : 8 * g ≤ α) (hg : 0 < g) {m : ℕ} (Ψ : Fil (JetPolynomial₂ R s m)) (hΨm : Monotone Ψ.F)
    (hC : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (hX : ∀ v : Fin s × Fin m, X v ∈
      Ψ.F ((α * ((v.2 : ℕ) + 1) - exchangeRadius g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (e : ℕ → JetPolynomial₂ R s m) {j : ℕ} (hj : j < m)
    (he : ∀ k < j, e k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (evW p K (fun o => Iso.tr j (jetPoint p y ξ m e o)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  obtain ⟨⟨Ψ₁, hΨ₁m, hΨ₁⟩, hI₁, hcarry⟩ := hW (JetPolynomial₂ R s m) Ψ α (j + 1) hΨm
  obtain ⟨⟨Ψ₀, hΨ₀m, hΨ₀⟩, hI₀, -⟩ := hW (JetPolynomial₂ R s m) Ψ 0 (j + 1) hΨm
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have toΨ₁ : ∀ (γ : ℤ) w, ComponentsInFiltration Ψ γ (j + 1) w → w ∈ Ψ₁.F γ := fun γ w h => (hΨ₁ γ w).2 (hI₁ γ w h).1
  have toΨ₀ : ∀ (γ : ℤ) w, ComponentsInFiltration Ψ γ (j + 1) w → w ∈ Ψ₀.F γ := fun γ w h => (hΨ₀ γ w).2 (hI₀ γ w h).1
  have shift : ∀ (γ : ℤ) w, ComponentsInFiltration Ψ γ (j + 1) w → w.coeff 0 = 0 → w ∈ Ψ₁.F (γ - α) :=
    fun γ w h h0 => (hΨ₁ _ w).2 ((hI₁ γ w h).2 h0)
  have ofΨ₀ : ∀ (γ : ℤ) w, w ∈ Ψ₀.F γ → ComponentsInFiltration Ψ γ (j + 1) w := fun γ w h k hk => by
    simpa using (hΨ₀ γ w).1 h k hk
  have teichI : ∀ (γ : ℤ) (t : JetPolynomial₂ R s m), t ∈ Ψ.F γ →
      ComponentsInFiltration Ψ γ (j + 1) (WittVector.teichmuller p t) := by
    intro γ t ht k _
    rcases k with _ | k
    · simpa using ht
    · simp
  have hcst : ∀ r : WittVector p K, ComponentsInFiltration Ψ 0 (j + 1) (cst p K (JetPolynomial₂ R s m) r) := by
    intro r k _
    rw [zero_mul, cst, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    have hr : algebraMap K R (r.coeff k) ∈ Φ.F 0 := by
      rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
    simpa using hC 0 _ hr
  have hc₁ : ∀ r, cst p K (JetPolynomial₂ R s m) r ∈ Ψ₁.F 0 := fun r => toΨ₁ 0 _ (hcst r)
  have hc₀ : ∀ r, cst p K (JetPolynomial₂ R s m) r ∈ Ψ₀.F 0 := fun r => toΨ₀ 0 _ (hcst r)
  obtain ⟨a, ha⟩ : ∃ a : Option (Fin s) → WittVector p (JetPolynomial₂ R s m),
      ∀ o, a o = WittVector.teichmuller p (C (o.elim y ξ)) := ⟨_, fun _ => rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : Option (Fin s) → WittVector p (JetPolynomial₂ R s m), ∀ o,
      h o = WittVector.mk p fun k => if k = 0 then 0 else (Iso.tr j (jetPoint p y ξ m e o)).coeff k :=
    ⟨_, fun _ => rfl⟩
  have hTah : ∀ o, Iso.tr j (jetPoint p y ξ m e o) = a o + h o := by
    intro o
    refine WittVector.ext fun k => ?_
    rw [WittVector.coeff_add_of_disjoint k (a o) (h o) ?_]
    · rcases k with _ | k
      · simp [ha, hh, tr_coeff_eq, jetPoint_coeff_zero]
      · simp [ha, hh]
    · intro n
      rcases n with _ | n
      · right; simp [hh]
      · left; simp [ha]
  have hC1 : ∀ o : Option (Fin s), C (o.elim y ξ) ∈ Ψ.F ((1 : ℕ) : ℤ) := by
    rintro (_ | i)
    · exact hC 1 y E.mem.1
    · exact hC 1 (ξ i) (E.mem.2.1 i)
  have ha₁ : ∀ o, a o ∈ Ψ₁.F ((1 : ℕ) : ℤ) := fun o => by
    rw [ha]; exact toΨ₁ _ _ (teichI _ _ (hC1 o))
  have ha₀ : ∀ o, a o ∈ Ψ₀.F ((1 : ℕ) : ℤ) := fun o => by
    rw [ha]; exact toΨ₀ _ _ (teichI _ _ (hC1 o))
  have hX3 : ∀ (i : Fin s) (n : ℕ) (hn : n < m), (X (i, ⟨n, hn⟩) : JetPolynomial₂ R s m) ∈
      Ψ.F ((α * (n + 1) - 3 * g : ℤ) * (p : ℤ) ^ (n + 1)) := by
    intro i n hn
    have hx := hX (i, ⟨n, hn⟩)
    dsimp only at hx
    refine hΨm (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)) hx
    have : (3 * g : ℤ) ≤ (exchangeRadius g E.i₀ i : ℤ) := by
      unfold exchangeRadius; split_ifs <;> push_cast <;> omega
    linarith
  have hh₁ : ∀ o, h o ∈ Ψ₁.F (-((3 * g : ℕ) : ℤ)) := by
    intro o
    refine (hΨ₁ _ _).2 fun k _ => ?_
    rw [hh]
    simp only [WittVector.coeff_mk]
    split_ifs with hk0
    · exact zero_mem _
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
      rw [tr_coeff_eq]
      split_ifs with hnj
      · have hnm : n < m := by omega
        rcases o with _ | i
        · rw [jetPoint_none_coeff_succ p y ξ e hnm]
          convert he n (by omega) using 2
          push_cast; ring
        · rw [jetPoint_some_coeff_succ p y ξ e i hnm]
          convert hX3 i n hnm using 2
          push_cast; ring
      · exact zero_mem _
  set c := cst p K (JetPolynomial₂ R s m) with hc_def
  have hαZ : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  have hgZ : (1 : ℤ) ≤ g := by exact_mod_cast hg
  have hg1 : ((g - 1 : ℕ) : ℤ) = g - 1 := by omega
  have h1g : ((1 * (g - 1) : ℕ) : ℤ) = g - 1 := by omega
  have h3g : ((3 * g : ℕ) : ℤ) = 3 * g := by push_cast; ring
  have hdeg : E.P.totalDegree ≤ g - 1 := by have := E.deg; omega
  obtain ⟨-, hrem⟩ := hT (WittVector p K) (WittVector p (JetPolynomial₂ R s m)) (Option (Fin s)) c Ψ₁ 1 (3 * g)
    (g - 1) a h E.P hΨ₁m hc₁ (fun o => ⟨ha₁ o, hh₁ o⟩) hdeg
  have hev₀ : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g - 1 →
      eval₂ c a Q ∈ Ψ₀.F ((g - 1 : ℕ) : ℤ) := by
    intro Q hQ
    have h1 := (hT (WittVector p K) (WittVector p (JetPolynomial₂ R s m)) (Option (Fin s)) c Ψ₀ 1 0 (g - 1) a 0 Q
      hΨ₀m hc₀ (fun o => ⟨ha₀ o, by simp⟩) hQ).1
    rwa [one_mul] at h1
  have hP0 : (eval₂ c a E.P).coeff 0 = 0 := by
    have h1 := coeff_zero_evalWitt_eq_evalLevelZero p (IsScalarTower.toAlgHom K R (JetPolynomial₂ R s m)) a (fun o => o.elim y ξ)
      (fun o => by rw [ha]; simp [MvPolynomial.algebraMap_eq]) E.P
    rw [E.zero, map_zero] at h1
    exact h1
  have hPa : eval₂ c a E.P ∈ Ψ₁.F (((g - 1 : ℕ) : ℤ) - α) :=
    shift _ _ (ofΨ₀ _ _ (hev₀ E.P hdeg)) hP0
  obtain ⟨tt, htt⟩ : ∃ tt : Option (Fin s) → WittVector p (JetPolynomial₂ R s m), ∀ o,
      tt o = WittVector.teichmuller p ((eval₂ c a (pderiv o E.P)).coeff 0) := ⟨_, fun _ => rfl⟩
  have hPo : ∀ o, (pderiv o E.P).totalDegree ≤ g - 1 := fun o =>
    (totalDegree_pderiv_le o E.P).trans hdeg
  have htt0 : ∀ o, ComponentsInFiltration Ψ ((g - 1 : ℕ) : ℤ) (j + 1) (tt o) := fun o => by
    rw [htt]; exact teichI _ _ (by simpa using ofΨ₀ _ _ (hev₀ _ (hPo o)) 0 (Nat.zero_le _))
  have hd : ∀ o, eval₂ c a (pderiv o E.P) - tt o ∈ Ψ₁.F (((g - 1 : ℕ) : ℤ) - α) := by
    intro o
    refine shift _ _ (ofΨ₀ _ _ (sub_mem (hev₀ _ (hPo o)) (toΨ₀ _ _ (htt0 o)))) ?_
    show WittVector.constantCoeff (p := p) (eval₂ c a (pderiv o E.P) - tt o) = 0
    rw [map_sub, htt]
    exact sub_eq_zero.2 rfl
  obtain ⟨piece, hp1, hp2, hp3, hp4⟩ : ∃ piece : Bool × Option (Option (Fin s)) → WittVector p (JetPolynomial₂ R s m),
      piece (false, none) = eval₂ c a E.P ∧
      piece (true, none) = eval₂ c (a + h) E.P - eval₂ c a E.P - ∑ o, eval₂ c a (pderiv o E.P) * h o ∧
      (∀ o, piece (false, some o) = tt o * h o) ∧
      (∀ o, piece (true, some o) = (eval₂ c a (pderiv o E.P) - tt o) * h o) :=
    ⟨fun x => Option.elim x.2
      (cond x.1 (eval₂ c (a + h) E.P - eval₂ c a E.P - ∑ o, eval₂ c a (pderiv o E.P) * h o)
        (eval₂ c a E.P))
      (fun o => cond x.1 ((eval₂ c a (pderiv o E.P) - tt o) * h o) (tt o * h o)),
      rfl, rfl, fun _ => rfl, fun _ => rfl⟩
  have hsum : eval₂ c (a + h) E.P = ∑ x, piece x := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_option (fun oo => piece (true, oo)),
      Fintype.sum_option (fun oo => piece (false, oo)), hp1, hp2]
    simp only [hp3, hp4]
    have e1 : ∑ o, eval₂ c a (pderiv o E.P) * h o =
        ∑ o, tt o * h o + ∑ o, (eval₂ c a (pderiv o E.P) - tt o) * h o := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun o _ => by ring
    linear_combination e1
  have hball : ∀ x ∈ (Finset.univ : Finset (Bool × Option (Option (Fin s)))),
      InBall p Ψ α (-(2 * g : ℤ)) (j + 1) (piece x) := by
    rintro ⟨_ | _, _ | o⟩ _
    · rw [hp1]; exact (hΨ₁ _ _).1 (hΨ₁m (by linarith) hPa)
    · rw [hp3]
      exact (hΨ₁ _ _).1 (hΨ₁m (by linarith) (Ψ₁.mul (toΨ₁ _ _ (htt0 o)) (hh₁ o)))
    · rw [hp2]; exact (hΨ₁ _ _).1 (hΨ₁m (by linarith) hrem)
    · rw [hp4]; exact (hΨ₁ _ _).1 (hΨ₁m (by linarith) (Ψ₁.mul (hd o) (hh₁ o)))
  have hcar := hcarry (-(2 * g : ℤ)) _ Finset.univ piece hball (j + 1) (by omega) le_rfl
  have lev : ∀ (γ : ℤ) w, w ∈ Ψ₁.F γ → γ ≤ -(4 * g : ℤ) - 1 →
      w.coeff (j + 1) ∈ Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
    intro γ w hw hγ
    refine hΨm (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp _)) ((hΨ₁ γ w).1 hw (j + 1) le_rfl)
    push_cast; linarith
  have hcoef : ∀ x, (piece x).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rintro ⟨_ | _, _ | o⟩
    · rw [hp1]; exact lev _ _ hPa (by linarith)
    · rw [hp3, htt, WittJetsTheory.teich_mul_coeff]
      simp [hh, tr_coeff_eq]
    · rw [hp2]; exact lev _ _ hrem (by linarith)
    · rw [hp4]; exact lev _ _ (Ψ₁.mul (hd o) (hh₁ o)) (by linarith)
  have hle : ((-(2 * g : ℤ)) - α + α * ((j + 1 : ℕ) : ℤ)) * (p : ℤ) ^ (j + 1) ≤
      (α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1) :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith) (pow_nonneg hp _)
  have hsumc : (∑ x, piece x).coeff (j + 1) - ∑ x, (piece x).coeff (j + 1) + ∑ x, (piece x).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 4 * g - 1 : ℤ) * (p : ℤ) ^ (j + 1)) :=
    add_mem (hΨm hle hcar) (sum_mem fun x _ => hcoef x)
  rw [sub_add_cancel] at hsumc
  show (eval₂ c (fun o => Iso.tr j (jetPoint p y ξ m e o)) E.P).coeff (j + 1) ∈ _
  rw [show (fun o => Iso.tr j (jetPoint p y ξ m e o)) = a + h from funext hTah, hsum]
  exact hsumc

theorem cost_henselJet_mem_filtration (hW : WittBall p) (hT : TaylorBound) [CharP R p] (E : Edge p K Φ g y ξ)
    (hg : 0 < g) {α : ℕ} (hα : 8 * g ≤ α) {m : ℕ} (Ψ : Fil (JetPolynomial₂ R s m)) (hΨm : Monotone Ψ.F)
    (hC : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (hX : ∀ v : Fin s × Fin m, X v ∈
      Ψ.F ((α * ((v.2 : ℕ) + 1) - exchangeRadius g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (j : ℕ) (hj : j < m) :
    C (E.M' ^ p ^ (j + 1)) * henselJet p E m j ∈
      Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hp : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have hc0 : ∀ r, ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) r ∈ Φ.F 0 := by
    intro r
    rw [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ Φ.one
  have hpt : ∀ o : Option (Fin s), o.elim y ξ ∈ Φ.F 1 := by
    rintro (_ | i)
    exacts [E.mem.1, E.mem.2.1 i]
  have hdeg : E.P.totalDegree ≤ g - 1 := by have := E.deg; omega
  have hPd : ∀ o, ev0 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P) ∈ Φ.F (g - 1) :=
    fun o => deg_eval₂_mem Φ _ hc0 _ hpt ((totalDegree_pderiv_le o E.P).trans hdeg)
  have hg' : 1 + (g - 1) = g := by omega
  have hM : E.M ∈ Φ.F g := by
    have := Φ.mul E.mem.2.2.1 (hPd (some E.i₀))
    rw [hg'] at this
    exact neg_mem this
  have hMM : E.M * E.M' = 1 := by
    simp only [Edge.M, Edge.M']
    linear_combination
      (E.u' * ev0 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P)) * E.hu + E.hu'
  have he : ∀ k < j, henselJet p E m k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1)) := by
    intro k hk
    have h3 := Ψ.mul (hC _ _ (deg_pow_mem Φ hM (p ^ (k + 1)))) (ih k hk (by omega))
    rw [← mul_assoc, ← map_mul, ← mul_pow, hMM, one_pow, map_one, one_mul] at h3
    refine hΨm (le_of_eq ?_) h3
    push_cast; ring
  have hr := rest_mem p hW hT E hα hg Ψ hΨm hC hX (henselJet p E m) hj he
  have hkey : E.M' ^ p ^ (j + 1) * E.u ^ p ^ (j + 1) = (-E.u') ^ p ^ (j + 1) := by
    rw [← mul_pow]
    congr 1
    simp only [Edge.M']
    linear_combination (-E.u') * E.hu
  rw [henselJet_eq, henselStep, ← mul_assoc, mul_neg, ← map_mul, hkey,
    mul_add (-C ((-E.u') ^ p ^ (j + 1))), Finset.mul_sum]
  refine add_mem (sum_mem fun i _ => ?_) ?_
  · rw [jetPoint_some_coeff_succ p y ξ _ i hj, neg_mul, ← mul_assoc, ← map_mul, ← mul_pow]
    refine neg_mem ?_
    have hx := hX (i, ⟨j, hj⟩)
    dsimp only at hx
    by_cases hi : i = E.i₀
    · have h1 : -E.u' * ev0 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) = -1 := by
        rw [hi, neg_mul, E.hu']
      rw [h1]
      have hr4 : exchangeRadius g E.i₀ i = 4 * g := by simp [exchangeRadius, hi]
      rw [hr4] at hx
      refine hΨm (le_of_eq ?_) (Ψ.mul (hC _ _ (deg_pow_mem Φ (neg_mem Φ.one) (p ^ (j + 1)))) hx)
      push_cast; ring
    · have h1 : -E.u' * ev0 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i) E.P) ∈ Φ.F g := by
        have := Φ.mul (neg_mem E.mem.2.2.2) (hPd (some i))
        rwa [hg'] at this
      have hr8 : exchangeRadius g E.i₀ i = 8 * g := by simp [exchangeRadius, hi]
      rw [hr8] at hx
      refine hΨm ?_ (Ψ.mul (hC _ _ (deg_pow_mem Φ h1 (p ^ (j + 1)))) hx)
      push_cast
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ g by positivity) (pow_nonneg hp (j + 1))]
  · rw [neg_mul]
    refine neg_mem (hΨm (le_of_eq ?_)
      (Ψ.mul (hC _ _ (deg_pow_mem Φ (neg_mem E.mem.2.2.2) (p ^ (j + 1)))) hr))
    push_cast; ring

theorem henselJet_universal [CharP K p] (hL : TopCoeffLinear p) (E : Edge p K Φ g y ξ) {m : ℕ} {A : Type}
    [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hrel : ∀ j ≤ m, (evW p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0)
    (j : ℕ) (hj : j < m) :
    Y.coeff (j + 1) = eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (henselJet p E m j) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  obtain ⟨φ, hφ⟩ : ∃ φ : JetPolynomial₂ R s m →+* A,
      φ = eval₂Hom f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) := ⟨_, rfl⟩
  have hφe : ∀ Q, eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) Q = φ Q := by
    intro Q; rw [hφ, coe_eval₂Hom]
  have hφC : ∀ r, φ (C r) = f r := fun r => by rw [← hφe, eval₂_C]; rfl
  have hφX : ∀ v, φ (X v) = (x v.1).coeff ((v.2 : ℕ) + 1) := fun v => by rw [← hφe, eval₂_X]
  have hmap : ∀ w : WittVector p K, WittVector.map φ (cst p K (JetPolynomial₂ R s m) w) = cst p K A w := by
    intro w; refine WittVector.ext fun n => ?_
    rw [cst, cst, WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff,
      MvPolynomial.algebraMap_apply, hφC, AlgHom.commutes]
  have hb0 : ∀ o : Option (Fin s), (o.elim Y x).coeff 0 = f (o.elim y ξ) := by
    rintro (_ | i)
    exacts [hY, hx i]
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hagree : ∀ o, Iso.tr j (o.elim Y x) =
      WittVector.map φ (Iso.tr j (jetPoint p y ξ m (henselJet p E m) o)) := by
    intro o; refine WittVector.ext fun n => ?_
    rw [WittVector.map_coeff, tr_coeff_eq, tr_coeff_eq]
    split_ifs with hn
    · rcases n with _ | n
      · rw [jetPoint_coeff_zero, hφC, hb0]
      · have hnm : n < m := by omega
        rcases o with _ | i
        · rw [jetPoint_none_coeff_succ p y ξ _ hnm, ← hφe]
          exact ih n (by omega) hnm
        · rw [jetPoint_some_coeff_succ p y ξ _ i hnm, hφX]
          rfl
    · rw [map_zero]
  have hlin := hL (WittVector p K) A (Option (Fin s)) (cst p K A) (fun o => o.elim Y x) E.P j
  beta_reduce at hlin
  rw [show (eval₂ (cst p K A) (fun o => o.elim Y x) E.P).coeff (j + 1) = 0 from hrel (j + 1) hj] at hlin
  have htr : eval₂ (cst p K A) (fun o => Iso.tr j (o.elim Y x)) E.P = WittVector.map φ
      (eval₂ (cst p K (JetPolynomial₂ R s m)) (fun o => Iso.tr j (jetPoint p y ξ m (henselJet p E m) o)) E.P) := by
    rw [eval₂_comp_left]
    congr 1
    · exact (RingHom.ext hmap).symm
    · funext o; exact hagree o
  have hlev : ∀ o, (eval₂ (cst p K A) (fun o => o.elim Y x) (pderiv o E.P)).coeff 0 =
      f (ev0 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)) := fun o =>
    coeff_zero_evalWitt_eq_evalLevelZero p f _ _ hb0 _
  rw [htr, WittVector.map_coeff, Fintype.sum_option] at hlin
  simp only [hlev, Option.elim_none, Option.elim_some] at hlin
  have hq : (f E.u * f (ev0 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none E.P))) ^
      p ^ (j + 1) = 1 := by
    rw [← map_mul, E.hu, map_one, one_pow]
  rw [henselJet_eq, henselStep, hφe]
  unfold evW
  simp only [map_mul, map_neg, map_add, map_sum, map_pow, hφC]
  simp only [jetPoint_some_coeff_succ p y ξ _ _ hj, hφX]
  linear_combination (-(f E.u) ^ p ^ (j + 1)) * hlin + (-Y.coeff (j + 1)) * hq

end Witt

end HenselBall

open MvPolynomial HenselBall in
theorem henselBallOf : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], HenselBallOf p K := by
  intro p _ K _ _ hW hT hL hC s g H m R _ _ Φ y ξ E hg
  refine ⟨fun j => henselJet p E m j, fun α hα j => ?_, fun A _ _ f Y x hY hx hrel j =>
    henselJet_universal p hL E f Y x hY hx hrel j j.2⟩
  rcases subsingleton_or_nontrivial R with hR | hR
  · intro b
    refine ⟨fun _ => Subsingleton.elim _ _, ?_⟩
    convert zero_mem (Φ.F _) using 2
  have : CharP R p := charP_of_injective_algebraMap (algebraMap K R).injective p
  obtain ⟨Ψ, hΨm, hΨ, hΨC, hΨX⟩ := hC s H m g α R Φ E.i₀
  exact (hΨ _ _).1 (cost_henselJet_mem_filtration p hW hT E hg hα Ψ hΨm hΨC hΨX j j.2)

end AbcNumberFields.SharpDiscriminant.Aux
