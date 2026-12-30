module
public import AbcConjecture.NumberFields.SharpDiscriminant.AuxiliaryPolynomial.Statements

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Aux
open MvPolynomial WittJetsTheory

namespace HenselBallOf

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem totalDegree_pderiv_le {σ R : Type} [CommRing R] [DecidableEq σ] (i : σ) (P : MvPolynomial σ R) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ((?_ : _ ≤ _).trans (le_totalDegree hd))
  exact Finsupp.sum_le_sum_index tsub_le_self (fun _ _ => monotone_id) (fun _ _ => rfl)

variable {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}

theorem deg_pow_mem (Φ : Deg K R s H) {x : R} {a : ℕ} (hx : x ∈ Φ.F a) (n : ℕ) : x ^ n ∈ Φ.F (a * n) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact Φ.mul ih hx

theorem evalLevelZero_mem_totalDegree {σ : Type} [Fintype σ] (Φ : Deg K R s H) {x : σ → R} (hx : ∀ i, x i ∈ Φ.F 1)
    (Q : MvPolynomial σ (WittVector p K)) : ev0 p K x Q ∈ Φ.F Q.totalDegree := by
  classical
  rw [ev0, eval₂_eq']
  refine Submodule.sum_mem _ fun d hd => ?_
  have hc : ((algebraMap K R).comp WittVector.constantCoeff) (Q.coeff d) ∈ Φ.F 0 := by
    rw [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
  have hprod : ∀ t : Finset σ, ∏ i ∈ t, x i ^ d i ∈ Φ.F (∑ i ∈ t, d i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using Φ.one
    | insert j t hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact Φ.mul (by simpa using deg_pow_mem Φ (hx j) (d j)) ih
  have hd' : ∑ i, d i ≤ Q.totalDegree := by
    have := le_totalDegree hd
    rwa [Finsupp.sum_fintype _ _ (by simp)] at this
  exact Φ.mono hd' (by simpa using Φ.mul hc (hprod Finset.univ))

theorem coeff_zero_evalWitt {A σ : Type} [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (z : σ → WittVector p A)
    (w : σ → R) (hz : ∀ i, (z i).coeff 0 = f (w i)) (Q : MvPolynomial σ (WittVector p K)) :
    (evW p K z Q).coeff 0 = f (ev0 p K w Q) := by
  change WittVector.constantCoeff (evW p K z Q) = f.toRingHom (ev0 p K w Q)
  rw [evW, eval₂_comp_left, ev0, eval₂_comp_left]
  congr 1
  · ext c
    simp [cst, WittVector.map_coeff]
  · funext i; simp [hz]

theorem map_evalWitt {A B σ : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] (φ : A →+* B)
    (hφ : ∀ c, φ (algebraMap K A c) = algebraMap K B c) (z : σ → WittVector p A)
    (Q : MvPolynomial σ (WittVector p K)) :
    WittVector.map φ (evW p K z Q) = evW p K (fun i => WittVector.map φ (z i)) Q := by
  rw [evW, eval₂_comp_left, evW]
  congr 1
  ext c n
  simp [cst, WittVector.map_coeff, hφ]


section Construction
variable (p) (m : ℕ)

def wittOf {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : WittVector p S :=
  WittVector.mk p fun k => Nat.casesOn k x₀ v

def truncAt {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : ℕ → S := fun k => if k < n then v k else 0

def jetVar (R : Type) [CommRing R] (i : Fin s) (n : ℕ) : JetPolynomial₂ R s m :=
  if h : n < m then X (i, ⟨n, h⟩) else 0

variable {Φ : Deg K R s H} {g : ℕ} {y : R} {ξ : Fin s → R}

def jetPoint (y : R) (ξ : Fin s → R) (n : ℕ) (v : ℕ → JetPolynomial₂ R s m) :
    Option (Fin s) → WittVector p (JetPolynomial₂ R s m) :=
  fun o => o.elim (wittOf p (C y) (truncAt n v)) fun i => wittOf p (C (ξ i)) (truncAt n (jetVar m R i))

def slopeAt (E : Edge p K Φ g y ξ) (o : Option (Fin s)) : R :=
  ev0 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P)

def liftStep (E : Edge p K Φ g y ξ) (n : ℕ) (v : ℕ → JetPolynomial₂ R s m) : JetPolynomial₂ R s m :=
  -C (E.u ^ p ^ (n + 1)) * (∑ i, C (slopeAt p E (some i) ^ p ^ (n + 1)) * jetVar m R i n +
    (evW p K (jetPoint p m y ξ n v) E.P).coeff (n + 1))

def liftUpTo (E : Edge p K Φ g y ξ) : ℕ → ℕ → JetPolynomial₂ R s m
  | 0 => fun _ => 0
  | n + 1 => fun k => if k = n then liftStep p m E n (liftUpTo E n) else liftUpTo E n k

def parentJet (E : Edge p K Φ g y ξ) (k : ℕ) : JetPolynomial₂ R s m := liftUpTo p m E (k + 1) k

variable {p m}

omit [Fact p.Prime] in
theorem wittOf_coeff_zero {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) : (wittOf p x₀ v).coeff 0 = x₀ := rfl

omit [Fact p.Prime] in
theorem wittOf_coeff_succ {S : Type} [CommRing S] (x₀ : S) (v : ℕ → S) (k : ℕ) :
    (wittOf p x₀ v).coeff (k + 1) = v k := rfl

theorem truncAt_truncAt {S : Type} [Zero S] (n : ℕ) (v : ℕ → S) : truncAt n (truncAt n v) = truncAt n v := by
  funext k; simp only [truncAt]; split_ifs <;> rfl

theorem liftStep_truncAt (E : Edge p K Φ g y ξ) (n : ℕ) (v : ℕ → JetPolynomial₂ R s m) :
    liftStep p m E n (truncAt n v) = liftStep p m E n v := by
  have e : jetPoint p m y ξ n (truncAt n v) = jetPoint p m y ξ n v := by
    funext o; simp only [jetPoint, truncAt_truncAt]
  simp only [liftStep, e]

theorem liftUpTo_eq (E : Edge p K Φ g y ξ) (n : ℕ) : liftUpTo p m E n = truncAt n (parentJet p m E) := by
  induction n with
  | zero => funext k; simp [liftUpTo, truncAt]
  | succ n ih =>
    funext k
    by_cases hk : k = n
    · subst hk; simp [liftUpTo, truncAt, parentJet]
    · have e : liftUpTo p m E (n + 1) k = liftUpTo p m E n k := by simp [liftUpTo, hk]
      rw [e, ih]; simp only [truncAt]
      by_cases h : k < n
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem parentJet_eq (E : Edge p K Φ g y ξ) (n : ℕ) : parentJet p m E n = liftStep p m E n (parentJet p m E) := by
  have e : parentJet p m E n = liftStep p m E n (liftUpTo p m E n) := by simp [parentJet, liftUpTo]
  rw [e, liftUpTo_eq, liftStep_truncAt]

theorem coeff_eq_parentJet [CharP K p] (hTop : TopCoeffLinear p) (E : Edge p K Φ g y ξ) {A : Type}
    [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A)
    (hY : Y.coeff 0 = f y) (hx : ∀ i, (x i).coeff 0 = f (ξ i))
    (hP : ∀ j ≤ m, (evW p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) :
    ∀ n ≤ m, ∀ k < n, Y.coeff (k + 1) =
      eval₂ f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) (parentJet p m E k) := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · intros; exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  set φ : JetPolynomial₂ R s m →+* A := eval₂Hom f.toRingHom (fun v : Fin s × Fin m => (x v.1).coeff (v.2 + 1)) with hφ
  have hφC : ∀ r, φ (C r) = f r := fun r => by simp [φ]
  have hφK : ∀ c, φ (algebraMap K (JetPolynomial₂ R s m) c) = algebraMap K A c := fun c => by
    rw [MvPolynomial.algebraMap_apply, hφC]; exact f.commutes c
  have hφX : ∀ i n, n < m → φ (jetVar m R i n) = (x i).coeff (n + 1) := by
    intro i n h; simp [jetVar, h, φ]
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro hn k hk
    have ih' := ih (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · exact ih' k hk
    have htr : ∀ o, Iso.tr k ((fun o : Option (Fin s) => o.elim Y x) o) =
        WittVector.map φ (jetPoint p m y ξ k (parentJet p m E) o) := by
      intro o
      ext j
      rcases o with _ | i <;> rcases j with _ | j
      · simp [Iso.tr, WittVector.map_coeff, jetPoint, wittOf_coeff_zero, hY, hφC]
      · simp only [Iso.tr, WittVector.coeff_mk, WittVector.map_coeff, jetPoint, Option.elim, wittOf_coeff_succ, truncAt]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, ih' j h]; rfl
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
      · simp [Iso.tr, WittVector.map_coeff, jetPoint, wittOf_coeff_zero, hx, hφC]
      · simp only [Iso.tr, WittVector.coeff_mk, WittVector.map_coeff, jetPoint, Option.elim, wittOf_coeff_succ, truncAt]
        by_cases h : j < k
        · rw [ite_eq_left (by omega), ite_eq_left h, hφX i j (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]
    have hT := hTop (WittVector p K) A (Option (Fin s)) (cst p K A) (fun o => o.elim Y x) E.P k
    change (evW p K _ E.P).coeff (k + 1) = ∑ o, (evW p K _ (pderiv o E.P)).coeff 0 ^ p ^ (k + 1) * _ +
      (evW p K (fun o => Iso.tr k _) E.P).coeff (k + 1) at hT
    rw [hP _ hn, funext htr, ← map_evalWitt φ hφK, WittVector.map_coeff, Fintype.sum_option] at hT
    have hlev : ∀ o, (evW p K (fun o : Option (Fin s) => o.elim Y x) (pderiv o E.P)).coeff 0 = f (slopeAt p E o) :=
      fun o => coeff_zero_evalWitt f _ _ (by rintro (_ | i) <;> simp [hY, hx]) _
    simp only [hlev, Option.elim_none, Option.elim_some] at hT
    have hu : f E.u * f (slopeAt p E none) = 1 := by rw [← map_mul, slopeAt, E.hu, map_one]
    change Y.coeff (k + 1) = φ (parentJet p m E k)
    rw [parentJet_eq, liftStep, map_mul, map_neg, hφC, map_add, map_sum]
    simp only [map_mul, hφC, map_pow, hφX _ _ (show k < m by omega)]
    have hq : f E.u ^ p ^ (k + 1) * f (slopeAt p E none) ^ p ^ (k + 1) = 1 := by rw [← mul_pow, hu, one_pow]
    linear_combination (-f E.u ^ p ^ (k + 1)) * hT - Y.coeff (k + 1) * hq

end Construction

section Ball
variable {S : Type} [CommRing S] {Φ : Fil S}

omit [Fact p.Prime] in
theorem inBall_mono (hΦ : Monotone Φ.F) {α m : ℕ} {γ γ' : ℤ} (h : γ ≤ γ') {a : WittVector p S}
    (ha : InBall p Φ α γ m a) : InBall p Φ α γ' m a := fun j hj =>
  hΦ (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (ha j hj)

theorem teichmuller_add_tail (w : WittVector p S) :
    WittVector.teichmuller p (w.coeff 0) + wittOf p 0 (fun k => w.coeff (k + 1)) = w := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · rcases n with _ | n
    · simp [wittOf_coeff_zero]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ (by omega), wittOf_coeff_succ, zero_add]
  · rintro (_ | n)
    · right; rfl
    · left; exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)

variable [CharP S p]

theorem inBall_mul (hW : WittBall p) (hΦ : Monotone Φ.F) {α m : ℕ} {γ δ : ℤ} {a b : WittVector p S}
    (ha : InBall p Φ α γ m a) (hb : InBall p Φ α δ m b) : InBall p Φ α (γ + δ) m (a * b) := by
  obtain ⟨B, -, hB⟩ := (hW S Φ α m hΦ).1
  exact (hB _ _).1 (B.mul ((hB _ _).2 ha) ((hB _ _).2 hb))

theorem inBall_sum (hW : WittBall p) (hΦ : Monotone Φ.F) {α m : ℕ} {γ : ℤ} {ι : Type} (t : Finset ι)
    {a : ι → WittVector p S} (ha : ∀ i ∈ t, InBall p Φ α γ m (a i)) : InBall p Φ α γ m (∑ i ∈ t, a i) := by
  obtain ⟨B, -, hB⟩ := (hW S Φ α m hΦ).1
  exact (hB _ _).1 (AddSubgroup.sum_mem _ fun i hi => (hB _ _).2 (ha i hi))

theorem coeff_sum_mem (hW : WittBall p) (hΦ : Monotone Φ.F) {α m : ℕ} {ι : Type} (t : Finset ι)
    (a : ι → WittVector p S) {γ τ : ℤ} {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m)
    (ha : ∀ i ∈ t, InBall p Φ α γ m (a i)) (hc : ∀ i ∈ t, (a i).coeff j ∈ Φ.F τ)
    (hτ : (γ - α + α * j) * (p : ℤ) ^ j ≤ τ) : (∑ i ∈ t, a i).coeff j ∈ Φ.F τ := by
  have h1 := hΦ hτ ((hW S Φ α m hΦ).2.2 γ ι t a ha j hj1 hjm)
  have h2 : ∑ i ∈ t, (a i).coeff j ∈ Φ.F τ := AddSubgroup.sum_mem _ hc
  simpa using add_mem h1 h2

theorem taylor_inBall (hW : WittBall p) (hT : TaylorBound) (hΦ : Monotone Φ.F) {α m : ℕ}
    {Λ σ : Type} [CommRing Λ] [Fintype σ] [DecidableEq σ] (c : Λ →+* WittVector p S)
    (hc : ∀ x, InBall p Φ α 0 m (c x)) {κ δ g : ℕ} {a h : σ → WittVector p S}
    (ha : ∀ i, InBall p Φ α κ m (a i)) (hh : ∀ i, InBall p Φ α (-(δ : ℤ)) m (h i))
    (P : MvPolynomial σ Λ) (hP : P.totalDegree ≤ g) :
    InBall p Φ α ((κ * g : ℕ) : ℤ) m (eval₂ c a P) ∧
      InBall p Φ α ((κ * g : ℕ) - 2 * (δ : ℤ)) m
        (eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i) := by
  obtain ⟨B, hBm, hB⟩ := (hW S Φ α m hΦ).1
  have := hT Λ (WittVector p S) σ c B κ δ g a h P hBm (fun x => (hB _ _).2 (hc x))
    (fun i => ⟨(hB _ _).2 (ha i), (hB _ _).2 (hh i)⟩) hP
  exact ⟨(hB _ _).1 this.1, (hB _ _).1 this.2⟩

end Ball

section Cost
variable {m g : ℕ} {Φ : Deg K R s H} {y : R} {ξ : Fin s → R}

theorem coeff_evalWitt_jetPoint_mem [CharP (JetPolynomial₂ R s m) p] (hW : WittBall p) (hTay : TaylorBound)
    (E : Edge p K Φ g y ξ) {α : ℕ} (hα : 8 * g ≤ α) {Ψ : Fil (JetPolynomial₂ R s m)} (hΨ : Monotone Ψ.F)
    (hΨC : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (hΨX : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - exchangeRadius g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    {j : ℕ} (hj : j < m)
    (ih : ∀ k < j, parentJet p m E k ∈ Ψ.F ((α * (k + 1) - 3 * g : ℤ) * (p : ℤ) ^ (k + 1))) :
    (evW p K (jetPoint p m y ξ j (parentJet p m E)) E.P).coeff (j + 1) ∈
      Ψ.F ((α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  classical
  set z := jetPoint p m y ξ j (parentJet p m E) with hzdef
  set a : Option (Fin s) → WittVector p (JetPolynomial₂ R s m) := fun o => WittVector.teichmuller p ((z o).coeff 0)
    with hadef
  set h : Option (Fin s) → WittVector p (JetPolynomial₂ R s m) := fun o => wittOf p 0 (fun k => (z o).coeff (k + 1))
    with hhdef
  have hz : z = a + h := funext fun o => (teichmuller_add_tail (z o)).symm
  have hz0 : ∀ o, (z o).coeff 0 = C (o.elim y ξ) := by rintro (_ | i) <;> rfl
  have hα' : (8 * g : ℤ) ≤ α := by exact_mod_cast hα
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
  set τ : ℤ := (α * (j + 1) - 5 * g : ℤ) * (p : ℤ) ^ (j + 1) with hτdef
  have hle : ∀ X : ℤ, X ≤ α * (j + 1) - 5 * g → X * (p : ℤ) ^ (j + 1) ≤ τ :=
    fun X hX => mul_le_mul_of_nonneg_right hX hq
  have hj1 : 1 ≤ j + 1 := by omega
  have hjm : j + 1 ≤ m := by omega
  have hc : ∀ α' x, InBall p Ψ α' 0 m (cst p K (JetPolynomial₂ R s m) x) := by
    intro α' x k _
    rw [cst, WittVector.map_coeff, MvPolynomial.algebraMap_apply]
    refine hΨ (by positivity) (hΨC 0 _ ?_)
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ Φ.one
  have ha : ∀ α' o, InBall p Ψ α' ((1 : ℕ) : ℤ) m (a o) := by
    intro α' o k _
    rcases k with _ | k
    · simp only [hadef, WittVector.teichmuller_coeff_zero, hz0]
      have : o.elim y ξ ∈ Φ.F 1 := by rcases o with _ | i; exacts [E.mem.1, E.mem.2.1 i]
      simpa using hΨC 1 _ this
    · rw [hadef, WittVector.teichmuller_coeff_pos _ _ _ (by omega)]; exact zero_mem _
  have hh : ∀ o, InBall p Ψ α (-((3 * g : ℕ) : ℤ)) m (h o) := by
    intro o k hk
    rcases k with _ | k
    · exact zero_mem _
    rw [hhdef, wittOf_coeff_succ]
    rcases o with _ | i
    · change truncAt j (parentJet p m E) k ∈ _
      simp only [truncAt]
      split_ifs with hkj
      · exact hΨ (le_of_eq (by push_cast; ring)) (ih k hkj)
      · exact zero_mem _
    · change truncAt j (jetVar m R i) k ∈ _
      simp only [truncAt]
      split_ifs with hkj
      · have hX := hΨX (i, ⟨k, by omega⟩)
        rw [show jetVar m R i k = X (i, ⟨k, by omega⟩) by simp [jetVar, show k < m by omega]]
        refine hΨ ?_ hX
        have : (3 * g : ℤ) ≤ exchangeRadius g E.i₀ i := by
          unfold exchangeRadius; split_ifs <;> push_cast <;> omega
        push_cast
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      · exact zero_mem _
  have hhj : ∀ o, (h o).coeff (j + 1) = 0 := by
    intro o
    rw [hhdef, wittOf_coeff_succ]
    rcases o with _ | i
    · change truncAt j (parentJet p m E) j = 0; simp [truncAt]
    · change truncAt j (jetVar m R i) j = 0; simp [truncAt]
  have hPg : E.P.totalDegree ≤ g := E.deg.le
  have hdeg : ∀ o, (pderiv o E.P).totalDegree ≤ g := fun o => (totalDegree_pderiv_le o E.P).trans hPg
  have hI : ∀ Q : MvPolynomial (Option (Fin s)) (WittVector p K), Q.totalDegree ≤ g →
      ComponentsInFiltration Ψ (g : ℤ) m (evW p K a Q) := by
    intro Q hQ k hk
    have := (taylor_inBall hW hTay hΨ (α := 0) (cst p K (JetPolynomial₂ R s m)) (hc 0) (κ := 1) (δ := 0)
      (h := 0) (ha 0) (fun _ k _ => by simp) Q hQ).1 k hk
    simpa [evW] using this
  have hball := (hW (JetPolynomial₂ R s m) Ψ α m hΨ).2.1
  have hPa0 : (evW p K a E.P).coeff 0 = 0 := by
    rw [coeff_zero_evalWitt (IsScalarTower.toAlgHom K R (JetPolynomial₂ R s m)) a (fun o => o.elim y ξ)
      (fun o => by simp [hadef, hz0, MvPolynomial.algebraMap_eq]) E.P, E.zero, map_zero]
  have hPa : InBall p Ψ α ((g : ℤ) - α) m (evW p K a E.P) := (hball _ _ (hI _ hPg)).2 hPa0
  set b : Option (Fin s) → WittVector p (JetPolynomial₂ R s m) := fun o => evW p K a (pderiv o E.P) with hbdef
  set tb : Option (Fin s) → WittVector p (JetPolynomial₂ R s m) := fun o => WittVector.teichmuller p ((b o).coeff 0)
    with htbdef
  set vb : Option (Fin s) → WittVector p (JetPolynomial₂ R s m) := fun o => wittOf p 0 (fun k => (b o).coeff (k + 1))
    with hvbdef
  have htb : ∀ o, InBall p Ψ α (g : ℤ) m (tb o) := by
    intro o
    refine (hball _ _ fun k hk => ?_).1
    rcases k with _ | k
    · simpa [htbdef] using hI _ (hdeg o) 0 (Nat.zero_le _)
    · rw [htbdef, WittVector.teichmuller_coeff_pos _ _ _ (by omega)]; exact zero_mem _
  have hvb : ∀ o, InBall p Ψ α ((g : ℤ) - α) m (vb o) := by
    intro o
    refine (hball _ _ (fun k hk => ?_)).2 rfl
    rcases k with _ | k
    · exact zero_mem _
    · rw [hvbdef, wittOf_coeff_succ]; exact hI _ (hdeg o) (k + 1) hk
  have hR := (taylor_inBall hW hTay hΨ (α := α) (cst p K (JetPolynomial₂ R s m)) (hc α) (κ := 1) (δ := 3 * g)
    (ha α) hh E.P hPg).2
  have hsplit : evW p K z E.P = evW p K a E.P + ∑ o, tb o * h o + ∑ o, vb o * h o +
      (eval₂ (cst p K (JetPolynomial₂ R s m)) (a + h) E.P - eval₂ (cst p K (JetPolynomial₂ R s m)) a E.P -
        ∑ o, eval₂ (cst p K (JetPolynomial₂ R s m)) a (pderiv o E.P) * h o) := by
    have e : ∀ o, eval₂ (cst p K (JetPolynomial₂ R s m)) a (pderiv o E.P) * h o = tb o * h o + vb o * h o := by
      intro o; rw [← add_mul]; exact congrArg (· * h o) (teichmuller_add_tail (b o)).symm
    rw [Finset.sum_congr rfl fun o _ => e o, Finset.sum_add_distrib, hz]
    simp only [evW]
    abel
  rw [hsplit]
  have hT1 : InBall p Ψ α (g : ℤ) m (evW p K a E.P) := inBall_mono hΨ (by linarith) hPa
  have hT2 : InBall p Ψ α ((g : ℤ) + -((3 * g : ℕ) : ℤ)) m (∑ o, tb o * h o) :=
    inBall_sum hW hΨ _ fun o _ => inBall_mul hW hΨ (htb o) (hh o)
  have hT3 : InBall p Ψ α (((g : ℤ) - α) + -((3 * g : ℕ) : ℤ)) m (∑ o, vb o * h o) :=
    inBall_sum hW hΨ _ fun o _ => inBall_mul hW hΨ (hvb o) (hh o)
  have c1 : (evW p K a E.P).coeff (j + 1) ∈ Ψ.F τ :=
    hΨ (hle _ (by push_cast; linarith)) (hPa (j + 1) hjm)
  have c2 : (∑ o, tb o * h o).coeff (j + 1) ∈ Ψ.F τ := by
    refine coeff_sum_mem hW hΨ _ _ (γ := (g : ℤ) + -((3 * g : ℕ) : ℤ)) hj1 hjm
      (fun o _ => inBall_mul hW hΨ (htb o) (hh o)) (fun o _ => ?_) (hle _ (by push_cast; linarith))
    rw [htbdef, teich_mul_coeff, hhj, mul_zero]; exact zero_mem _
  have c3 : (∑ o, vb o * h o).coeff (j + 1) ∈ Ψ.F τ :=
    coeff_sum_mem hW hΨ _ _ (γ := ((g : ℤ) - α) + -((3 * g : ℕ) : ℤ)) hj1 hjm
      (fun o _ => inBall_mul hW hΨ (hvb o) (hh o))
      (fun o _ => hΨ (hle _ (by push_cast; linarith)) (inBall_mul hW hΨ (hvb o) (hh o) (j + 1) hjm))
      (hle _ (by push_cast; linarith))
  have c4 := hΨ (hle _ (by push_cast; linarith)) (hR (j + 1) hjm)
  have hT4 := inBall_mono hΨ (γ' := (g : ℤ)) (by push_cast; linarith) hR
  have := coeff_sum_mem hW hΨ (Finset.univ : Finset (Fin 4)) ![evW p K a E.P, ∑ o, tb o * h o,
      ∑ o, vb o * h o, eval₂ (cst p K (JetPolynomial₂ R s m)) (a + h) E.P - eval₂ (cst p K (JetPolynomial₂ R s m)) a E.P -
        ∑ o, eval₂ (cst p K (JetPolynomial₂ R s m)) a (pderiv o E.P) * h o] (γ := (g : ℤ)) hj1 hjm
    (by intro i _; fin_cases i
        · exact hT1
        · exact inBall_mono hΨ (by push_cast; linarith) hT2
        · exact inBall_mono hΨ (by push_cast; linarith) hT3
        · exact hT4)
    (by intro i _; fin_cases i
        · exact c1
        · exact c2
        · exact c3
        · exact c4)
    (hle _ (by push_cast; linarith))
  simpa [Fin.sum_univ_four, add_assoc] using this

theorem parentJet_mem [CharP (JetPolynomial₂ R s m) p] (hW : WittBall p) (hTay : TaylorBound)
    (E : Edge p K Φ g y ξ) {α : ℕ} (hα : 8 * g ≤ α) {Ψ : Fil (JetPolynomial₂ R s m)} (hΨ : Monotone Ψ.F)
    (hΨC : ∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D)
    (hΨX : ∀ v : Fin s × Fin m,
      X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - exchangeRadius g E.i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1)))
    (hg : 0 < g) (j : ℕ) (hj : j < m) :
    C (E.M' ^ p ^ (j + 1)) * parentJet p m E j ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) ∧
      parentJet p m E j ∈ Ψ.F ((α * (j + 1) - 3 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  have hT := coeff_evalWitt_jetPoint_mem hW hTay E hα hΨ hΨC hΨX hj fun k hk => (IH k hk (by omega)).2
  have hx1 : ∀ o : Option (Fin s), o.elim y ξ ∈ Φ.F 1 := by
    rintro (_ | i); exacts [E.mem.1, E.mem.2.1 i]
  have hsl : ∀ o, slopeAt p E o ∈ Φ.F (g - 1) := fun o =>
    Φ.mono (by have := totalDegree_pderiv_le o E.P; have := E.deg; omega) (evalLevelZero_mem_totalDegree Φ hx1 _)
  have hM : E.M ∈ Φ.F g := neg_mem (Φ.mono (by omega) (Φ.mul E.mem.2.2.1 (hsl (some E.i₀))))
  have hw : -E.u' ∈ Φ.F 1 := neg_mem E.mem.2.2.2
  have hMu : E.M' * E.u = -E.u' := by
    have := E.hu; simp only [Edge.M']; linear_combination (-E.u') * this
  have hMM : E.M * E.M' = 1 := by
    have h1 := E.hu; have h2 := E.hu'; simp only [Edge.M, Edge.M']
    linear_combination (E.u' * ev0 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P)) * h1 + h2
  set q := p ^ (j + 1) with hqdef
  have hq : (0 : ℤ) ≤ (p : ℤ) ^ (j + 1) := by positivity
  set S := ∑ i, C (slopeAt p E (some i) ^ q) * jetVar m R i j
  set T := (evW p K (jetPoint p m y ξ j (parentJet p m E)) E.P).coeff (j + 1)
  have key : C (E.M' ^ q) * parentJet p m E j = -(C ((-E.u') ^ q) * (S + T)) := by
    rw [parentJet_eq, liftStep, ← hMu, mul_pow, map_mul]; ring
  have hS : C ((-E.u') ^ q) * S ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    rw [Finset.mul_sum]
    refine AddSubgroup.sum_mem _ fun i _ => ?_
    rw [← mul_assoc, ← map_mul, ← mul_pow]
    have hX := hΨX (i, ⟨j, hj⟩)
    rw [show jetVar m R i j = X (i, ⟨j, hj⟩) by simp [jetVar, hj]]
    by_cases hi : i = E.i₀
    · subst hi
      have h1 : -E.u' * slopeAt p E (some E.i₀) = -1 := by
        have := E.hu'; simp only [slopeAt]; linear_combination -this
      rw [h1]
      have hC := hΨC _ _ (deg_pow_mem Φ (neg_mem Φ.one) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC hX)
      simp [exchangeRadius]
    · have hC := hΨC _ _ (deg_pow_mem Φ (Φ.mono (show 1 + (g - 1) ≤ 4 * g by omega) (Φ.mul hw (hsl (some i)))) q)
      refine hΨ (le_of_eq ?_) (Ψ.mul hC hX)
      simp only [exchangeRadius, ite_eq_right hi, hqdef]; push_cast; ring
  have hTu : C ((-E.u') ^ q) * T ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    have hC := hΨC _ _ (deg_pow_mem Φ hw q)
    refine hΨ ?_ (Ψ.mul hC hT)
    have hg' : (1 : ℤ) ≤ g := by exact_mod_cast hg
    rw [hqdef]; push_cast; nlinarith
  have h1 : C (E.M' ^ q) * parentJet p m E j ∈ Ψ.F ((α * (j + 1) - 4 * g : ℤ) * (p : ℤ) ^ (j + 1)) := by
    have := add_mem hS hTu
    rw [← mul_add] at this
    rw [key]; exact neg_mem this
  refine ⟨h1, ?_⟩
  have e : parentJet p m E j = C (E.M ^ q) * (C (E.M' ^ q) * parentJet p m E j) := by
    rw [← mul_assoc, ← map_mul, ← mul_pow, hMM, one_pow, map_one, one_mul]
  rw [e]
  refine hΨ (le_of_eq ?_) (Ψ.mul (hΨC _ _ (deg_pow_mem Φ hM q)) h1)
  rw [hqdef]; push_cast; ring

end Cost

end HenselBallOf

open HenselBallOf in
theorem henselBallOf_alt (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] : HenselBallOf p K := by
  intro hW hTay hTop hCost s g H m R _ _ Φ y ξ E hg
  refine ⟨fun j => parentJet p m E j, fun α hα j => ?_, fun A _ _ f Y x hY hx hP j =>
    coeff_eq_parentJet hTop E f Y x hY hx hP (j + 1) j.isLt j (Nat.lt_succ_self _)⟩
  obtain ⟨Ψ, hΨm, hΨ, hΨC, hΨX⟩ := hCost s H m g α R Φ E.i₀
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (JetPolynomial₂ R s m) := ⟨fun a b => by ext; exact Subsingleton.elim _ _⟩
    exact (hΨ _ _).1 (by rw [Subsingleton.elim (C _ * _) 0]; exact zero_mem _)
  have : CharP (JetPolynomial₂ R s m) p := charP_of_injective_algebraMap (algebraMap K (JetPolynomial₂ R s m)).injective p
  exact (hΨ _ _).1 (parentJet_mem hW hTay E hα hΨm hΨC hΨX hg j j.isLt).1

end AbcNumberFields.SharpDiscriminant.Aux
