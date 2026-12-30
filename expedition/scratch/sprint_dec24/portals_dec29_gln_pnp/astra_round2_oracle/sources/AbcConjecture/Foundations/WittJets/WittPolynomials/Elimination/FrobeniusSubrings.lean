module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination.GradedIdeal
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Elimination.PowerSubstitution

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.Elimination
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep dep' : ι → ℕ} {K : Type} [Field K]

def incl (h : ∀ l, dep' l ≤ dep l) (v : Var dep') : Var dep := ⟨v.1, lt_of_lt_of_le v.2 (h _)⟩

theorem incl_injective (h : ∀ l, dep' l ≤ dep l) : Function.Injective (incl h) :=
  fun _ _ huv => Subtype.ext (congrArg (fun w : Var dep => w.1) huv)

variable (p) in
def upE (h : ∀ l, dep' l ≤ dep l) : Mon dep' →+ Mon dep :=
  up (incl h) fun v => p ^ (dep v.1.1 - dep' v.1.1)

theorem liftExponent_injective₂ (h : ∀ l, dep' l ≤ dep l) : Function.Injective (upE p h) :=
  up_injective (incl_injective h) fun _ => pow_ne_zero _ (Fact.out : p.Prime).ne_zero

theorem deg_liftExponent (h : ∀ l, dep' l ≤ dep l) (a : Mon dep') : deg p 1 (upE p h a) = deg p 1 a := by
  refine weight_up (fun v => ?_) a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : (p : ℝ) ^ dep v.1.1 = (p : ℝ) ^ (dep v.1.1 - dep' v.1.1) * (p : ℝ) ^ dep' v.1.1 := by
    rw [← pow_add, Nat.sub_add_cancel (h _)]
  simp only [Pi.one_apply, one_mul, dv, incl, Nat.cast_pow]
  rw [hd]
  field_simp

def bot (h0 : ∀ l, 1 ≤ dep l) (l : ι) : Var dep := ⟨(l, 0), h0 l⟩

theorem deg_up_bot (h0 : ∀ l, 1 ≤ dep l) (a : ι →₀ ℕ) :
    deg p 1 (up (bot h0) (fun l => p ^ (dep l - 1)) a) =
      (Finsupp.weight (1 : ι → ℕ) a : ℕ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine (weight_up (w := 1) (fun l => ?_) a).trans ?_
  · have hd : (p : ℝ) ^ dep l = (p : ℝ) ^ (dep l - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel (h0 l)]
    simp only [Pi.one_apply, one_mul, dv, bot, Nat.cast_pow]
    rw [hd, zero_add, pow_one]
    field_simp
  · simp [Finsupp.weight_apply, Finsupp.sum]

omit [Fact p.Prime] in
theorem update_pred [Fintype ι] [DecidableEq ι] (h0 : ∀ l, 1 ≤ dep l) {l : ι} (hl : 2 ≤ dep l) {S : ℕ}
    (hS : ∑ k, (dep k - 1) ≤ S + 1) :
    (∀ k, Function.update dep l (dep l - 1) k ≤ dep k) ∧ (∀ k, 1 ≤ Function.update dep l (dep l - 1) k) ∧
      ∑ k, (Function.update dep l (dep l - 1) k - 1) ≤ S := by
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · by_cases hk : k = l
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]
  · by_cases hk : k = l
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]; exact h0 k
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hS ⊢
    rw [Function.update_self,
      Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
    omega

theorem frob_add {S : Type} [CommRing S] (i : ι → ℕ) (x y : Pt p ι S) :
    Pt.frob i (x + y) = Pt.frob i x + Pt.frob i y := by
  funext l
  exact iterate_map_add (WittVector.frobenius (p := p) (R := S)) (i l) (x l) (y l)

omit [Fact p.Prime] in
theorem uni_coeff {A : Type} [CommRing A] (v : Var dep) : (uni p dep A v.1.1).coeff v.1.2 = X v := by
  simp only [uni, WittVector.coeff_mk, v.2, dite_true]
  rfl

variable {h : ∀ l, dep' l ≤ dep l} {φ : O K dep' →ₐ[K] O K dep}

theorem ev_map (hφ : ∀ v, φ (X v) = X (incl h v) ^ p ^ (dep v.1.1 - dep' v.1.1))
    {S : Type} [CommRing S] [Algebra K S] [CharP S p] (z : Pt p ι S) (Q : O K dep') :
    ev K dep z (φ Q) = ev K dep' (Pt.frob (fun l => dep l - dep' l) z) Q := by
  have : (ev K dep z).comp φ = ev K dep' (Pt.frob (fun l => dep l - dep' l) z) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, hφ, map_pow, ev_X, ev_X, Pt.frob, WittVector.iterate_frobenius_coeff]
    rfl
  exact DFunLike.congr_fun this Q

theorem ev_map_C_uni (R : O K dep) :
    ev K dep (Pt.map (C : O K dep →+* O (O K dep) dep) (uni p dep K)) R = C R := by
  have := map_ev (IsScalarTower.toAlgHom K (O K dep) (O (O K dep) dep)) (uni p dep K) R
  rw [ev_uni] at this
  exact this.symm

theorem cop_map [CharP K p] (hφ : ∀ v, φ (X v) = X (incl h v) ^ p ^ (dep v.1.1 - dep' v.1.1)) (Q : O K dep')
    {s : Finset (Mon dep')} (hs : (cop p dep' K Q).support ⊆ s) :
    cop p dep K (φ Q) = ∑ I ∈ s, monomial (upE p h I) (φ (D p K I Q)) := by
  rw [cop, ev_map hφ, frob_add, taylor _ _ Q hs]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hm : ev K dep' (Pt.frob (fun l => dep l - dep' l) (uni p dep (O K dep))) (monomial I 1) =
      monomial (upE p h I) 1 := by
    refine map_monomial_one (fun v => ?_) I
    rw [ev_X, Pt.frob, WittVector.iterate_frobenius_coeff, ← uni_coeff (p := p) (incl h v)]
    rfl
  rw [hm, ← ev_map hφ, ev_map_C_uni, C_mul_monomial, mul_one]

theorem map_D [CharP K p] (hφ : ∀ v, φ (X v) = X (incl h v) ^ p ^ (dep v.1.1 - dep' v.1.1)) (I : Mon dep')
    (Q : O K dep') : φ (D p K I Q) = D p K (upE p h I) (φ Q) := by
  classical
  rw [D_apply (upE p h I), cop_map hφ Q (Finset.subset_insert I _), coeff_sum,
    Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _), coeff_monomial, ite_eq_left rfl]
  intro J _ hJ
  rw [coeff_monomial, ite_eq_right ((liftExponent_injective₂ h).ne hJ)]

theorem map_mem_derivativeIdeal [CharP K p] (hφ : ∀ v, φ (X v) = X (incl h v) ^ p ^ (dep v.1.1 - dep' v.1.1)) {c : ℝ}
    {Q R : O K dep'} (hR : R ∈ DerivativeIdeal₂ p c Q) : φ R ∈ DerivativeIdeal₂ p c (φ Q) := by
  have hle : DerivativeIdeal₂ p c Q ≤ (DerivativeIdeal₂ p c (φ Q)).comap φ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, map_D hφ]
    exact D_mem (by rwa [deg_liftExponent]) _
  exact hle hR

theorem exists_map_eq [Finite ι] (hφ : ∀ v, φ (X v) = X (incl h v) ^ p ^ (dep v.1.1 - dep' v.1.1))
    {R : O K dep} {γ : ℝ} (hγ : R ∈ dEq p dep K 1 γ)
    (h0 : ∀ b ∈ R.support, ∀ w : Var dep, dep' w.1.1 ≤ w.1.2 → b w = 0)
    (hd : ∀ b ∈ R.support, ∀ w : Var dep, p ^ (dep w.1.1 - dep' w.1.1) ∣ b w) :
    ∃ Q ∈ dEq p dep' K 1 γ, φ Q = R := by
  obtain ⟨Q, hQ, hs⟩ := exists_preimage hφ (R := R) fun b hb =>
    exists_up (incl_injective h)
      (fun w hw => h0 b hb w (not_lt.1 fun hlt => hw ⟨⟨w.1, hlt⟩, rfl⟩)) fun v => hd b hb (incl h v)
  refine ⟨Q, mem_dEq.2 fun a ha => ?_, hQ⟩
  rw [← deg_liftExponent h]
  exact mem_dEq.1 hγ _ (hs a ha)

end AbcFoundations.WittJets.WittPolynomials.Elimination
