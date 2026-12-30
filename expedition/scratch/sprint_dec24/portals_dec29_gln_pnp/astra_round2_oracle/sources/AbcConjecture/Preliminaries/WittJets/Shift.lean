module
public import AbcConjecture.Preliminaries.WittJets.Evaluation
public import AbcConjecture.Preliminaries.WittJets.Kernel
public import AbcConjecture.Preliminaries.WittJets.GhostRecursion

@[expose] public section

noncomputable section
namespace WittJetsTheory
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

namespace ShiftAux

theorem wittVector_map_map {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (f : B →+* C) (g : A →+* B)
    (x : WittVector p A) : WittVector.map f (WittVector.map g x) = WittVector.map (f.comp g) x := by
  ext j; simp

theorem wittVector_map_eq_self {A : Type*} [CommRing A] (f : A →+* A) (hf : ∀ x, f x = x) (x : WittVector p A) :
    WittVector.map f x = x := by
  ext j; simp [hf]

theorem coeff_zero_shift (i : Fin n) (P : MvPolynomial (V n) k) : (shift p k i P).coeff 0 = P := by
  let φ : (MvPolynomial (V n) k)[X] →ₐ[k] MvPolynomial (V n) k :=
    (Polynomial.aeval (0 : MvPolynomial (V n) k)).restrictScalars k
  have h := map_ev φ (fun i' => WittVector.map Polynomial.C (uni p k i') +
    if i' = i then WittVector.teichmuller p Polynomial.X else 0) P
  have e : (fun i' => WittVector.map (φ : _ →+* _) (WittVector.map Polynomial.C (uni p k i') +
      if i' = i then WittVector.teichmuller p Polynomial.X else 0)) = uni p k := by
    funext i'
    rw [map_add, wittVector_map_map, wittVector_map_eq_self]
    · split_ifs <;> simp [φ, WittVector.map_teichmuller]
    · intro x; simp [φ]
  rw [e, ev_uni] at h
  rw [Polynomial.coeff_zero_eq_eval_zero]
  refine Eq.trans ?_ h
  simp only [φ, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval]; rfl

end ShiftAux

theorem constantCoeff_trans (z : Fin n → WittVector p k) (P : MvPolynomial (V n) k) :
    constantCoeff (trans z P) = ev k z P := by
  let ψ : MvPolynomial (V n) k →ₐ[k] k := MvPolynomial.aeval (R := k) (fun _ : V n => (0 : k))
  have h := map_ev ψ (fun i => cst p k _ (z i) + uni p k i) P
  have e : (fun i => WittVector.map (ψ : MvPolynomial (V n) k →+* k)
      (cst p k _ (z i) + uni p k i)) = z := by
    funext i
    rw [map_add, map_cst]
    have : WittVector.map (ψ : MvPolynomial (V n) k →+* k) (uni p k i) = 0 := by
      ext j; simp [uni, ψ]
    rw [this, add_zero]
    exact ShiftAux.wittVector_map_eq_self _ (fun x => rfl) _
  rw [e] at h
  rw [← h, trans]
  simp [ψ]

theorem comm_trans (z : Fin n → WittVector p k) : Comm (fun i => shift p k i) (trans z) := by
  intro i P a
  have key : Polynomial.mapAlgHom (trans z) (shift p k i P) = shift p k i (trans z P) := by
    conv_lhs => rw [shift, map_ev]
    conv_rhs => rw [trans, map_ev]
    refine congrArg (fun z => ev k z P) ?_
    funext i'
    have h1 : WittVector.map ((Polynomial.mapAlgHom (trans z) : _ →ₐ[k] _) : _ →+* _)
        (WittVector.map Polynomial.C (uni p k i')) =
        WittVector.map Polynomial.C (cst p k _ (z i') + uni p k i') := by
      rw [ShiftAux.wittVector_map_map, ← map_uni (k := k) (fun i => cst p k _ (z i) + uni p k i) i',
        ShiftAux.wittVector_map_map]
      exact congrArg (fun f => WittVector.map f _) (RingHom.ext fun x => by simp; rfl)
    have h2 : WittVector.map ((shift p k i : _ →ₐ[k] _) : _ →+* _) (uni p k i') =
        WittVector.map Polynomial.C (uni p k i') +
          if i' = i then WittVector.teichmuller p Polynomial.X else 0 := by
      rw [shift, map_uni]
    have h3 : WittVector.map Polynomial.C (cst p k (MvPolynomial (V n) k) (z i')) =
        cst p k (MvPolynomial (V n) k)[X] (z i') := by
      rw [cst, cst, ShiftAux.wittVector_map_map]; congr 1
    rw [map_add, map_add, h1, map_cst, h2, map_add, h3]
    split_ifs
    · rw [WittVector.map_teichmuller]; simp; ring
    · simp
  have := congrArg (fun G => G.coeff a) key
  simpa [Polynomial.coeff_map] using this

theorem tri_trans (z : Fin n → WittVector p k) : Tri jetVariableRank (trans z) := by
  rintro ⟨i, j⟩
  let A := (supported k {u : V n | jetVariableRank u < jetVariableRank ((i, j) : V n)}).toSubring
  have hlt : ∀ l < j, jetVariableRank ((i, l) : V n) < jetVariableRank ((i, j) : V n) := by
    intro l hl; have := i.isLt; simp only [jetVariableRank]; nlinarith
  have hc : ∀ l, (cst p k (MvPolynomial (V n) k) (z i)).coeff l ∈ A := fun l => by
    simp only [cst, WittVector.map_coeff]; exact Subalgebra.algebraMap_mem _ _
  have hu : ∀ l < j, (uni p k i).coeff l ∈ A := fun l hl => by
    simp only [uni, WittVector.coeff_mk]; exact (X_mem_supported).2 (hlt l hl)
  have hcar := carry_mem A j (fun l _ => hc l) hu
  have e : trans z (X ((i, j) : V n)) = (cst p k _ (z i) + uni p k i).coeff j := by
    simp [trans, ev_X]
  rw [e]
  have hX : (uni p k i).coeff j = X (i, j) := by simp [uni]
  have e2 : (cst p k _ (z i) + uni p k i).coeff j - X (i, j) =
      ((cst p k _ (z i) + uni p k i).coeff j - (cst p k _ (z i)).coeff j - (uni p k i).coeff j) +
        (cst p k _ (z i)).coeff j := by rw [hX]; ring
  rw [e2]; exact A.add_mem hcar (hc j)

namespace ShiftAux

theorem shift_X (i : Fin n) (v : V n) : shift p k i (X v) =
    (WittVector.map Polynomial.C (uni p k v.1) +
      if v.1 = i then WittVector.teichmuller p Polynomial.X else 0).coeff v.2 := by
  simp [shift, ev_X]

theorem coeff_map_C_universal (i : Fin n) (j : ℕ) :
    (WittVector.map Polynomial.C (uni p k i)).coeff j = Polynomial.C (X (i, j)) := by
  simp [uni]

theorem teichX_coeff_mem (s : Set (V n)) (l a : ℕ) :
    ((WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])).coeff l).coeff a ∈
      supported k s := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [WittVector.teichmuller_coeff_zero, Polynomial.coeff_X]
    split_ifs
    exacts [Subalgebra.one_mem _, Subalgebra.zero_mem _]
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hl]; simp

theorem supp (i : Fin n) (v : V n) (a : ℕ) :
    (shift p k i (X v)).coeff a ∈ supported k {u | jetVariableRank u ≤ jetVariableRank v} := by
  obtain ⟨i', j⟩ := v
  rw [shift_X]
  by_cases h : i' = i
  · subst h
    simp only [if_true]
    let s : Set (V n) := {u | jetVariableRank u < jetVariableRank ((i', j) : V n)}
    let B := Polynomial.liftsRing ((supported k s).toSubring.subtype)
    have memB : ∀ G : (MvPolynomial (V n) k)[X], (∀ a, G.coeff a ∈ supported k s) → G ∈ B := by
      intro G hG
      rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts]
      intro a; exact ⟨⟨_, hG a⟩, rfl⟩
    have ofB : ∀ G ∈ B, ∀ a, G.coeff a ∈ supported k s := by
      intro G hG a
      rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts] at hG
      obtain ⟨⟨x, hx⟩, e⟩ := hG a
      rw [← e]; exact hx
    have hlt : ∀ l < j, jetVariableRank ((i', l) : V n) < jetVariableRank ((i', j) : V n) := by
      intro l hl; have := i'.isLt; simp only [jetVariableRank]; nlinarith
    have ha : ∀ l < j, (WittVector.map Polynomial.C (uni p k i')).coeff l ∈ B := by
      intro l hl; apply memB; intro a
      rw [coeff_map_C_universal, Polynomial.coeff_C]
      split_ifs
      exacts [(X_mem_supported).2 (hlt l hl), Subalgebra.zero_mem _]
    have hb : ∀ l < j, (WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])).coeff l ∈ B :=
      fun l _ => memB _ fun a => teichX_coeff_mem s l a
    have hcar := ofB _ (carry_mem B j ha hb) a
    have hmono : supported k s ≤ supported k {u | jetVariableRank u ≤ jetVariableRank ((i', j) : V n)} :=
      supported_mono fun u (hu : jetVariableRank u < _) => show jetVariableRank u ≤ _ from le_of_lt hu
    set x := WittVector.map Polynomial.C (uni p k i')
    set y := WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])
    have e : (x + y).coeff j = ((x + y).coeff j - x.coeff j - y.coeff j) + x.coeff j + y.coeff j := by
      ring
    rw [e, Polynomial.coeff_add, Polynomial.coeff_add]
    refine Subalgebra.add_mem _ (Subalgebra.add_mem _ (hmono (by simpa using hcar)) ?_)
      (teichX_coeff_mem _ j a)
    rw [coeff_map_C_universal, Polynomial.coeff_C]
    split_ifs
    exacts [(X_mem_supported).2 (show jetVariableRank _ ≤ jetVariableRank _ from le_rfl), Subalgebra.zero_mem _]
  · simp only [h, if_false, add_zero, coeff_map_C_universal, Polynomial.coeff_C]
    split_ifs
    exacts [(X_mem_supported).2 (show jetVariableRank _ ≤ jetVariableRank _ from le_rfl), Subalgebra.zero_mem _]

end ShiftAux

namespace ShiftAux

def gFil (σ : Type*) (w : σ → ℕ) : Fil (MvPolynomial σ k)[X] where
  F x := { carrier := {G | ∀ a, ∀ c ∈ (G.coeff a).support, ((Finsupp.weight w c + a : ℕ) : ℤ) = x}
           zero_mem' := fun a c hc => by simp at hc
           add_mem' := fun {G H} hG hH a c hc => by
             classical
             rw [Polynomial.coeff_add] at hc
             rcases Finset.mem_union.mp (support_add hc) with h | h
             exacts [hG a c h, hH a c h]
           neg_mem' := fun {G} hG a c hc => hG a c (by simpa using hc) }
  one := by
    intro a c hc
    rw [Polynomial.coeff_one] at hc
    split_ifs at hc with h
    · subst h; rw [← C_1] at hc; rw [WtAux.mem_support_C hc]; simp
    · simp at hc
  mul := by
    intro x y G H hG hH a c hc
    classical
    rw [Polynomial.coeff_mul] at hc
    obtain ⟨⟨b, d⟩, hbd, hc'⟩ := Finset.mem_biUnion.mp (support_sum hc)
    obtain ⟨c1, h1, c2, h2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hc')
    have hbd' : b + d = a := by simpa using hbd
    have e1 := hG b c1 h1
    have e2 := hH d c2 h2
    rw [← e1, ← e2, map_add, ← hbd']; push_cast; ring

theorem mem_gFil {σ : Type*} {w : σ → ℕ} {x : ℤ} {G : (MvPolynomial σ k)[X]} :
    G ∈ (gFil σ w).F x ↔ ∀ a, ∀ c ∈ (G.coeff a).support, ((Finsupp.weight w c + a : ℕ) : ℤ) = x :=
  Iff.rfl

theorem hom (i : Fin n) (v : V n) (a : ℕ) :
    ∀ c ∈ ((shift p k i (X v)).coeff a).support, Finsupp.weight (variableWeight p) c + a = variableWeight p v := by
  let Φ := gFil (k := k) (V n) (variableWeight p)
  have hx : ComponentsInFiltration Φ 1 v.2 (WittVector.map Polynomial.C (uni p k v.1)) := by
    intro j _
    rw [coeff_map_C_universal, mem_gFil]
    intro a c hc
    rw [Polynomial.coeff_C] at hc
    split_ifs at hc with h
    · subst h; rw [WtAux.mem_support_X hc, WtAux.weight_single_one]; simp [variableWeight]
    · simp at hc
  have hy : ComponentsInFiltration Φ 1 v.2 (if v.1 = i then WittVector.teichmuller p
      (Polynomial.X : (MvPolynomial (V n) k)[X]) else 0) := by
    split_ifs
    · apply ComponentsInFiltration.teich
      rw [mem_gFil]
      intro a c hc
      rw [Polynomial.coeff_X] at hc
      split_ifs at hc with h
      · subst h; rw [← C_1] at hc; rw [WtAux.mem_support_C hc]; simp
      · simp at hc
    · exact ComponentsInFiltration.zero
  have := (hx.add hy) v.2 le_rfl
  rw [← shift_X, mem_gFil] at this
  intro c hc
  have h := this a c hc
  simp only [one_mul] at h
  exact_mod_cast h

def der (i : Fin n) : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k) where
  toFun P := (shift p k i P).coeff 1
  map_add' P Q := by simp
  map_smul' c P := by simp
  map_one_eq_zero' := by simp [Polynomial.coeff_one]
  leibniz' P Q := by
    show (shift p k i (P * Q)).coeff 1 = P • (shift p k i Q).coeff 1 + Q • (shift p k i P).coeff 1
    rw [map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [coeff_zero_shift, smul_eq_mul]
    ring

theorem der_apply (i : Fin n) (P : MvPolynomial (V n) k) :
    der (p := p) i P = (shift p k i P).coeff 1 := rfl

end ShiftAux

theorem shifts_witt [CharP k p] [PerfectRing k p] :
    Shifts (variableWeight p) (jetVariableRank (n := n)) (fun i => shift p k i) where
  w_pos v := pow_pos (Fact.out : p.Prime).pos _
  rk_inj := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    change a * n + i = b * n + j at h
    have hi := i.isLt; have hj := j.isLt
    have h1 : a = b := by
      have : (a * n + i) / n = (b * n + j) / n := congrArg (· / n) h
      rwa [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add,
        Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add] at this
    subst h1
    have : (i : ℕ) = j := by omega
    exact Prod.ext (Fin.ext this) rfl
  zero i P := ShiftAux.coeff_zero_shift i P
  hom i v a := ShiftAux.hom i v a
  supp i v a := ShiftAux.supp i v a
  ker F hF := by
    by_contra hall
    push Not at hall
    apply not_irreducible_of_pderiv (p := p) _ hF
    rintro ⟨i, j⟩
    refine pderiv_eq_zero_of_der i (ShiftAux.der (p := p) i) ?_ ?_ ?_ (hall i) j
    · intro v hv
      rw [ShiftAux.der_apply, ShiftAux.shift_X]
      simp [hv]
    · rw [ShiftAux.der_apply, ShiftAux.shift_X]
      simp [WittVector.add_coeff_zero]
    · intro j hj
      have h := ghost_rec (uni p k i) j hj
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [ShiftAux.der_apply, ShiftAux.shift_X]
      simp [uni]

end WittJetsTheory
