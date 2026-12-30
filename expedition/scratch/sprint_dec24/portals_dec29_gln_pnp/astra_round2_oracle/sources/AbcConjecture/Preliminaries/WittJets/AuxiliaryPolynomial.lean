module
public import AbcConjecture.Preliminaries.WittJets.ChartWeights
public import AbcConjecture.Preliminaries.WittJets.MassCount
public import AbcConjecture.Preliminaries.WittJets.SiegelLemma

@[expose] public section

noncomputable section
namespace WittJetsTheory
open MvPolynomial
open scoped Polynomial ENNReal

namespace AuxP

def lvl (n m : ℕ) : Fin n × Fin (m + 1) ↪ V n :=
  ⟨fun v => (v.1, v.2.val), fun x y h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2)⟩

def emb {n m : ℕ} (a : Mon n m) : V n →₀ ℕ :=
  Finsupp.embDomain (lvl n m) (Finsupp.equivFunOnFinite.symm a)

variable {n m : ℕ}

theorem emb_injective : Function.Injective (emb (n := n) (m := m)) := fun _ _ h =>
  Finsupp.equivFunOnFinite.symm.injective (Finsupp.embDomain_injective _ h)

theorem emb_apply (a : Mon n m) (v : Fin n × Fin (m + 1)) : emb a (v.1, v.2.val) = a v :=
  (Finsupp.embDomain_apply_self (lvl n m) _ v).trans (by simp)

theorem weight_emb (w : V n → ℕ) (a : Mon n m) : Finsupp.weight w (emb a) = a.wt w := by
  rw [Finsupp.weight_apply, emb, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
  simp [Mon.wt, smul_eq_mul]
  rfl

theorem exists_emb {d : V n →₀ ℕ} (hd : ∀ v ∈ d.support, v.2 ≤ m) : ∃ a : Mon n m, emb a = d := by
  refine ⟨fun v => d (v.1, v.2.val), ?_⟩
  ext ⟨i, j⟩
  by_cases hj : j ≤ m
  · exact emb_apply (fun v => d (v.1, v.2.val)) (i, ⟨j, Nat.lt_succ_of_le hj⟩)
  · rw [emb, Finsupp.embDomain_of_notMem_range]
    · by_contra h
      exact hj (hd _ (Finsupp.mem_support_iff.2 (Ne.symm h)))
    · rintro ⟨v, hv⟩
      apply hj
      have h2 : (v.2 : ℕ) = j := congrArg Prod.snd hv
      rw [← h2]; exact Nat.le_of_lt_succ v.2.2

theorem exists_emb_of_mem {k : Type*} [CommRing k] {Q : MvPolynomial (V n) k}
    (hQ : Q ∈ supported k {v : V n | v.2 ≤ m}) {d : V n →₀ ℕ} (hd : d ∈ Q.support) :
    ∃ a : Mon n m, emb a = d :=
  exists_emb fun v hv => by
    rw [mem_supported] at hQ
    exact hQ (Finset.mem_coe.2 ((mem_vars_iff_mem_support v).2 ⟨d, hd, hv⟩))

theorem wt_w0 (a : Mon n m) (i : Fin n) : a.wt (w0 i) = a (i, 0) := by
  rw [Mon.wt, Fintype.sum_eq_single (i, 0)]
  · simp [w0]
  · intro v hv
    have : ((v.1, v.2.val) : V n) ≠ (i, 0) := by
      intro h; apply hv; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 (Fin.ext h.2)
    simp [w0, this]

theorem wt_wdeg_eq_sum_jetTowerWeight (p : ℕ) (a : Mon n m) : a.wt (variableWeight p) = ∑ i, a.wt (jetTowerWeight p i) := by
  simp only [Mon.wt, variableWeight, jetTowerWeight]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

theorem weightedDegreeLe_monomial {k : Type*} [CommRing k] (w : V n → ℕ) (a : Mon n m) :
    WeightedDegreeLe w (a.wt w) (monomial (emb a) (1 : k)) := by
  intro d hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), weight_emb]

section Poly
variable {k : Type*} [CommRing k]

def poly (u : Mon n m →₀ k) : MvPolynomial (V n) k :=
  ∑ a ∈ u.support, monomial (emb a) (u a)

theorem coeff_poly (u : Mon n m →₀ k) (a : Mon n m) : AddMonoidAlgebra.coeff (poly u) (emb a) = u a := by
  classical
  rw [poly, coeff_sum, Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [coeff_monomial, if_neg]
    exact fun h => hb (emb_injective h)
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

theorem poly_ne {u : Mon n m →₀ k} (hu : u ≠ 0) : poly u ≠ 0 := by
  obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 hu
  intro h
  apply ha
  rw [← coeff_poly u a, h]
  simp

theorem poly_supported (u : Mon n m →₀ k) : poly u ∈ supported k {v : V n | v.2 ≤ m} := by
  refine Subalgebra.sum_mem _ fun a _ => ?_
  rw [mem_supported]
  intro v hv
  obtain ⟨d, hd, hv⟩ := (mem_vars_iff_mem_support v).1 (Finset.mem_coe.1 hv)
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), emb, Finsupp.support_embDomain,
    Finset.mem_map] at hv
  obtain ⟨w, _, rfl⟩ := hv
  exact Nat.le_of_lt_succ w.2.2

theorem coeff_map_poly (φ : MvPolynomial (V n) k →ₐ[k] MvPolynomial (V n) k) (u : Mon n m →₀ k)
    (d : V n →₀ ℕ) :
    AddMonoidAlgebra.coeff (φ (poly u)) d = u.sum fun a t => t * AddMonoidAlgebra.coeff (φ (monomial (emb a) 1)) d := by
  rw [poly, map_sum, coeff_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : monomial (emb a) (u a) = u a • monomial (emb a) (1 : k) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, coeff_smul, smul_eq_mul]

end Poly

section Cond
variable (p n m l c T : ℕ)

abbrev CLo := Σ i : Fin n, {a : Mon n m // a.wt (jetTowerWeight p i) < l * T}
abbrev CUp := Σ i : Fin n, {a : Mon n m // (l + c) * T < a.wt (jetTowerWeight p i)}
abbrev CPo := Σ (e : Fin n → ℕ) (i0 : Fin n),
  {a : Mon n m // (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (wy p i0)}
abbrev Cond := CLo p n m l T ⊕ CUp p n m l c T ⊕ CPo p n m l c T

def lev : Cond p n m l c T → ℕ
  | .inl x => x.2.1.wt (jetSigmaWeight p)
  | .inr (.inl x) => x.2.1.wt (jetSigmaWeight p)
  | .inr (.inr x) => x.2.2.1.wt (jetVariableWeight p)

def mat [Fact p.Prime] {k : Type*} [CommRing k] (Bb : Matrix (Fin n) (Fin n) (WittVector p k)) :
    Cond p n m l c T → Mon n m → k
  | .inl x, a' => AddMonoidAlgebra.coeff (ev k (act Bb (uni p k)) (monomial (emb a') 1)) (emb x.2.1)
  | .inr (.inl x), a' => AddMonoidAlgebra.coeff (ev k (act Bb (uni p k)) (monomial (emb a') 1)) (emb x.2.1)
  | .inr (.inr x), a' => AddMonoidAlgebra.coeff (ev k (act Bb (chart p x.1 x.2.1 (X : V n → MvPolynomial (V n) k))) (monomial (emb a') 1)) (emb x.2.2.1)

theorem tsum_sub (x : ℝ≥0∞) (w : V n → ℕ) (P : Mon n m → Prop) :
    ∑' a : {a : Mon n m // P a}, x ^ a.1.wt w = mass x w P := by
  rw [mass]
  exact (tsum_subtype {a | P a} (fun a => x ^ a.wt w)).trans
    (tsum_congr fun _ => rfl)

theorem tsum_lev (q : ℕ) (x : ℝ≥0∞) :
    ∑' cc : Option (Fin q) × Cond p n m l c T, x ^ lev p n m l c T cc.2 =
      ((q + 1 : ℕ) : ℝ≥0∞) *
        (∑ i : Fin n, mass (m := m) x (jetSigmaWeight p) (fun a => a.wt (jetTowerWeight p i) < l * T)
        + ∑ i : Fin n, mass (m := m) x (jetSigmaWeight p) (fun a => (l + c) * T < a.wt (jetTowerWeight p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, mass (m := m) x (jetVariableWeight p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (wy p i0))) := by
  rw [ENNReal.tsum_prod', tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [ENNReal.summable.tsum_sum ENNReal.summable, ENNReal.summable.tsum_sum ENNReal.summable,
    ← add_assoc]
  congr 1
  · congr 1
    · rw [ENNReal.tsum_sigma', tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => tsum_sub n m x (jetSigmaWeight p) _
    · rw [ENNReal.tsum_sigma', tsum_fintype]
      exact Finset.sum_congr rfl fun i _ => tsum_sub n m x (jetSigmaWeight p) _
  · rw [ENNReal.tsum_sigma']
    refine tsum_congr fun e => ?_
    rw [ENNReal.tsum_sigma', tsum_fintype]
    exact Finset.sum_congr rfl fun i _ => tsum_sub n m x (jetVariableWeight p) _

end Cond

section Main
variable {p : ℕ} [Fact p.Prime] {n m l c T : ℕ} {k : Type*} [Field k] [CharP k p]

theorem mat_le (Bb : Matrix (Fin n) (Fin n) (WittVector p k)) (cc : Cond p n m l c T)
    (a' : Mon n m) (h : mat p n m l c T Bb cc a' ≠ 0) : lev p n m l c T cc ≤ a'.wt (jetSigmaWeight p) := by
  rcases cc with x | x | x
  · have := weightedDegreeLe_act_universal Bb (weightedDegreeLe_monomial (k := k) (jetSigmaWeight p) a') _ (mem_support_iff.2 h)
    rwa [weight_emb] at this
  · have := weightedDegreeLe_act_universal Bb (weightedDegreeLe_monomial (k := k) (jetSigmaWeight p) a') _ (mem_support_iff.2 h)
    rwa [weight_emb] at this
  · have := weightedDegreeLe_act_chart Bb x.1 x.2.1 (weightedDegreeLe_monomial (k := k) (jetSigmaWeight p) a') _ (mem_support_iff.2 h)
    rwa [weight_emb] at this

variable {Bb : Matrix (Fin n) (Fin n) (WittVector p k)} {u : Mon n m →₀ k}

theorem up_of (hu : ∀ cc, (u.sum fun a t => t * mat p n m l c T Bb cc a) = 0) (i : Fin n) :
    WeightedDegreeLe (jetTowerWeight p i) ((l + c) * T) (ev k (act Bb (uni p k)) (poly u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := exists_emb_of_mem (ev_supported (uni_supported m) Bb (poly_supported u)) hd
  rw [weight_emb]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [coeff_map_poly]
  exact hu (.inr (.inl ⟨i, a, h⟩))

theorem lo_of (hu : ∀ cc, (u.sum fun a t => t * mat p n m l c T Bb cc a) = 0) (i : Fin n) :
    WeightGe (jetTowerWeight p i) (l * T) (ev k (act Bb (uni p k)) (poly u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ := exists_emb_of_mem (ev_supported (uni_supported m) Bb (poly_supported u)) hd
  rw [weight_emb]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [coeff_map_poly]
  exact hu (.inl ⟨i, a, h⟩)

theorem pole_of (hu : ∀ cc, (u.sum fun a t => t * mat p n m l c T Bb cc a) = 0)
    (e : Fin n → ℕ) (i0 : Fin n) :
    WeightedDegreeLe (wy p i0) ((l + c) * T + 2 * T * ∑ i, e i)
      (ev k (act Bb (chart p e i0 (X : V n → MvPolynomial (V n) k))) (poly u)) := by
  intro d hd
  obtain ⟨a, rfl⟩ :=
    exists_emb_of_mem (ev_supported (chart_supported m e i0) Bb (poly_supported u)) hd
  have hlo : ∀ i, l * T ≤ a (i, 0) := fun i => by
    have := weightGe_act_chart Bb e i0 i (lo_of hu i) _ hd
    rwa [weight_emb, wt_w0] at this
  rw [weight_emb]
  by_contra h
  push Not at h
  apply mem_support_iff.1 hd
  rw [coeff_map_poly]
  exact hu (.inr (.inr ⟨e, i0, a, hlo, h⟩))

end Main

end AuxP

open AuxP in
theorem exists_aux (n q : ℕ) : ∃ c : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime] (T : ℕ),
    (m + 1) * (m + 2) * p ^ m ≤ T → ∀ (k : Type) [Field k] [CharP k p]
      (B' : Fin q → Matrix (Fin n) (Fin n) (WittVector p k)),
      ∃ P, Aux B' m (l * T) ((l + c) * T) T P := by
  classical
  obtain ⟨c, hc⟩ := count n (q + 1)
  refine ⟨c, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hc l
  refine ⟨m, fun p _ T hT k _ _ B' => ?_⟩
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := exists_kernel (A := Mon n m) (C := Option (Fin q) × Cond p n m l c T)
    (k := k) (fun a => a.wt (jetSigmaWeight p)) (fun cc => lev p n m l c T cc.2) hx0 hx1
    (by rw [tsum_lev]; simpa [mass] using hx)
    (fun cc a' => mat p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => mat_le _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * mat p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * mat p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨poly u, poly_ne hu0, poly_supported u, ?_, fun b i => up_of (hsome b) i,
    fun b e i0 i => weightGe_act_chart (B' b) e i0 i (lo_of (hsome b) i),
    fun b e i0 => pole_of (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := exists_emb_of_mem (poly_supported u) hd
  have hup : ∀ i, a.wt (jetTowerWeight p i) ≤ (l + c) * T := fun i => by
    have := up_of hnone i (emb a) (by rwa [act_one, ev_uni])
    rwa [weight_emb] at this
  rw [weight_emb, wt_wdeg_eq_sum_jetTowerWeight]
  calc ∑ i, a.wt (jetTowerWeight p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => hup i
    _ = n * ((l + c) * T) := by simp

end WittJetsTheory
