module
public import AbcConjecture.Preliminaries.WittJets.WeightFiltration

@[expose] public section

noncomputable section
namespace WittJetsTheory
open MvPolynomial
open scoped Polynomial ENNReal

namespace Iso
variable {p : ℕ} [Fact p.Prime]

def tm {S : Type*} [CommRing S] (x : S) (a : WittVector p S) : WittVector p S :=
  WittVector.mk p fun j => x ^ p ^ j * a.coeff j

theorem map_teichmullerMul {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R)
    (a : WittVector p R) : WittVector.map f (tm x a) = tm (f x) (WittVector.map f a) := by
  ext j; simp [tm, WittVector.map_coeff]

theorem teich_eq_Q {σ : Type*} (x : MvPolynomial σ ℚ) (a : WittVector p (MvPolynomial σ ℚ)) :
    WittVector.teichmuller p x * a = tm x a := by
  apply (WittVector.ghostMap.bijective_of_invertible p (MvPolynomial σ ℚ)).1
  rw [map_mul]
  ext1 n
  simp only [Pi.mul_apply, WittVector.ghostMap_apply, WittVector.ghostComponent_teichmuller]
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, tm, WittVector.coeff_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have e : (x ^ p ^ i) ^ p ^ (n - i) = x ^ p ^ n := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hi']
  rw [mul_pow, e]; ring

theorem teich_eq_Z {σ : Type*} (x : MvPolynomial σ ℤ) (a : WittVector p (MvPolynomial σ ℤ)) :
    WittVector.teichmuller p x * a = tm x a := by
  refine WittVector.map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  rw [map_mul, WittVector.map_teichmuller, map_teichmullerMul, teich_eq_Q]

theorem teich_eq {S : Type*} [CommRing S] (x : S) (a : WittVector p S) :
    WittVector.teichmuller p x * a = tm x a := by
  let f : MvPolynomial (Option ℕ) ℤ →+* S :=
    MvPolynomial.eval₂Hom (Int.castRingHom S) fun o => o.elim x a.coeff
  have hx : f (X none) = x := by simp [f]
  have ha : WittVector.map f (WittVector.mk p fun i => (X (some i) : MvPolynomial (Option ℕ) ℤ)) = a := by
    ext i; simp [f, WittVector.map_coeff]
  have := congrArg (WittVector.map f)
    (teich_eq_Z (p := p) (X none : MvPolynomial (Option ℕ) ℤ) (WittVector.mk p fun i => X (some i)))
  rwa [map_mul, WittVector.map_teichmuller, map_teichmullerMul, hx, ha] at this

end Iso

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : Fil S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

theorem teich_mul_coeff (x : S) (a : WittVector p S) (j : ℕ) :
    (WittVector.teichmuller p x * a).coeff j = x ^ p ^ j * a.coeff j := by
  rw [Iso.teich_eq]; simp [Iso.tm]

namespace Iso
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]

def rees (Φ : Fil S) : Subring (LaurentPolynomial S) where
  carrier := {f | ∀ x, f.coeff x ∈ Φ.F x}
  mul_mem' {f g} hf hg x := by
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    refine AddSubgroup.sum_mem _ fun h _ => ?_
    have := Φ.mul (hf h) (hg (-h + x))
    rwa [add_neg_cancel_left] at this
  one_mem' x := by
    have e : (1 : LaurentPolynomial S) = AddMonoidAlgebra.single 0 1 := rfl
    rw [e, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; exact Φ.one
    · exact zero_mem _
  add_mem' {f g} hf hg x := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_mem (hf x) (hg x)
  zero_mem' x := by simp
  neg_mem' {f} hf x := by
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]; exact neg_mem (hf x)

theorem single_mem_rees {Φ : Fil S} (x : ℤ) (s : S) :
    AddMonoidAlgebra.single x s ∈ rees Φ ↔ s ∈ Φ.F x := by
  constructor
  · intro h; have := h x
    rwa [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this
  · intro h y
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with e
    · subst e; exact h
    · exact zero_mem _

def WittSubring₂ (A : Subring S) : Subring (WittVector p S) := (WittVector.map A.subtype).range

theorem mem_wittSubring {A : Subring S} {w : WittVector p S} : w ∈ WittSubring₂ A ↔ ∀ j, w.coeff j ∈ A := by
  constructor
  · rintro ⟨v, rfl⟩ j; rw [WittVector.map_coeff]; exact (v.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨w.coeff j, h j⟩, ?_⟩
    ext j; simp [WittVector.map_coeff]

def tw (γ : ℤ) (c : WittVector p S) : WittVector p (LaurentPolynomial S) :=
  WittVector.teichmuller p (LaurentPolynomial.T γ) * WittVector.map LaurentPolynomial.C c

theorem tw_mem {Φ : Fil S} {γ : ℤ} {c : WittVector p S} :
    tw γ c ∈ WittSubring₂ (rees Φ) ↔ ∀ j, c.coeff j ∈ Φ.F (γ * (p : ℤ) ^ j) := by
  rw [mem_wittSubring]
  refine forall_congr' fun j => ?_
  rw [tw, teich_mul_coeff, WittVector.map_coeff, LaurentPolynomial.T_pow, mul_comm,
    ← LaurentPolynomial.single_eq_C_mul_T, single_mem_rees]
  have e : ((p ^ j : ℕ) : ℤ) * γ = γ * (p : ℤ) ^ j := by push_cast; ring
  rw [e]

theorem tw_add (γ : ℤ) (c d : WittVector p S) : tw γ (c + d) = tw γ c + tw γ d := by
  simp [tw, mul_add]

theorem tw_neg (γ : ℤ) (c : WittVector p S) : tw γ (-c) = -tw γ c := by
  rw [tw, tw, map_neg, mul_neg]

theorem tw_mul (γ δ : ℤ) (c d : WittVector p S) : tw (γ + δ) (c * d) = tw γ c * tw δ d := by
  simp only [tw, map_mul, LaurentPolynomial.T_add]; ring

def tr (m : ℕ) (a : WittVector p S) : WittVector p S :=
  WittVector.mk p fun j => if j ≤ m then a.coeff j else 0

theorem tr_coeff {m j : ℕ} (a : WittVector p S) (h : j ≤ m) : (tr m a).coeff j = a.coeff j := by
  simp [tr, h]

theorem tw_tr {Φ : Fil S} {γ : ℤ} {m : ℕ} {a : WittVector p S} (h : ComponentsInFiltration Φ γ m a) :
    tw γ (tr m a) ∈ WittSubring₂ (rees Φ) := by
  rw [tw_mem]; intro j
  simp only [tr, WittVector.coeff_mk]
  split_ifs with hj
  · exact h j hj
  · exact zero_mem _

theorem of_tw {Φ : Fil S} {γ : ℤ} {m : ℕ} {c a : WittVector p S} (h : tw γ c ∈ WittSubring₂ (rees Φ))
    (e : ∀ j ≤ m, a.coeff j = c.coeff j) : ComponentsInFiltration Φ γ m a := fun j hj => by
  rw [e j hj]; exact tw_mem.1 h j

end Iso

open Iso

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : Fil S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

theorem truncate_eq_iff : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b ↔
    ∀ j ≤ m, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff ⟨j, by omega⟩) h
    simpa [TruncatedWittVector.coeff_truncate] using this
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact h i (by omega)

namespace Iso
theorem trunc_eq {m : ℕ} {a b : WittVector p S} (h : ∀ j ≤ m, a.coeff j = b.coeff j) :
    WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b := truncate_eq_iff.2 h
theorem tr_trunc (m : ℕ) (a : WittVector p S) :
    WittVector.truncate (m + 1) (tr m a) = WittVector.truncate (m + 1) a :=
  trunc_eq fun j hj => tr_coeff a hj
end Iso

set_option linter.unusedSectionVars false
theorem ComponentsInFiltration.zero : ComponentsInFiltration Φ γ m (0 : WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]; exact zero_mem _

theorem ComponentsInFiltration.one : ComponentsInFiltration Φ 0 m (1 : WittVector p S) := fun j _ => by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.one_coeff_zero]; simpa using Φ.one
  · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj]; exact zero_mem _

theorem ComponentsInFiltration.of_eq (ha : ComponentsInFiltration Φ γ m a) (e : γ = δ) : ComponentsInFiltration Φ δ m a := e ▸ ha

theorem ComponentsInFiltration.add (ha : ComponentsInFiltration Φ γ m a) (hb : ComponentsInFiltration Φ γ m b) : ComponentsInFiltration Φ γ m (a + b) := by
  refine of_tw (c := tr m a + tr m b) ?_ ?_
  · rw [tw_add]; exact add_mem (tw_tr ha) (tw_tr hb)
  · refine truncate_eq_iff.1 ?_
    rw [map_add, map_add, tr_trunc, tr_trunc]

theorem ComponentsInFiltration.neg (ha : ComponentsInFiltration Φ γ m a) : ComponentsInFiltration Φ γ m (-a) := by
  refine of_tw (c := -tr m a) ?_ ?_
  · rw [tw_neg]; exact neg_mem (tw_tr ha)
  · refine truncate_eq_iff.1 ?_
    rw [map_neg, map_neg, tr_trunc]

theorem ComponentsInFiltration.mul (ha : ComponentsInFiltration Φ γ m a) (hb : ComponentsInFiltration Φ δ m b) : ComponentsInFiltration Φ (γ + δ) m (a * b) := by
  refine of_tw (c := tr m a * tr m b) ?_ ?_
  · rw [tw_mul]; exact mul_mem (tw_tr ha) (tw_tr hb)
  · refine truncate_eq_iff.1 ?_
    rw [map_mul, map_mul, tr_trunc, tr_trunc]

theorem ComponentsInFiltration.pow (ha : ComponentsInFiltration Φ γ m a) (r : ℕ) : ComponentsInFiltration Φ (r * γ) m (a ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact ComponentsInFiltration.one.of_eq (by simp)
  | succ r ih => rw [pow_succ]; exact (ih.mul ha).of_eq (by push_cast; ring)

theorem ComponentsInFiltration.sum {ι : Type*} {t : Finset ι} {c : ι → WittVector p S} (h : ∀ i ∈ t, ComponentsInFiltration Φ γ m (c i)) :
    ComponentsInFiltration Φ γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ComponentsInFiltration.zero
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem ComponentsInFiltration.teich {x : S} (hx : x ∈ Φ.F γ) : ComponentsInFiltration Φ γ m (WittVector.teichmuller p x) := fun j _ => by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.teichmuller_coeff_zero]; simpa using hx
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj]; exact zero_mem _

theorem ComponentsInFiltration.mono (hm : Monotone Φ.F) (ha : ComponentsInFiltration Φ γ m a) (h : γ ≤ δ) : ComponentsInFiltration Φ δ m a :=
  fun j hj => hm (mul_le_mul_of_nonneg_right h (by positivity)) (ha j hj)

theorem ComponentsInFiltration.cst {k : Type*} [CommRing k] [Algebra k S] (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0)
    (c : WittVector p k) : ComponentsInFiltration Φ 0 m (cst p k S c) := fun j _ => by
  rw [WittJetsTheory.cst, WittVector.map_coeff, zero_mul]; exact hk _

theorem ComponentsInFiltration.act {n : ℕ} {k : Type*} [CommRing k] [Algebra k S]
    (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0) (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z : Fin n → WittVector p S} (hz : ∀ i, ComponentsInFiltration Φ γ m (z i)) (i : Fin n) :
    ComponentsInFiltration Φ γ m (act B z i) := by
  simp only [WittJetsTheory.act, Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact ComponentsInFiltration.sum fun l _ => ((ComponentsInFiltration.cst hk (B i l)).mul (hz l)).of_eq (zero_add γ)

namespace Iso
theorem high_add {x y : WittVector p S} {j : ℕ} (hx : ∀ l < j, x.coeff l = 0)
    (hy : ∀ l < j, y.coeff l = 0) :
    (∀ l < j, (x + y).coeff l = 0) ∧ (x + y).coeff j = x.coeff j + y.coeff j := by
  obtain ⟨u, rfl⟩ : ∃ u, x = WittVector.verschiebung^[j] u := ⟨_, WittVector.eq_iterate_verschiebung hx⟩
  obtain ⟨v, rfl⟩ : ∃ v, y = WittVector.verschiebung^[j] v := ⟨_, WittVector.eq_iterate_verschiebung hy⟩
  rw [← iterate_map_add]
  refine ⟨fun l hl => WittVector.iterate_verschiebung_coeff_eq_zero _ hl, ?_⟩
  have h1 := WittVector.iterate_verschiebung_coeff (u + v) j 0
  have h2 := WittVector.iterate_verschiebung_coeff u j 0
  have h3 := WittVector.iterate_verschiebung_coeff v j 0
  simp only [zero_add] at h1 h2 h3
  rw [h1, h2, h3, WittVector.add_coeff_zero]
end Iso

theorem carry_mem (A : Subring S) (j : ℕ) (ha : ∀ l < j, a.coeff l ∈ A) (hb : ∀ l < j, b.coeff l ∈ A) :
    (a + b).coeff j - a.coeff j - b.coeff j ∈ A := by
  classical
  let P : ℕ → Prop := fun l => l < j
  have sel : ∀ (Q : ℕ → Prop) [DecidablePred Q] (x : WittVector p S) (l : ℕ),
      (WittVector.select Q x).coeff l = if Q l then x.coeff l else 0 := by
    intro Q _ x l; simp [WittVector.select]
  set c := WittVector.select P a + WittVector.select P b with hc
  have hcA : ∀ l, c.coeff l ∈ A := by
    have : c ∈ WittSubring₂ A := by
      refine add_mem (mem_wittSubring.2 fun l => ?_) (mem_wittSubring.2 fun l => ?_) <;>
      · rw [sel]; split_ifs with h
        · first | exact ha l h | exact hb l h
        · exact zero_mem _
    exact mem_wittSubring.1 this
  set a2 := WittVector.select (fun i => ¬P i) a
  set b2 := WittVector.select (fun i => ¬P i) b
  set c2 := WittVector.select (fun i => ¬P i) c
  have hi : ∀ (x : WittVector p S), ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl; rw [sel]; simp [P, hl]
  have e : a + b = WittVector.select P c + (c2 + (a2 + b2)) := by
    have ea : WittVector.select P a + a2 = a := WittVector.select_add_select_not P a
    have eb : WittVector.select P b + b2 = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -ea - eb
  have hab := Iso.high_add (hi a) (hi b)
  have hcab := Iso.high_add (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · rw [sel, if_neg (lt_irrefl j)]
    have h1 : c2.coeff j = c.coeff j := by rw [sel]; simp [P]
    have h2 : a2.coeff j = a.coeff j := by rw [sel]; simp [P]
    have h3 : b2.coeff j = b.coeff j := by rw [sel]; simp [P]
    rw [h1, h2, h3]
    convert hcA j using 1; ring
  · intro l
    by_cases hl : l < j
    · exact Or.inr (hcab.1 l hl)
    · left; rw [sel, if_neg hl]

end WittJetsTheory
