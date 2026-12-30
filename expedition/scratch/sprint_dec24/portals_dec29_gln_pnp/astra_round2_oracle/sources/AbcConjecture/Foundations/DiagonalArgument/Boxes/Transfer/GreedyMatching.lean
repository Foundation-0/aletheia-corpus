module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Transfer.Involutions

@[expose] public section

namespace AbcFoundations.Diagonal.Transfer
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J ι α : Type}

lemma dep_pi {K : Type} [Fintype K] {A : ℕ} {φ : K → (ι → F) → α} (h : ∀ k, Dep A (φ k)) :
    Dep (card K * A) fun x k => φ k x := by
  choose s a b using h
  exact ⟨univ.biUnion s, card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun k _ => a k), fun x y e =>
    funext fun k => b k x y fun i h => e i (mem_biUnion.2 ⟨k, mem_univ _, h⟩)⟩

section
variable (g : ℕ → Equiv.Perm J) (ty : J → Bool → Prop)
def fr : ℕ → J → Prop
  | 0, _ => True
  | r + 1, j => fr r j ∧ ¬ (ty j false ∧ ty (g r j) true ∧ fr r (g r j)) ∧
      ¬ (ty j true ∧ ty ((g r)⁻¹ j) false ∧ fr r ((g r)⁻¹ j))
lemma fr_mono {r r' j} (h : r ≤ r') : fr g ty r' j → fr g ty r j := by
  induction h with
  | refl => exact id
  | step _ i => exact fun h => i h.1
lemma dep_fr {ty : (ι → F) → J → Bool → Prop} (h : ∀ j, Dep 2 (ty · j)) (r j) :
    Dep (2 * 6 ^ r) fun x => (ty x j, fr g (ty x) r j) := by
  induction r generalizing j with
  | zero => exact (h j).two (Dep.const (A := 0) ()) fun a _ => (a, True)
  | succ r i => exact ((i j).two ((i (g r j)).two (i ((g r)⁻¹ j)) Prod.mk) fun a b => (a.1, a.2 ∧
      ¬ (a.1 false ∧ b.1.1 true ∧ b.1.2) ∧ ¬ (a.1 true ∧ b.2.1 false ∧ b.2.2))).mono (by omega)
variable (D : ℕ)
def mv (r : Fin (D + 1)) : Equiv.Perm J := if r.1 = D then 1 else g r
def hl (y : J) (r : Fin (D + 1)) : Prop := ty ((mv g D r)⁻¹ y) false ∧ fr g ty r ((mv g D r)⁻¹ y) ∧ fr g ty r y ∧
  (r.1 ≠ D → ty y true)
variable {g ty D}
lemma not_fr_of_hl_lt {y r r'} (h : hl g ty D y r) (l : r.1 < r') (l' : r' ≤ D) :
    ¬ fr g ty r' y ∧ ¬ fr g ty r' ((mv g D r)⁻¹ y) := by
  have n : r.1 ≠ D := by omega
  simp only [hl, mv, n, ite_false] at h ⊢
  exact ⟨fun f => (fr_mono _ _ l f).2.2 ⟨h.2.2.2 n, h.1, h.2.1⟩, fun f => (fr_mono _ _ l f).2.1
    ⟨h.1, by simpa using h.2.2.2 n, by simpa using h.2.2.1⟩⟩
lemma greedyMatching_index_unique {y y' r r'} (h : hl g ty D y r) (h' : hl g ty D y' r')
    (e : y = y' ∨ (mv g D r)⁻¹ y = (mv g D r')⁻¹ y') : r = r' := by
  have := not_fr_of_hl_lt h (r' := r') (l' := r'.is_le); have := not_fr_of_hl_lt h' (r' := r) (l' := r.is_le)
  have := h.2; have := h'.2; grind
lemma not_fr {j r} (l : r ≤ D) (h : ¬ fr g ty r j) :
    ∃ s, ty j false ∧ hl g ty D (mv g D s j) s ∨ ty j true ∧ hl g ty D j s := by
  induction r with
  | zero => exact absurd trivial h
  | succ r i =>
    by_cases q : fr g ty r j
    · exact ⟨⟨r, by omega⟩, by simp [hl, mv, (Nat.lt_of_succ_le l).ne, q, fr] at h ⊢; grind⟩
    · exact i (by omega) q
end
def sel {K V : Type} [Zero V] (p : K → Prop) (v : K → V) : V := if h : ∃ k, p k then v h.choose else 0

variable [Fintype J] {Kt : Type} [Fintype Kt] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ) (e₄ : Kt ↪ Fin t)
  (e₅ : Fin n ↪ Fin t) (c : J × (Bool ⊕ Kt) → F)

def ty (j : J) (b : Bool) : Prop := c (j, .inl true) = 1 ∧ (c (j, .inl false) = 1 ↔ b = true)
def hs (y : J) : Prop := ∃ s, hl g (ty c) D y s
def org (y : J) : J := if h : hs g D c y then (mv g D h.choose)⁻¹ y else y
def fs (b : Bool) (y : J) : Prop := cond b (hl g (ty c) D y (.last D)) (ty c y true ∧ ¬ ∃ s, hl g (ty c) D y s)
def tg (y : J) : Fin t → F := Function.extend e₄ (fun i => c (y, .inr i)) 0
def ld (v : J → F) (b : Bool) (y : J) : F :=
  cond b (ind (ty c y true) * v y) (sel (hl g (ty c) D y) fun s => v ((mv g D s)⁻¹ y))
def cc (ν : Bool → J → Fin n → F) (y : J) (i : Option (Bool × Fin (t + 1))) : F :=
  i.elim (ind (ty c y true ∨ fs g D c true y)) fun i => Fin.cases (motive := fun _ => F) (ind (fs g D c i.1 y))
    (fun j => if fs g D c i.1 y then Function.extend e₅ (ν i.1 y) 0 j else ld g D c (tg e₄ c · j) i.1 y) i.2
def rn (n : ℕ) (b : Bool) (y : J) : Fin n → F := vn n (rk (fs g D c b) y)

variable {g D c}
lemma not_ty_true_of_ty_false {y} (a : ty c y false) : ¬ ty c y true := fun b => by simpa using a.2.symm.trans b.2
lemma ty_org_false {y} (h : hs g D c y) : ty c (org g D c y) false := by
  simp only [org, dif_pos h]; exact h.choose_spec.1
lemma org_injOn {y z} (h : hs g D c y) (h' : hs g D c z) (e : org g D c y = org g D c z) : y = z := by
  simp only [org, dif_pos h, dif_pos h'] at e
  rw [greedyMatching_index_unique h.choose_spec h'.choose_spec (.inr e)] at e
  exact Equiv.injective _ e
lemma exists_org_eq_of_ty_false {x} (h : ty c x false) : ∃ y, hs g D c y ∧ org g D c y = x := by
  obtain ⟨s, k⟩ : ∃ s, hl g (ty c) D (mv g D s x) s := by
    by_cases f : fr g (ty c) D x
    · exact ⟨.last D, by simp [hl, mv, h, f]⟩
    · exact (not_fr le_rfl f).imp fun s k => (k.resolve_right fun k => not_ty_true_of_ty_false h k.1).2
  have k' : hs g D c _ := ⟨s, k⟩
  exact ⟨_, k', by rw [org, dif_pos k', greedyMatching_index_unique k'.choose_spec k (.inl rfl)]; simp⟩
lemma ld_false_eq_ite (v : J → F) (y) : ld g D c v false y = if hs g D c y then v (org g D c y) else 0 := by
  by_cases h : hs g D c y
  · rw [if_pos h, org, dif_pos h]; exact dif_pos h
  · rw [if_neg h]; exact dif_neg h
lemma ld_true_eq_ite (v : J → F) (y) : ld g D c v true y = if ty c y true then v y else 0 := by
  by_cases t : ty c y true <;> simp [ld, t]
lemma fs_true (y) : fs g D c true y ↔ hs g D c y ∧ ¬ ty c y true := by
  refine ⟨fun h => ⟨⟨_, h⟩, not_ty_true_of_ty_false (by simpa [mv] using h.1)⟩, fun ⟨⟨s, h⟩, n⟩ => ?_⟩
  obtain rfl : s = .last D := Fin.ext (not_not.1 fun e => n (h.2.2.2 e))
  exact h
lemma fs_false (y) : fs g D c false y ↔ ty c y true ∧ ¬ hs g D c y := .rfl
lemma cc_none (ν : Bool → J → Fin n → F) (y) : cc g D e₄ e₅ c ν y none = 1 ↔ ty c y true ∨ hs g D c y :=
  ind_eq_one.trans (by rw [fs_true]; tauto)

structure Partner (c : J × (Bool ⊕ Kt) → F) (μ : J → J) : Prop where
  mate : ∀ y, c (y, .inl true) = 1 → Mate (fun j k => c (j, k)) y (μ y)
  role : ∀ y, c (y, .inl true) = 1 → c (y, .inl false) ≠ c (μ y, .inl false)
  uniq : ∀ y, c (y, .inl true) = 1 → ∀ z, Mate (fun j k => c (j, k)) y z → z = y ∨ z = μ y

lemma partner_exists (h : IsValidPairControl fun j k => c (j, k)) : ∃ μ, Partner c μ := by
  choose! μ m1 m2 m3 using h
  exact ⟨μ, m1, m2, m3⟩

namespace Partner
variable {μ : J → J} (h : Partner c μ)
include h
lemma ty_partner_not {y b} (a : ty c y b) : ty c (μ y) !b := by
  have two : ∀ a b : F, a ≠ b → (b = 1 ↔ ¬ a = 1) := by decide
  exact ⟨(h.mate y a.1).2.1, by rw [two _ _ (h.role y a.1), a.2]; simp⟩
lemma tag_iff {y b} (z) (a : ty c y b) (a' : ty c z (!b)) : (∀ i, c (y, .inr i) = c (z, .inr i)) ↔ z = μ y :=
  ⟨fun t => (h.uniq y a.1 z ⟨a.1, a'.1, t⟩).resolve_left (by rintro rfl; simpa using a.2.symm.trans a'.2),
    by rintro rfl; exact (h.mate y a.1).2.2⟩
lemma inv {y b} (a : ty c y b) : μ (μ y) = y :=
  ((h.tag_iff _ (h.ty_partner_not a) (by simpa)).1 fun j => ((h.tag_iff _ a (h.ty_partner_not a)).2 rfl j).symm).symm
lemma card_le (b) : #{y | ty c y b} ≤ #{y | ty c y !b} :=
  card_le_card_of_injOn μ (fun y a => by simpa using h.ty_partner_not (b := b) (by simpa using a)) fun y a z a' e => by
    rw [← h.inv (y := y) (b := b) (by simpa using a), e, h.inv (b := b) (by simpa using a')]
lemma card_fs : #{y | fs g D c true y} = #{y | fs g D c false y} := by
  have a : #{y | hs g D c y} = #{y | ty c y false} := card_bij (fun y _ => org g D c y)
    (by simpa using fun y => ty_org_false) (by simpa using fun y h z => org_injOn h) (by simpa using fun y => exists_org_eq_of_ty_false)
  have b := card_filter_add_card_filter_not (s := {y | hs g D c y}) (ty c · true)
  have b' := card_filter_add_card_filter_not (s := {y | ty c y true}) (hs g D c)
  have := h.card_le true; have := h.card_le false
  simp only [filter_filter, fs_true, fs_false, and_comm (a := hs g D c _) (b := ty c _ true), Bool.not_true,
    Bool.not_false] at *
  omega
lemma mul_card_unmatched_le_card {Q : ℕ} (hg : ∀ A B : Finset J, card J < Q * #A → card J < Q * #B → ∃ r < D, ∃ a ∈ A, g r a ∈ B) :
    Q * #{y | fs g D c true y} ≤ card J := by
  refine le_of_not_gt fun H => ?_
  obtain ⟨i, hi, x, a, b⟩ := hg _ _ H (h.card_fs ▸ H)
  have a : hl .. := (mem_filter.1 a).2
  have b := (mem_filter.1 b).2
  simp only [hl, mv, Fin.val_last, ite_true] at a
  refine (fr_mono _ _ hi a.2.1).2.1 ⟨a.1, b.1, fr_mono _ _ hi.le (by_contra fun f => ?_)⟩
  obtain ⟨s, f⟩ := not_fr le_rfl f
  exact f.elim (fun f => not_ty_true_of_ty_false f.1 b.1) fun f => b.2 ⟨s, f.2⟩
lemma wt_cc (ν : Bool → J → Fin n → F) :
    2 * wt (cc g D e₄ e₅ c ν · none) ≤ wt (fun j => c (j, .inl true)) + 2 * #{y | fs g D c true y} := by
  have a : wt (cc g D e₄ e₅ c ν · none) ≤ _ := (card_le_card fun y h => mem_union.2
    ((ind_eq_one.1 (mem_filter.1 h).2).imp (fun t => mem_filter.2 ⟨mem_univ y, t⟩)
      fun t => mem_filter.2 ⟨mem_univ y, t⟩)).trans (card_union_le {y | ty c y true} {y | fs g D c true y})
  have b : #{y | ty c y true} + #{y | ty c y false} ≤ wt fun j => c (j, .inl true) := by
    rw [← card_union_of_disjoint (disjoint_filter.2 fun y _ a b => not_ty_true_of_ty_false b a)]
    exact card_le_card fun y h => by
      simp only [mem_union, mem_filter, mem_univ, true_and] at h ⊢; exact h.elim (·.1) (·.1)
  have := h.card_le true
  simp only [Bool.not_true] at this
  omega

def Next (g : ℕ → Equiv.Perm J) (D : ℕ) (c : J × (Bool ⊕ Kt) → F) (μ : J → J) (y z : J) : Prop :=
  hs g D c y ∧ z = μ (org g D c y) ∨ ¬ hs g D c y ∧ ¬ ty c z true ∧ rk (fs g D c false) y = rk (fs g D c true) z
lemma cc_tag (hk : card J < 2 ^ n) {y z} (a : ty c y true ∨ hs g D c y) (b : ty c z true ∨ hs g D c z) :
    (∀ i, cc g D e₄ e₅ c (rn g D c n) y (some (false, i)) = cc g D e₄ e₅ c (rn g D c n) z (some (true, i))) ↔
      Next g D c μ y z := by
  have v : ∀ S j, nv (vn n (rk S j)) = rk (J := J) S j := fun S j => nv_vn_of_lt_two_pow ((card_le_univ _).trans_lt hk)
  simp only [Next, cc, Option.elim, Fin.forall_fin_succ (n := t), Fin.cases_zero, Fin.cases_succ, ld_false_eq_ite, ld_true_eq_ite,
    fs_true, fs_false]
  have := fun k : hs g D c y => h.ty_partner_not (ty_org_false k)
  have := fun k : hs g D c y => h.tag_iff z (ty_org_false k)
  by_cases p : hs g D c y <;> by_cases p' : ty c z true <;> simp only [p, p', or_false, false_or] at a b <;>
    simp [p, p', a, b, tg, ext_eq, rn, ← funext_iff (β := fun _ : Fin n => F), ← binaryValue_injective.eq_iff, v] <;> grind

theorem perm (hk : card J < 2 ^ n) : ∃ π : Equiv.Perm J, EncodesPermutation (cc g D e₄ e₅ c (rn g D c n)) π ∧ ∀ v : J → F,
    (∀ a b, Mate (fun j k => c (j, k)) a b → v a = v b) ↔ ∀ y, ld g D c v false y = ld g D c v true (π y) := by
  choose! π p1 p2 using fun y (a : ty c y true ∨ hs g D c y) =>
    show ∃ z, (ty c z true ∨ hs g D c z) ∧ Next g D c μ y z from by
      by_cases p : hs g D c y
      · exact ⟨_, .inl (h.ty_partner_not (ty_org_false p)), .inl ⟨p, rfl⟩⟩
      · obtain ⟨z, b, e⟩ := rk_surj (S := fs g D c true)
          ((rk_lt ((fs_false y).2 ⟨by tauto, p⟩)).trans_eq h.card_fs.symm)
        exact ⟨z, .inr ((fs_true z).1 b).1, .inr ⟨p, ((fs_true z).1 b).2, e.symm⟩⟩
  have t1 := fun y (k : hs g D c y) => h.ty_partner_not (ty_org_false k)
  have t3 := fun y (k : hs g D c y) => h.inv (ty_org_false k)
  obtain ⟨π', hπ⟩ : ∃ π' : Equiv.Perm J, ∀ y, π' y = if ty c y true ∨ hs g D c y then π y else y :=
    ⟨.ofBijective (fun y => if ty c y true ∨ hs g D c y then π y else y)
      (Finite.injective_iff_bijective.1 fun y z h => by
        have := p1 y; have := p1 z; have := p2 y; have := p2 z
        have := org_injOn (g := g) (D := D) (c := c) (y := y) (z := z)
        have := fs_false (g := g) (D := D) (c := c) y; have := fs_false (g := g) (D := D) (c := c) z
        have := t3 y; have := t3 z; have := rk_inj (S := fs g D c false) (i := y) (j := z)
        have := t1 y; have := t1 z
        unfold Next at *; grind), fun _ => rfl⟩
  refine ⟨π', ⟨fun y k => by rw [hπ, if_neg (mt (cc_none e₄ e₅ _ y).2 k)], fun y z a b => ?_⟩, fun v => ?_⟩
  · rw [cc_none] at a b
    have := p1 y a; have := p2 y a; have := rk_inj (S := fs g D c true) (i := z) (j := π y)
    have := fs_true (g := g) (D := D) (c := c) z; have := fs_true (g := g) (D := D) (c := c) (π y)
    rw [h.cc_tag e₄ e₅ hk a b, hπ, if_pos a]; unfold Next at *; grind
  simp only [ld_false_eq_ite, ld_true_eq_ite, hπ]
  refine ⟨fun H y => ?_, fun H y z t => ?_⟩
  · have := p2 y; have := t1 y; have := fun k : hs g D c y => H _ _ (h.mate _ (ty_org_false k).1)
    unfold Next at *; grind
  have k : ∀ y, ty c y false → v y = v (μ y) := fun y t => by
    obtain ⟨y, t', rfl⟩ := exists_org_eq_of_ty_false (g := g) (D := D) t
    have := p2 y; have := t1 y t'; have := H y
    unfold Next at *; grind
  rcases h.uniq y t.1 z t with rfl | rfl
  · rfl
  by_cases b : c (y, .inl false) = 1
  · rw [k _ (h.ty_partner_not (b := true) ⟨t.1, by simp [b]⟩), h.inv (b := true) ⟨t.1, by simp [b]⟩]
  · exact k y ⟨t.1, by simp [b]⟩
end Partner

end
end AbcFoundations.Diagonal.Transfer
