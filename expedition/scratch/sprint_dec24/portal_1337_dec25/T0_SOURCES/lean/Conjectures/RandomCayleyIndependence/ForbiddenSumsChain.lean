import Conjectures.RandomCayleyIndependence.ForbiddenSumsRadix

/-!
# Forbidden sums: chain

Good chains of layers and the regularization argument producing the final hitting set (Section 4).
-/

open Finset

set_option linter.unusedSectionVars false

namespace RandomCayleyIndependence.ForbiddenSums

/-- A chain of layers of total cost `c` and depth `d`. -/
inductive Good : (H : Type) → [AddCommGroup H] → [Finite H] → ℕ → ℕ → Prop
  | triv (H : Type) [AddCommGroup H] [Finite H] (h : ∀ x : H, x = 0) : Good H 0 0
  | step (H : Type) [AddCommGroup H] [Finite H] (Q : Type) [AddCommGroup Q] [Finite Q]
      (π : H →+ Q) (hπ : Function.Surjective π) (T : ℕ → Finset Q) (κ c d : ℕ)
      (hit : ∀ e (U V : Finset Q), 2 ^ e ≤ U.card → 2 ^ e ≤ V.card → ∀ z : Q,
        ∃ u ∈ U, ∃ v ∈ V, u + v + z ∈ T e)
      (hsz : ∀ e, (T e).card * 2 ^ e ≤ Nat.card Q * 2 ^ κ)
      (hK : Good π.ker c d) : Good H (c + κ) (d + 1)

/-- Profiles of length `d` with entries at most `L`. -/
def profs (L : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | d + 1 => ((Finset.range (L + 1)) ×ˢ profs L d).image (fun t => t.1 :: t.2)

lemma mem_profs (L : ℕ) : ∀ (d : ℕ) (e : List ℕ), e ∈ profs L d ↔ e.length = d ∧ ∀ x ∈ e, x ≤ L := by
  intro d
  induction d with
  | zero => intro e; cases e <;> simp [profs]
  | succ d ih =>
    intro e
    cases e with
    | nil => simp [profs]
    | cons a l =>
      simp only [profs, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists,
        List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff, List.mem_cons,
        forall_eq_or_imp]
      constructor
      · rintro ⟨a', l', ⟨ha, hl⟩, rfl, rfl⟩
        rw [ih] at hl
        exact ⟨hl.1, by omega, hl.2⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨a, l, ⟨by omega, (ih l).2 ⟨h1, h3⟩⟩, rfl, rfl⟩

lemma profs_card_le (L : ℕ) : ∀ d, (profs L d).card ≤ (L + 1) ^ d := by
  intro d
  induction d with
  | zero => simp [profs]
  | succ d ih =>
    simp only [profs]
    calc _ ≤ ((Finset.range (L + 1)) ×ˢ profs L d).card := Finset.card_image_le
      _ = (L + 1) * (profs L d).card := by simp
      _ ≤ (L + 1) * (L + 1) ^ d := by gcongr
      _ = _ := by ring

/-- The loss from regularization. -/
def lam (L : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => 2 * (L + 1) ^ d * lam L d

/-- Decrement the first positive entry. -/
def dec : List ℕ → List ℕ
  | [] => []
  | a :: l => if a = 0 then 0 :: dec l else (a - 1) :: l

lemma dec_length : ∀ l : List ℕ, (dec l).length = l.length := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : a = 0 <;> simp [dec, h, ih]

lemma dec_sum : ∀ l : List ℕ, 1 ≤ l.sum → (dec l).sum + 1 = l.sum := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro h
    by_cases ha : a = 0
    · subst ha
      simp only [dec, ↓reduceIte, List.sum_cons, zero_add] at h ⊢
      exact ih h
    · simp only [dec, ha, ↓reduceIte, List.sum_cons]
      omega

lemma dec_le (L : ℕ) : ∀ l : List ℕ, (∀ x ∈ l, x ≤ L) → ∀ x ∈ dec l, x ≤ L := by
  intro l
  induction l with
  | nil => simp [dec]
  | cons a l ih =>
    intro h x hx
    by_cases ha : a = 0
    · subst ha
      simp only [dec, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Nat.zero_le _
      · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) x hx
    · simp only [dec, ha, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx
      · have := h a (List.mem_cons_self); omega
      · exact h x (List.mem_cons_of_mem _ hx)

/-- The four properties of a regularization and hitting family. -/
def ChainSpec (L d c : ℕ) (H : Type) [AddCommGroup H] [Finite H]
    (S : List ℕ → Finset H) (R : List ℕ → Finset H → Prop) : Prop :=
  (∀ A : Finset H, A.Nonempty → ∃ e ∈ profs L d, A.card ≤ lam L d * 2 ^ e.sum ∧ R e A) ∧
  (∀ e A B, e.length = d → R e A → R e B → ∀ z : H, ∃ u ∈ A, ∃ v ∈ B, u + v + z ∈ S e) ∧
  (∀ e A, e.length = d → R e A → 1 ≤ e.sum →
    ∃ A1 A2, A1 ⊆ A ∧ A2 ⊆ A ∧ Disjoint A1 A2 ∧ R (dec e) A1 ∧ R (dec e) A2) ∧
  (∀ e, e.length = d → (S e).card * 2 ^ e.sum ≤ Nat.card H * 2 ^ c)

lemma chain_triv (L : ℕ) (H : Type) [AddCommGroup H] [Finite H] (h : ∀ x : H, x = 0) :
    ∃ (S : List ℕ → Finset H) (R : List ℕ → Finset H → Prop), ChainSpec L 0 0 H S R := by
  classical
  have : Fintype H := Fintype.ofFinite H
  refine ⟨fun _ => univ, fun _ A => A.Nonempty, ?_, ?_, ?_, ?_⟩
  · intro A hA
    refine ⟨[], by simp [profs], ?_, hA⟩
    simp only [lam, List.sum_nil, pow_zero, mul_one]
    rw [Finset.card_le_one]
    exact fun a _ b _ => (h a).trans (h b).symm
  · intro e A B _ hA hB z
    obtain ⟨u, hu⟩ := hA
    obtain ⟨v, hv⟩ := hB
    exact ⟨u, hu, v, hv, mem_univ _⟩
  · intro e A he _ h1
    have : e = [] := List.length_eq_zero_iff.1 he
    subst this
    simp at h1
  · intro e he
    have : e = [] := List.length_eq_zero_iff.1 he
    subst this
    simp

section step

open Classical

variable {H Q : Type} [AddCommGroup H] [AddCommGroup Q] (π : H →+ Q)

open Classical in
/-- The fibre of `A` over `q`, translated into the kernel. -/
noncomputable def fib (σ : Q → H) (A : Finset H) (q : Q) : Finset ↥π.ker :=
  (A.image (fun a => a - σ q)).subtype (fun x => x ∈ π.ker)

lemma mem_fib (σ : Q → H) (A : Finset H) (q : Q) (x : ↥π.ker) :
    x ∈ fib π σ A q ↔ (x : H) + σ q ∈ A := by
  classical
  simp only [fib, Finset.mem_subtype, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, h⟩
    have : a = (x : H) + σ q := by rw [← h]; abel
    rwa [← this]
  · intro h
    exact ⟨_, h, by abel⟩

lemma fib_filter (σ : Q → H) (hσ : ∀ q, π (σ q) = q) (A : Finset H) (D : Finset Q) (q : Q)
    (hq : q ∈ D) : fib π σ (A.filter fun a => π a ∈ D) q = fib π σ A q := by
  classical
  ext x
  rw [mem_fib, mem_fib, Finset.mem_filter]
  have : π ((x : H) + σ q) = q := by
    rw [map_add, hσ, (AddMonoidHom.mem_ker.1 x.2), zero_add]
  simp [this, hq]

lemma card_fib (σ : Q → H) (hσ : ∀ q, π (σ q) = q) (A : Finset H) (q : Q) :
    (fib π σ A q).card = (A.filter fun a => π a = q).card := by
  classical
  refine Finset.card_bij (fun x _ => (x : H) + σ q) ?_ ?_ ?_
  · intro x hx
    rw [mem_fib] at hx
    rw [Finset.mem_filter]
    refine ⟨hx, ?_⟩
    rw [map_add, hσ, (AddMonoidHom.mem_ker.1 x.2), zero_add]
  · intro x _ y _ h
    exact Subtype.ext (add_right_cancel h)
  · intro a ha
    rw [Finset.mem_filter] at ha
    have hk : a - σ q ∈ π.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, ha.2, hσ, sub_self]
    refine ⟨⟨a - σ q, hk⟩, ?_, by simp⟩
    rw [mem_fib]
    simpa using ha.1

lemma card_eq_sum_fib [Fintype Q] (σ : Q → H) (hσ : ∀ q, π (σ q) = q) (A : Finset H) :
    A.card = ∑ q ∈ (Finset.univ : Finset Q), (fib π σ A q).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ) (fun a _ => Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun q _ => (card_fib π σ hσ A q).symm

/-- The new hitting family. -/
noncomputable def Snew (σ : Q → H) (T : ℕ → Finset Q) (SK : List ℕ → Finset ↥π.ker) :
    List ℕ → Finset H
  | [] => ∅
  | e1 :: es => (T e1).biUnion fun t => (SK es).image fun w : ↥π.ker => (w : H) + σ t

/-- The new regularity predicate. -/
def Rnew (σ : Q → H) (RK : List ℕ → Finset ↥π.ker → Prop) : List ℕ → Finset H → Prop
  | [], _ => False
  | e1 :: es, A => ∃ D : Finset Q, 2 ^ e1 ≤ D.card ∧ ∀ q ∈ D, RK es (fib π σ A q)

lemma step_b (σ : Q → H) (hσ : ∀ q, π (σ q) = q) (T : ℕ → Finset Q) (d : ℕ)
    (hit : ∀ e (U V : Finset Q), 2 ^ e ≤ U.card → 2 ^ e ≤ V.card → ∀ z : Q,
        ∃ u ∈ U, ∃ v ∈ V, u + v + z ∈ T e)
    (SK : List ℕ → Finset ↥π.ker) (RK : List ℕ → Finset ↥π.ker → Prop)
    (hKb : ∀ e A B, e.length = d → RK e A → RK e B → ∀ z : ↥π.ker,
      ∃ u ∈ A, ∃ v ∈ B, u + v + z ∈ SK e) :
    ∀ e A B, e.length = d + 1 → Rnew π σ RK e A → Rnew π σ RK e B → ∀ z : H,
      ∃ u ∈ A, ∃ v ∈ B, u + v + z ∈ Snew π σ T SK e := by
  classical
  intro e A B he hA hB z
  cases e with
  | nil => simp at he
  | cons e1 es =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at he
    obtain ⟨DA, hDA, hA'⟩ := hA
    obtain ⟨DB, hDB, hB'⟩ := hB
    obtain ⟨qu, hqu, qv, hqv, ht⟩ := hit e1 DA DB hDA hDB (π z)
    have hz' : σ qu + σ qv + z - σ (qu + qv + π z) ∈ π.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, map_add, map_add, hσ, hσ, hσ]
      abel
    obtain ⟨x, hx, y, hy, hxy⟩ := hKb es _ _ he (hA' qu hqu) (hB' qv hqv) ⟨_, hz'⟩
    refine ⟨(x : H) + σ qu, (mem_fib π σ A qu x).1 hx, (y : H) + σ qv,
      (mem_fib π σ B qv y).1 hy, ?_⟩
    simp only [Snew, Finset.mem_biUnion, Finset.mem_image]
    refine ⟨qu + qv + π z, ht, _, hxy, ?_⟩
    push_cast
    abel

lemma step_c (σ : Q → H) (hσ : ∀ q, π (σ q) = q) (d : ℕ)
    (RK : List ℕ → Finset ↥π.ker → Prop)
    (hKc : ∀ e A, e.length = d → RK e A → 1 ≤ e.sum →
      ∃ A1 A2, A1 ⊆ A ∧ A2 ⊆ A ∧ Disjoint A1 A2 ∧ RK (dec e) A1 ∧ RK (dec e) A2) :
    ∀ e A, e.length = d + 1 → Rnew π σ RK e A → 1 ≤ e.sum →
      ∃ A1 A2, A1 ⊆ A ∧ A2 ⊆ A ∧ Disjoint A1 A2 ∧
        Rnew π σ RK (dec e) A1 ∧ Rnew π σ RK (dec e) A2 := by
  classical
  intro e A he hA hs
  cases e with
  | nil => simp at he
  | cons e1 es =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at he
    obtain ⟨D, hD, hD'⟩ := hA
    by_cases h0 : e1 = 0
    · subst h0
      simp only [List.sum_cons, zero_add] at hs
      have hD1 : D.Nonempty := Finset.card_pos.1 (by simpa using hD)
      obtain ⟨q0, hq0⟩ := hD1
      obtain ⟨B1, B2, hB1, hB2, hdisj, hR1, hR2⟩ := hKc es _ he (hD' q0 hq0) hs
      have hinj : Function.Injective (fun x : ↥π.ker => (x : H) + σ q0) :=
        fun x y h => Subtype.ext (add_right_cancel h)
      refine ⟨B1.image fun x : ↥π.ker => (x : H) + σ q0, B2.image fun x : ↥π.ker => (x : H) + σ q0,
        ?_, ?_, (Finset.disjoint_image hinj).2 hdisj, ?_, ?_⟩
      · intro a ha
        rw [Finset.mem_image] at ha
        obtain ⟨x, hx, rfl⟩ := ha
        exact (mem_fib π σ A q0 x).1 (hB1 hx)
      · intro a ha
        rw [Finset.mem_image] at ha
        obtain ⟨x, hx, rfl⟩ := ha
        exact (mem_fib π σ A q0 x).1 (hB2 hx)
      · refine ⟨{q0}, by simp, ?_⟩
        intro q hq
        rw [Finset.mem_singleton] at hq
        subst hq
        have : fib π σ (B1.image fun x : ↥π.ker => (x : H) + σ q) q = B1 := by
          ext x
          rw [mem_fib, Finset.mem_image]
          constructor
          · rintro ⟨y, hy, h⟩
            have : y = x := Subtype.ext (add_right_cancel h)
            rwa [← this]
          · intro hx; exact ⟨x, hx, rfl⟩
        simpa [dec, this] using hR1
      · refine ⟨{q0}, by simp, ?_⟩
        intro q hq
        rw [Finset.mem_singleton] at hq
        subst hq
        have : fib π σ (B2.image fun x : ↥π.ker => (x : H) + σ q) q = B2 := by
          ext x
          rw [mem_fib, Finset.mem_image]
          constructor
          · rintro ⟨y, hy, h⟩
            have : y = x := Subtype.ext (add_right_cancel h)
            rwa [← this]
          · intro hx; exact ⟨x, hx, rfl⟩
        simpa [dec, this] using hR2
    · have hpos : 1 ≤ e1 := Nat.one_le_iff_ne_zero.2 h0
      have hdec : dec (e1 :: es) = (e1 - 1) :: es := by simp [dec, h0]
      rw [hdec]
      have h2 : 2 ^ (e1 - 1) * 2 ≤ D.card := by
        rw [← pow_succ]; rwa [Nat.sub_add_cancel hpos]
      obtain ⟨D1, hD1sub, hD1card⟩ := Finset.exists_subset_card_eq (s := D) (n := D.card / 2)
        (Nat.div_le_self _ _)
      have hD2card : D.card / 2 ≤ (D \ D1).card := by
        rw [Finset.card_sdiff_of_subset hD1sub, hD1card]; omega
      have hk : 2 ^ (e1 - 1) ≤ D.card / 2 := by
        rw [Nat.le_div_iff_mul_le (by norm_num)]; exact h2
      refine ⟨A.filter fun a => π a ∈ D1, A.filter fun a => π a ∈ D \ D1,
        Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro a h1 h2
        rw [Finset.mem_filter] at h1 h2
        exact (Finset.mem_sdiff.1 h2.2).2 h1.2
      · refine ⟨D1, by rw [hD1card]; exact hk, fun q hq => ?_⟩
        rw [fib_filter π σ hσ A D1 q hq]
        exact hD' q (hD1sub hq)
      · refine ⟨D \ D1, hk.trans hD2card, fun q hq => ?_⟩
        rw [fib_filter π σ hσ A (D \ D1) q hq]
        exact hD' q (Finset.mem_sdiff.1 hq).1

lemma step_d (σ : Q → H) (T : ℕ → Finset Q) (κ c d : ℕ)
    (hsz : ∀ e, (T e).card * 2 ^ e ≤ Nat.card Q * 2 ^ κ)
    (SK : List ℕ → Finset ↥π.ker)
    (hKd : ∀ e, e.length = d → (SK e).card * 2 ^ e.sum ≤ Nat.card ↥π.ker * 2 ^ c)
    (hcard : Nat.card ↥π.ker * Nat.card Q = Nat.card H) :
    ∀ e, e.length = d + 1 → (Snew π σ T SK e).card * 2 ^ e.sum ≤ Nat.card H * 2 ^ (c + κ) := by
  classical
  intro e he
  cases e with
  | nil => simp at he
  | cons e1 es =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at he
    have h1 : (Snew π σ T SK (e1 :: es)).card ≤ (T e1).card * (SK es).card := by
      simp only [Snew]
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ t ∈ T e1, ((SK es).image fun w : ↥π.ker => (w : H) + σ t).card
          ≤ ∑ t ∈ T e1, (SK es).card := Finset.sum_le_sum fun t _ => Finset.card_image_le
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    calc (Snew π σ T SK (e1 :: es)).card * 2 ^ (e1 :: es).sum
        ≤ ((T e1).card * (SK es).card) * 2 ^ (e1 + es.sum) := by
          rw [List.sum_cons]; exact Nat.mul_le_mul_right _ h1
      _ = ((T e1).card * 2 ^ e1) * ((SK es).card * 2 ^ es.sum) := by ring
      _ ≤ (Nat.card Q * 2 ^ κ) * (Nat.card ↥π.ker * 2 ^ c) :=
          Nat.mul_le_mul (hsz e1) (hKd es he)
      _ = (Nat.card ↥π.ker * Nat.card Q) * 2 ^ (c + κ) := by ring
      _ = _ := by rw [hcard]

lemma step_a [Finite Q] (L : ℕ) (σ : Q → H) (hσ : ∀ q, π (σ q) = q) (d : ℕ)
    (RK : List ℕ → Finset ↥π.ker → Prop)
    (hKa : ∀ A : Finset ↥π.ker, A.Nonempty →
      ∃ e ∈ profs L d, A.card ≤ lam L d * 2 ^ e.sum ∧ RK e A)
    (hQL : Nat.log 2 (Nat.card Q) ≤ L) :
    ∀ A : Finset H, A.Nonempty →
      ∃ e ∈ profs L (d + 1), A.card ≤ lam L (d + 1) * 2 ^ e.sum ∧ Rnew π σ RK e A := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  intro A hA
  have hex : ∀ q, ∃ e : List ℕ, (fib π σ A q).Nonempty →
      (e ∈ profs L d ∧ (fib π σ A q).card ≤ lam L d * 2 ^ e.sum ∧ RK e (fib π σ A q)) := by
    intro q
    by_cases h : (fib π σ A q).Nonempty
    · obtain ⟨e, h1, h2, h3⟩ := hKa _ h
      exact ⟨e, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨[], fun h' => absurd h' h⟩
  choose ee hee using hex
  set Qs : Finset Q := univ.filter fun q => (fib π σ A q).Nonempty with hQs
  set Dd : List ℕ → Finset Q := fun e => Qs.filter fun q => ee q = e with hDd
  have hmaps : ∀ q ∈ Qs, ee q ∈ profs L d := by
    intro q hq
    rw [hQs, Finset.mem_filter] at hq
    exact (hee q hq.2).1
  obtain ⟨a0, ha0⟩ := hA
  have hq0 : π a0 ∈ Qs := by
    rw [hQs, Finset.mem_filter]
    have hk : a0 - σ (π a0) ∈ π.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, hσ, sub_self]
    refine ⟨mem_univ _, ⟨⟨a0 - σ (π a0), hk⟩, ?_⟩⟩
    refine (mem_fib π σ A (π a0) ⟨_, hk⟩).2 ?_
    simpa using ha0
  have hprofne : (profs L d).Nonempty := ⟨_, hmaps _ hq0⟩
  set g : List ℕ → ℕ := fun e => (Dd e).card * 2 ^ e.sum with hg
  obtain ⟨es, hes, hmax⟩ := Finset.exists_max_image (profs L d) g hprofne
  have hDpos : 0 < (Dd es).card := by
    have h1 : g (ee (π a0)) ≤ g es := hmax _ (hmaps _ hq0)
    have h2 : 1 ≤ (Dd (ee (π a0))).card :=
      Finset.card_pos.2 ⟨π a0, by rw [hDd, Finset.mem_filter]; exact ⟨hq0, rfl⟩⟩
    have h3 : 0 < g (ee (π a0)) := by
      rw [hg]; exact Nat.mul_pos h2 (by positivity)
    by_contra h0
    have : (Dd es).card = 0 := by omega
    have h4 : g es = 0 := by simp [hg, this]
    rw [h4] at h1
    omega
  -- the count
  have hcount : A.card ≤ lam L d * ((L + 1) ^ d * g es) := by
    rw [card_eq_sum_fib π σ hσ A]
    calc ∑ q : Q, (fib π σ A q).card = ∑ q ∈ Qs, (fib π σ A q).card := by
          rw [hQs, Finset.sum_filter_of_ne]
          intro q _ h
          exact Finset.card_pos.1 (Nat.pos_of_ne_zero h)
      _ ≤ ∑ q ∈ Qs, lam L d * 2 ^ (ee q).sum := by
          refine Finset.sum_le_sum fun q hq => ?_
          rw [hQs, Finset.mem_filter] at hq
          exact (hee q hq.2).2.1
      _ = ∑ e ∈ profs L d, ∑ q ∈ Qs.filter (fun q => ee q = e), lam L d * 2 ^ (ee q).sum := by
          rw [Finset.sum_fiberwise_of_maps_to hmaps]
      _ = ∑ e ∈ profs L d, lam L d * g e := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_congr rfl (g := fun _ => lam L d * 2 ^ e.sum) (fun q hq => by
            rw [(Finset.mem_filter.1 hq).2]), Finset.sum_const, smul_eq_mul, hg]
          simp only [hDd]
          ring
      _ = lam L d * ∑ e ∈ profs L d, g e := by rw [Finset.mul_sum]
      _ ≤ lam L d * ∑ e ∈ profs L d, g es :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun e he => hmax e he)
      _ = lam L d * ((profs L d).card * g es) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ lam L d * ((L + 1) ^ d * g es) := by
          gcongr; exact profs_card_le L d
  set e1 := Nat.log 2 (Dd es).card with he1
  have hlow : 2 ^ e1 ≤ (Dd es).card := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.1 hDpos)
  have hup : (Dd es).card < 2 ^ (e1 + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hle1 : e1 ≤ L := by
    refine le_trans (Nat.log_mono_right ?_) hQL
    calc (Dd es).card ≤ (univ : Finset Q).card := Finset.card_le_univ _
      _ = Nat.card Q := by rw [Finset.card_univ, Nat.card_eq_fintype_card]
  refine ⟨e1 :: es, ?_, ?_, ?_⟩
  · rw [mem_profs]
    refine ⟨?_, ?_⟩
    · simp only [List.length_cons]
      rw [(mem_profs L d es).1 hes |>.1]
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hle1
      · exact ((mem_profs L d es).1 hes).2 x hx
  · calc A.card ≤ lam L d * ((L + 1) ^ d * g es) := hcount
      _ = lam L d * ((L + 1) ^ d * ((Dd es).card * 2 ^ es.sum)) := rfl
      _ ≤ lam L d * ((L + 1) ^ d * (2 ^ (e1 + 1) * 2 ^ es.sum)) := by
          gcongr
      _ = lam L (d + 1) * 2 ^ (e1 :: es).sum := by
          simp only [lam, List.sum_cons]
          ring
  · refine ⟨Dd es, hlow, fun q hq => ?_⟩
    rw [hDd, Finset.mem_filter] at hq
    have hq' := hq.1
    rw [hQs, Finset.mem_filter] at hq'
    have := (hee q hq'.2).2.2
    rwa [hq.2] at this

end step

/-- The regularization and hitting family of a chain. -/
theorem chain_claim (L : ℕ) : ∀ {H : Type} [AddCommGroup H] [Finite H] {c d : ℕ},
    Good H c d → Nat.log 2 (Nat.card H) ≤ L →
      ∃ (S : List ℕ → Finset H) (R : List ℕ → Finset H → Prop), ChainSpec L d c H S R := by
  intro H _ _ c d hG
  induction hG with
  | triv H h => intro _; exact chain_triv L H h
  | step H Q π hπ T κ c d hit hsz hK ih =>
    intro hL
    have hKL : Nat.log 2 (Nat.card π.ker) ≤ L :=
      le_trans (Nat.log_mono_right (Nat.card_le_card_of_injective (Subtype.val)
        Subtype.val_injective)) hL
    have hQL : Nat.log 2 (Nat.card Q) ≤ L :=
      le_trans (Nat.log_mono_right (Nat.card_le_card_of_surjective π hπ)) hL
    obtain ⟨SK, RK, hKa, hKb, hKc, hKd⟩ := ih hKL
    have hσ := Function.surjInv_eq hπ
    refine ⟨Snew π (Function.surjInv hπ) T SK, Rnew π (Function.surjInv hπ) RK,
      step_a π L _ hσ d RK hKa hQL, step_b π _ hσ T d hit SK RK hKb, step_c π _ hσ d RK hKc,
      step_d π _ T κ c d hsz SK hKd (AddSubgroup.card_ker_mul_card_of_surjective hπ)⟩

/-- **Sections 3-4, abstract form.** A single hitting set for all large sets. -/
theorem chain_final (L : ℕ) {H : Type} [AddCommGroup H] [Finite H] {c d : ℕ}
    (hG : Good H c d) (hL : Nat.log 2 (Nat.card H) ≤ L) (K : ℕ) (hK2 : 2 ≤ K) :
    ∃ S : Finset H, S.card * K ≤ Nat.card H * (2 * lam L d * (L + 1) ^ d * 2 ^ c) ∧
      ∀ A : Finset H, K ≤ A.card → ∀ z : H, ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ u + v + z ∈ S := by
  classical
  obtain ⟨S, R, ha, hb, hc, hd⟩ := chain_claim L hG hL
  have hlam : 1 ≤ lam L d := by
    clear * -
    induction d with
    | zero => simp [lam]
    | succ d ih => simp only [lam]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hpow : 1 ≤ (L + 1) ^ d * 2 ^ c := Nat.one_le_iff_ne_zero.2 (by positivity)
  by_cases hsmall : K ≤ lam L d
  · have : Fintype H := Fintype.ofFinite H
    refine ⟨univ, ?_, ?_⟩
    · rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      calc Nat.card H * K ≤ Nat.card H * (lam L d) := Nat.mul_le_mul_left _ hsmall
        _ ≤ _ := by
          apply Nat.mul_le_mul_left
          calc lam L d = 1 * lam L d * 1 := by ring
            _ ≤ 2 * lam L d * ((L + 1) ^ d * 2 ^ c) := by gcongr; omega
            _ = _ := by ring
    · intro A hA z
      have h2 : 1 < A.card := by omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 h2
      exact ⟨u, hu, v, hv, huv, mem_univ _⟩
  · push Not at hsmall
    set θ := Nat.log 2 ((K - 1) / lam L d) with hθ
    have hq : 1 ≤ (K - 1) / lam L d := by
      rw [Nat.le_div_iff_mul_le (by omega)]; omega
    have hθ1 : 2 ^ θ ≤ (K - 1) / lam L d := Nat.pow_log_le_self 2 (by omega)
    have hθ2 : (K - 1) / lam L d < 2 ^ (θ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hK3 : K ≤ lam L d * 2 ^ (θ + 1) := by
      have := (Nat.div_lt_iff_lt_mul (by omega)).1 hθ2
      rw [mul_comm]
      omega
    set F := (profs L d).filter fun f => θ ≤ f.sum with hF
    refine ⟨F.biUnion fun f => S f, ?_, ?_⟩
    · have h1 : (F.biUnion fun f => S f).card * 2 ^ θ ≤ (L + 1) ^ d * (Nat.card H * 2 ^ c) := by
        calc (F.biUnion fun f => S f).card * 2 ^ θ
            ≤ (∑ f ∈ F, (S f).card) * 2 ^ θ := Nat.mul_le_mul_right _ Finset.card_biUnion_le
          _ = ∑ f ∈ F, (S f).card * 2 ^ θ := by rw [Finset.sum_mul]
          _ ≤ ∑ f ∈ F, Nat.card H * 2 ^ c := by
              refine Finset.sum_le_sum fun f hf => ?_
              rw [hF, Finset.mem_filter] at hf
              have hlen := ((mem_profs L d f).1 hf.1).1
              calc (S f).card * 2 ^ θ ≤ (S f).card * 2 ^ f.sum :=
                    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hf.2)
                _ ≤ _ := hd f hlen
          _ = F.card * (Nat.card H * 2 ^ c) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (L + 1) ^ d * (Nat.card H * 2 ^ c) := by
              gcongr
              exact (Finset.card_filter_le _ _).trans (profs_card_le L d)
      calc (F.biUnion fun f => S f).card * K
          ≤ (F.biUnion fun f => S f).card * (lam L d * 2 ^ (θ + 1)) := Nat.mul_le_mul_left _ hK3
        _ = 2 * lam L d * ((F.biUnion fun f => S f).card * 2 ^ θ) := by ring
        _ ≤ 2 * lam L d * ((L + 1) ^ d * (Nat.card H * 2 ^ c)) := Nat.mul_le_mul_left _ h1
        _ = _ := by ring
    · intro A hA z
      have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨e, he, hAc, hRe⟩ := ha A hAne
      have hsum : θ + 1 ≤ e.sum := by
        by_contra hcon
        push Not at hcon
        have h1 : 2 ^ e.sum ≤ 2 ^ θ := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h2 : lam L d * 2 ^ θ ≤ K - 1 := by
          calc lam L d * 2 ^ θ ≤ lam L d * ((K - 1) / lam L d) := Nat.mul_le_mul_left _ hθ1
            _ ≤ K - 1 := Nat.mul_div_le _ _
        have : A.card ≤ K - 1 := le_trans hAc (le_trans (Nat.mul_le_mul_left _ h1) h2)
        omega
      have hlen := ((mem_profs L d e).1 he)
      obtain ⟨A1, A2, h1, h2, hdisj, hR1, hR2⟩ := hc e A hlen.1 hRe (by omega)
      have hdl : (dec e).length = d := by rw [dec_length]; exact hlen.1
      obtain ⟨u, hu, v, hv, huv⟩ := hb (dec e) A1 A2 hdl hR1 hR2 z
      refine ⟨u, h1 hu, v, h2 hv, ?_, ?_⟩
      · intro heq
        subst heq
        exact (Finset.disjoint_left.1 hdisj) hu hv
      · rw [Finset.mem_biUnion]
        refine ⟨dec e, ?_, huv⟩
        rw [hF, Finset.mem_filter, mem_profs]
        have := dec_sum e (by omega)
        exact ⟨⟨hdl, dec_le L e hlen.2⟩, by omega⟩

end RandomCayleyIndependence.ForbiddenSums
