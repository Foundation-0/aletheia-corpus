import Erdos1183.TreeNetwork

/-! Subtree totals and threshold crossings on finite acyclic flows.
The arguments do not require unique parentage or independence. -/

namespace Erdos1183.Tree.Flow
open Finset
open scoped Classical BigOperators

variable {V : Type*} [Fintype V] (D : Flow V)

def Acyclic : Prop := ∃ d : V → ℕ, ∀ v w, 0 < D.edge v w → d v < d w

def Below (v w : V) : Prop :=
  Relation.ReflTransGen (fun x y => 0 < D.edge x y) v w

def Closed (P : V → Prop) : Prop := ∀ v w, P v → 0 < D.edge v w → P w

theorem below_closed (v : V) : D.Closed (D.Below v) :=
  fun _ _ h e => Relation.ReflTransGen.tail h e

theorem below_self (v : V) : D.Below v v := Relation.ReflTransGen.refl

theorem out_congr {v : V} {F H : V → ℝ} (h : ∀ w, 0 < D.edge v w → F w = H w) :
    D.out F v = D.out H v := by
  refine sum_congr rfl fun w _ => ?_
  rcases (D.edge_nonneg v w).eq_or_lt with he | he
  · rw [← he,zero_mul,zero_mul]
  · rw [h _ he]

theorem out_le {v : V} {F H : V → ℝ} (h : ∀ w, 0 < D.edge v w → F w ≤ H w) :
    D.out F v ≤ D.out H v := by
  refine sum_le_sum fun w _ => ?_
  rcases (D.edge_nonneg v w).eq_or_lt with he | he
  · rw [← he,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left (h w he) he.le

theorem out_add (F H : V → ℝ) (v : V) :
    D.out (fun w => F w + H w) v = D.out F v + D.out H v := by
  simp [out,mul_add,sum_add_distrib]

theorem out_scale (a : ℝ) (F : V → ℝ) (v : V) :
    D.out (fun w => a * F w) v = a * D.out F v := by
  simp [out,mul_sum,mul_left_comm a]

variable {D} {P : V → Prop} {F H charge : V → ℝ}

theorem Acyclic.exists_subtotal (h : D.Acyclic) (charge : V → ℝ) :
    ∃ F, ∀ v, F v = charge v + D.out F v := by
  obtain ⟨d,hd⟩ := h
  let M := ∑ v, d v
  have ht : ∀ k, ∃ F, ∀ v, M < d v + k → F v = charge v + D.out F v := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => 0,fun v hv => False.elim ?_⟩
      have hu : d v ≤ M := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ v)
      omega
    | succ k ih =>
      obtain ⟨F,hF⟩ := ih
      refine ⟨fun v => charge v + D.out F v,fun v hv =>
        congrArg (charge v + ·) (D.out_congr ?_)⟩
      intro w he
      have := hd _ _ he
      exact hF w (by omega)
  obtain ⟨F,hF⟩ := ht (M+1)
  exact ⟨F,fun v => hF v (by omega)⟩

noncomputable def Acyclic.subtotal (h : D.Acyclic) (charge : V → ℝ) :=
  (h.exists_subtotal charge).choose

theorem Acyclic.subtotal_eq (h : D.Acyclic) (charge : V → ℝ) (v : V) :
    h.subtotal charge v = charge v + D.out (h.subtotal charge) v :=
  (h.exists_subtotal charge).choose_spec v

theorem Acyclic.compare (h : D.Acyclic) (hp : D.Closed P)
    (hs : ∀ v, P v → F v + D.out H v ≤ H v + D.out F v) :
    ∀ v, P v → F v ≤ H v := by
  obtain ⟨d,hd⟩ := h
  intro v hv
  by_contra! hbad
  let S := univ.filter fun u => P u ∧ H u < F u
  obtain ⟨u,hu,hmax⟩ := S.exists_max_image d
    ⟨v,mem_filter.mpr ⟨mem_univ _,hv,hbad⟩⟩
  obtain ⟨hu,hlt⟩ := (mem_filter.mp hu).2
  have h1 : D.out F u ≤ D.out H u := by
    apply D.out_le
    intro w he
    exact le_of_not_gt fun hh => (hd u w he).not_ge
      (hmax w (mem_filter.mpr ⟨mem_univ _,hp u w hu he,hh⟩))
  linarith only [hs u hu,h1,hlt]

variable {r n : V → ℝ} {stop : V → Prop} {a : ℝ}

theorem Acyclic.subtree (h : D.Acyclic) (hr : D.Rates r stop) (hp : D.Closed P)
    (hn : ∀ v, 0 ≤ n v) (hl : ∀ v, D.out n v ≤ (1+r v)*n v)
    (ha : 0 ≤ a) (hc : ∀ v, P v → charge v ≤ a * price r stop n v) :
    ∀ v, P v → h.subtotal charge v ≤ 2*a*n v := by
  let H (v : V) := a * credit r n v
  have hs : ∀ v, P v → h.subtotal charge v + D.out H v ≤ H v + D.out (h.subtotal charge) v := by
    intro v hv
    have h1 := mul_le_mul_of_nonneg_left (hr.earn hn hl v) ha
    dsimp [H]
    rw [h.subtotal_eq charge v,out_scale]
    linarith only [h1,hc v hv]
  intro v hv
  refine (h.compare hp hs v hv).trans ?_
  change a * ((2-r v) * n v) ≤ _
  rw [← mul_assoc,mul_comm 2]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_self _ (hr.low v)) ha)
    (hn v)

end Erdos1183.Tree.Flow
