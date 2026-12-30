module

public import AbcConjecture.Foundations.Spectral.ExtensionModOne
public import AbcConjecture.Foundations.Spectral.Extension

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

namespace PFun
variable {P : Type} (F : PFun P)

def InClass (O : Option ThresholdClass) (F : PFun P) : Prop := ∀ O' ∈ O, F.Mod O'

private theorem InClass.comap {Q : Type} {O : Option ThresholdClass} {F : PFun P} (hF : F.InClass O) (f : Q → P) :
    (F.comap f).InClass O := fun O' h => Mod.comap (hF O' h) f

private theorem ext_inClass {Z Ω : Type} [Fintype Ω] {O : Option ThresholdClass} (hF : F.InClass O) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : PFun (P ⊕ Z), G.InClass O ∧ G.comap Sum.inl = F ∧
      ∀ a b, G.d a b ≤ ∑ ω, w ω * F.d (Sum.elim id (σ ω) a) (Sum.elim id (σ ω) b) := by
  have ext : ∃ G : PFun (P ⊕ Z), G.InClass O ∧ G.comap Sum.inl = F ∧
      ∀ x : Placed (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.comap (Sum.elim id (σ ω))).val x := by
    cases O with
    | none => exact (F.ext_random w hw hw1 σ).imp fun _ h => ⟨by simp [InClass], h⟩
    | some O =>
      exact (F.ext_random_mod O (hF O rfl) w hw hw1 σ).imp fun _ h => ⟨fun _ e => Option.some.inj e ▸ h.1, h.2⟩
  obtain ⟨G, hG, hold, hle⟩ := ext
  refine ⟨G, hG, hold, fun a b => ?_⟩
  refine (div_le_div_of_nonneg_right (hle (at' (unitOn (A := Bool) univ) ![a, b]))
    (Real.log_nonneg one_le_two)).trans_eq ?_
  rw [sum_div]
  refine sum_congr rfl fun ω _ => ?_
  rw [mul_div_assoc, ← F.comap_d]
  rfl

private noncomputable def coin (N : ℕ) (ω : Fin N) (z : P × P × ℝ) : P :=
  if ω.val < ⌈z.2.2 * N⌉₊ then z.2.1 else z.1

private theorem share {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ∃ s : ℝ, r ≤ s ∧ s ≤ r + 1 / N ∧ ∀ a b : ℝ,
      ∑ ω : Fin N, (1 / N : ℝ) * (if ω.val < ⌈r * N⌉₊ then a else b) = s * a + (1 - s) * b := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hk : ⌈r * N⌉₊ ≤ N := Nat.ceil_le.2 (mul_le_of_le_one_left hN'.le hr.2)
  refine ⟨⌈r * N⌉₊ / N, (le_div_iff₀ hN').2 (Nat.le_ceil _), ?_, fun a b => ?_⟩
  · rw [div_le_iff₀ hN', add_mul, one_div_mul_cancel hN'.ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg hr.1 hN'.le)).le
  · have hsplit : ∀ ω : Fin N, (if ω.val < ⌈r * N⌉₊ then a else b) =
        b + if ω.val < ⌈r * N⌉₊ then a - b else 0 := fun ω => by split_ifs <;> ring
    simp only [hsplit]
    rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, sum_const, Fin.card_filter_val_lt, min_eq_right hk,
      card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    field_simp
    ring

private def base : P ⊕ P × P × ℝ → P := Sum.elim id Prod.fst

private noncomputable def radius : P ⊕ P × P × ℝ → ℝ := Sum.elim 0 fun z => F.d z.1 z.2.1

private theorem d_base_coin (N : ℕ) (ω : Fin N) (a : P ⊕ P × P × ℝ) :
    F.d (base a) (Sum.elim id (coin N ω) a) ≤ F.radius a := by
  rcases a with p | ⟨p, q, r⟩
  · simp [base, radius, F.d_self]
  · simp only [base, radius, coin, Sum.elim_inr]
    split_ifs
    exacts [le_rfl, (F.d_self p).trans_le (F.d_nonneg p q)]

private theorem exists_division_approx {O : Option ThresholdClass} (hF : F.InClass O) {N : ℕ} (hN : 0 < N) :
    ∃ G : PFun (P ⊕ P × P × ℝ), G.InClass O ∧ G.comap Sum.inl = F ∧
      (∀ a b, G.d a b ≤ F.radius a + F.d (base a) (base b) + F.radius b) ∧ ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        G.d (.inl p) (.inr (p, q, r)) ≤ (r + 1 / N) * F.d p q ∧ G.d (.inr (p, q, r)) (.inl q) ≤ (1 - r) * F.d p q := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hw1 : ∑ _ω : Fin N, (1 / N : ℝ) = 1 := by simp [hN'.ne']
  obtain ⟨G, hG, hold, hle⟩ := F.ext_inClass hF (fun _ : Fin N => 1 / N) (fun _ => by positivity) hw1 (coin N)
  refine ⟨G, hG, hold, fun a b => ?_, fun p q r hr => ?_⟩
  · refine ((hle a b).trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (by positivity))).trans_eq
      (by rw [← sum_mul, hw1, one_mul])
    have ha := F.d_base_coin N ω a
    have hb := F.d_base_coin N ω b
    have t₁ := F.d_triangle (Sum.elim id (coin N ω) a) (base a) (Sum.elim id (coin N ω) b)
    have t₂ := F.d_triangle (base a) (base b) (Sum.elim id (coin N ω) b)
    rw [F.d_comm] at ha
    linarith
  · obtain ⟨s, hs₁, hs₂, hs⟩ := share hN hr
    have h₁ := hle (.inl p) (.inr (p, q, r))
    have h₂ := hle (.inr (p, q, r)) (.inl q)
    simp only [Sum.elim_inl, Sum.elim_inr, id, coin, apply_ite (F.d p), apply_ite (F.d · q), F.d_self, hs] at h₁ h₂
    have hd := F.d_nonneg p q
    constructor <;> nlinarith

theorem exists_division (O : Option ThresholdClass) (hF : F.InClass O) :
    ∃ G : PFun (P ⊕ P × P × ℝ), G.InClass O ∧ G.comap Sum.inl = F ∧ ∀ p q, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      G.d (.inl p) (.inr (p, q, r)) = r * F.d p q ∧ G.d (.inr (p, q, r)) (.inl q) = (1 - r) * F.d p q := by
  choose G hG hold hbd hdiv using fun n : ℕ => F.exists_division_approx hF n.succ_pos
  obtain ⟨H, hH, hmod⟩ := exists_ultralimit₂ (hyperfilter ℕ) G fun a b => ⟨_, .of_forall fun n => hbd n a b⟩
  have hHold : H.comap Sum.inl = F := by
    ext x
    refine tendsto_nhds_unique (hH { x with y := Sum.inl ∘ x.y }) (tendsto_const_nhds.congr fun n => ?_)
    rw [← hold n]
    rfl
  refine ⟨H, fun O' h => hmod O' (.of_forall fun n => hG n O' h), hHold, fun p q r hr => ?_⟩
  have herr : Tendsto (fun n : ℕ => (r + 1 / (n.succ : ℝ)) * F.d p q) (hyperfilter ℕ) (𝓝 ((r + 0) * F.d p q)) := by
    refine ((tendsto_const_nhds.add ?_).mul_const _).mono_left Nat.hyperfilter_le_atTop
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h₁ := le_of_tendsto_of_tendsto' (tendsto_d hH _ _) herr fun n => (hdiv n p q r hr).1
  have h₂ := le_of_tendsto' (tendsto_d hH _ _) fun n => (hdiv n p q r hr).2
  have tri := H.d_triangle (.inl p) (.inr (p, q, r)) (.inl q)
  rw [← H.comap_d, hHold] at tri
  constructor <;> linarith

private inductive Term (P : Type) : Type
  | of (p : P)
  | geo (a b : Term P) (r : ℝ)

private def Term.depth : Term P → ℕ
  | .of _ => 0
  | .geo a b _ => max a.depth b.depth + 1

private def Term.leaf : Term P → P
  | .of p => p
  | .geo a _ _ => a.leaf

private def Term.round (n : ℕ) : Term P → Term P ⊕ Term P × Term P × ℝ
  | .of p => .inl (.of p)
  | .geo a b r => if max a.depth b.depth + 1 ≤ n then .inl (.geo a b r) else .inr (a, b, r)

private theorem Term.round_of_le {n : ℕ} {t : Term P} (h : t.depth ≤ n) : t.round n = .inl t := by
  cases t with
  | of p => rfl
  | geo a b r => exact ite_eq_left h

private def Agree (n : ℕ) (H K : PFun (Term P)) : Prop :=
  ∀ x : Placed (Term P), (∀ v, (x.y v).depth ≤ n) → H.val x = K.val x

private theorem Agree.d_eq {n : ℕ} {H K : PFun (Term P)} (h : Agree n H K) {a b : Term P} (ha : a.depth ≤ n)
    (hb : b.depth ≤ n) : H.d a b = K.d a b :=
  congrArg (· / Real.log 2) (h (at' _ ![a, b]) fun v => by fin_cases v <;> assumption)

private theorem exists_round {O : Option ThresholdClass} (n : ℕ) (H : {H : PFun (Term P) // H.InClass O}) :
    ∃ K : {H : PFun (Term P) // H.InClass O}, Agree n K.1 H.1 ∧
      ∀ a b : Term P, max a.depth b.depth = n → ∀ r ∈ Set.Icc (0 : ℝ) 1,
        K.1.d a (.geo a b r) = r * H.1.d a b ∧ K.1.d (.geo a b r) b = (1 - r) * H.1.d a b := by
  obtain ⟨G, hG, hold, hdiv⟩ := H.1.exists_division O H.2
  refine ⟨⟨G.comap (Term.round n), hG.comap _⟩, fun x hx => ?_, fun a b hn r hr => ?_⟩
  · have hy : Term.round n ∘ x.y = Sum.inl ∘ x.y := funext fun v => Term.round_of_le (hx v)
    rw [← hold]
    exact congrArg (fun y => G.val { x with y := y }) hy
  · have hnew : (Term.geo a b r).round n = .inr (a, b, r) := ite_eq_right (by omega)
    simp only [comap_d, hnew, Term.round_of_le (show a.depth ≤ n by omega),
      Term.round_of_le (show b.depth ≤ n by omega)]
    exact hdiv a b r hr

theorem hull_inClass (O : Option ThresholdClass) (hF : F.InClass O) :
    ∃ (Q : Type) (G : GeoPFun Q) (i : P → Q), G.toPFun.comap i = F ∧ G.toPFun.InClass O := by
  choose next hagree hdiv using exists_round (P := P) (O := O)
  let S : ℕ → {H : PFun (Term P) // H.InClass O} := Nat.rec ⟨F.comap Term.leaf, hF.comap _⟩ next
  have stable : ∀ n m, n ≤ m → Agree n (S m).1 (S n).1 := fun n m h x hx => by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m h ih => exact (hagree m (S m) x fun v => (hx v).trans h).trans ih
  obtain ⟨G, hval, hmod⟩ := exists_of_tendsto (l := atTop) (fun n => (S n).1)
    (fun x => (S (univ.sup fun v => (x.y v).depth)).1.val x) fun x => tendsto_const_nhds.congr' <|
      (eventually_ge_atTop _).mono fun m hm =>
        (stable _ m hm x fun v => le_sup (f := fun v => (x.y v).depth) (mem_univ v)).symm
  have hG : ∀ n, Agree n G (S n).1 := fun n x hx => by
    rw [hval]
    exact (stable _ n (Finset.sup_le fun v _ => hx v) x fun v =>
      le_sup (f := fun v => (x.y v).depth) (mem_univ v)).symm
  refine ⟨Term P, ⟨G, Term.geo, fun a b r hr => ?_⟩, Term.of, ?_,
    fun O' h => hmod O' (.of_forall fun n => (S n).2 O' h)⟩
  · have ha := le_max_left a.depth b.depth
    have hb := le_max_right a.depth b.depth
    rw [(hG _).d_eq ha hb, (hG _).d_eq (b := .geo a b r) (Nat.le_succ_of_le ha) le_rfl,
      (hG _).d_eq (a := .geo a b r) le_rfl (Nat.le_succ_of_le hb)]
    exact hdiv _ (S _) a b rfl r hr
  · ext x
    exact hG 0 { x with y := Term.of ∘ x.y } fun _ => le_rfl

theorem hull : ∃ (Q : Type) (G : GeoPFun Q) (i : P → Q), G.toPFun.comap i = F :=
  let ⟨Q, G, i, h, _⟩ := F.hull_inClass none (by simp [InClass]); ⟨Q, G, i, h⟩

theorem hull_mod {O : ThresholdClass} (hF : F.Mod O) :
    ∃ (Q : Type) (G : GeoPFun Q) (i : P → Q), G.toPFun.comap i = F ∧ G.Mod O :=
  let ⟨Q, G, i, h, h'⟩ := F.hull_inClass (some O) (fun _ h => Option.some.inj h ▸ hF); ⟨Q, G, i, h, h' O rfl⟩

end PFun

end AbcFoundations
