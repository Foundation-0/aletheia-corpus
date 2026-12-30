module

public import AbcConjecture.Foundations.Tiling.WeightedTensors.Compression
public import AbcConjecture.Foundations.Tiling.WeightedTensors.LabelTransfer

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.WeightedValue
open WeightedPlacedTensor
open Flat (V1)
variable (F : Flat) (a : WeightedPlacedTensor) {M : Type} (v₀ : a.V) (c : a.X v₀ → M)

open Classical in
theorem cnt_eq_and_power_ne_zero_of_labelPart {a : WeightedPlacedTensor} {v₀ : a.V} {c : a.X v₀ → M} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → a.X v}
    (hz : (lab a v₀ c n k).T z ≠ 0) : cnt c (z v₀) = k ∧ pw n a.T z ≠ 0 := ite_ne_right_iff.1 hz

theorem labelPart_step_pow (n : ℕ) (k : M → ℕ) : (lab a v₀ c n k).Step (pow a n) := by
  refine Step.of_cases (a := lab a v₀ c n k) (b := pow a n) id (fun _ => rfl)
    (fun v x => ∀ h : v = v₀, cnt c (h ▸ x) = k) (fun _ x => x) (fun z hz => ite_eq_left (hz v₀ rfl))
    (fun z hz v h => ?_) fun _ _ => le_rfl
  cases h
  exact (cnt_eq_and_power_ne_zero_of_labelPart hz).1

theorem value_labelPart_le (ha : a.T ≠ 0) {n : ℕ} {k : M → ℕ} (h : (lab a v₀ c n k).T ≠ 0) :
    (lab a v₀ c n k).rv F ≤ n * a.rv F :=
  (Step.rv_le_of_step F (labelPart_step_pow a v₀ c n k) h).trans_eq (value_pow_eq_mul F ha n)

theorem tot_addWt (g : a.X v₀ → ℝ) (x : ∀ v, a.X v) : (a.addWt v₀ g).tot x = a.tot x + g (x v₀) := by
  have : (a.addWt v₀ g).tot x = ∑ v, (a.wt v (x v) + if h : v = v₀ then g (h ▸ x v) else 0) + a.w0 := rfl
  rw [this, sum_add_distrib, sum_dite_eq', ite_eq_left (mem_univ _), tot, add_right_comm]

variable [Fintype M]

theorem value_labelPart_addWt (g : M → ℝ) {n : ℕ} {k : M → ℕ} (h : (lab a v₀ c n k).T ≠ 0) :
    (lab (a.addWt v₀ fun x => g (c x)) v₀ c n k).rv F = (lab a v₀ c n k).rv F + ∑ m, k m * g m := by
  classical
  have htot (z : ∀ v, Fin n → a.X v) (hz : (lab a v₀ c n k).T z ≠ 0) :
      (pow (a.addWt v₀ fun x => g (c x)) n).tot z = (pow a n).tot z + ∑ m, k m * g m := by
    refine (tot_pow ..).trans <| (sum_congr rfl fun i _ => tot_addWt a v₀ _ _).trans ?_
    rw [sum_add_distrib, tot_pow, sum_eq_sum_cnt c (z v₀) g, (cnt_eq_and_power_ne_zero_of_labelPart hz).1]
    exact congrArg₂ (· + ·) rfl (sum_congr rfl fun _ _ => mul_comm ..)
  have h1 : (lab (a.addWt v₀ fun x => g (c x)) v₀ c n k).Step ((lab a v₀ c n k).up (∑ m, k m * g m)) :=
    Step.of_cases (a := lab (a.addWt v₀ fun x => g (c x)) v₀ c n k) id (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun _ _ => rfl) (fun _ _ _ => trivial) fun z hz => ((htot z hz).trans (add_assoc ..)).le
  have h2 : ((lab a v₀ c n k).up (∑ m, k m * g m)).Step (lab (a.addWt v₀ fun x => g (c x)) v₀ c n k) :=
    Step.of_cases (b := lab (a.addWt v₀ fun x => g (c x)) v₀ c n k) id (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun _ _ => rfl) (fun _ _ _ => trivial) fun z hz => ((htot z hz).trans (add_assoc ..)).ge
  exact (le_antisymm (Step.rv_le_of_step F h1 h) (Step.rv_le_of_step F h2 h)).trans (add_assoc ..).symm

variable (Y : M → WeightedPlacedTensor)

theorem tot_attach (z : ∀ v, (a.attach v₀ c Y).X v) : (a.attach v₀ c Y).tot z = a.tot (fun v => z (.inl v)) +
    ((Y (c (z (.inl v₀)))).w0 + ∑ p : Σ m, (Y m).V, (z (.inr p)).elim 0 ((Y p.1).wt p.2)) := by
  have : (a.attach v₀ c Y).tot z = ∑ v : a.V ⊕ Σ m, (Y m).V, (a.attach v₀ c Y).wt v (z v) + a.w0 := rfl
  rw [this, Fintype.sum_sum_type, add_right_comm, ← add_assoc]
  exact congrArg (· + _) (tot_addWt a v₀ (fun x => (Y (c x)).w0) fun v => z (.inl v))

variable {a v₀ c Y} {n : ℕ} {k : M → ℕ} {z : ∀ v, Fin n → (a.attach v₀ c Y).X v}

theorem pattern (hz : (lab (a.attach v₀ c Y) (.inl v₀) c n k).T z ≠ 0) :
    (∀ m, #(fib (fun i => c (z (.inl v₀) i)) m) = k m) ∧
      ∀ (p : Σ m, (Y m).V) i, z (.inr p) i ≠ none ↔ i ∈ fib (fun i => c (z (.inl v₀) i)) p.1 := by
  obtain ⟨h1, h2⟩ := cnt_eq_and_power_ne_zero_of_labelPart hz
  refine ⟨congrFun h1, fun p i => ?_⟩
  rw [mem_fib]
  exact ne_none_iff_of_active (right_ne_zero_of_mul (prod_ne_zero_iff.1 h2 i (mem_univ i))) p

variable (h : ∀ m, #(fib (fun i => c (z (.inl v₀) i)) m) = k m)
  {ξ : ∀ p : Σ m, (Y m).V, Fin (k p.1) → (Y p.1).X p.2}
  (hc : ∀ p, Comp (fib (fun i => c (z (.inl v₀) i)) p.1) (h p.1) (z (.inr p)) (ξ p))
include hc

theorem sorted_T : (lab (a.attach v₀ c Y) (.inl v₀) c n k).T z =
    (lab a v₀ c n k).T (fun v => z (.inl v)) * (pi fun m => pow (Y m) (k m)).T ξ := by
  refine (ite_eq_left (funext h)).trans (prod_mul_distrib.trans (congrArg₂ (· * ·) ?_ (prod_active Y h hc)))
  exact (ite_eq_left (funext h)).symm

theorem sorted_tot : (lab (a.attach v₀ c Y) (.inl v₀) c n k).tot z =
    (lab a v₀ c n k).tot (fun v => z (.inl v)) + (pi fun m => pow (Y m) (k m)).tot ξ := by
  refine (tot_pow (a.attach v₀ c Y) n z).trans <| (sum_congr rfl fun i _ => tot_attach a v₀ c Y _).trans ?_
  exact sum_add_distrib.trans (congrArg₂ (· + ·) (tot_pow a n _).symm (sum_active Y h hc))

omit hc
variable (a v₀ c Y n k)

theorem step_sort_lower :
    ((lab a v₀ c n k).mul (pi fun m => pow (Y m) (k m))).Step (lab (a.attach v₀ c Y) (.inl v₀) c n k) := by
  classical
  have key {z : ∀ v, Fin n → (a.attach v₀ c Y).X v} (hz : (lab (a.attach v₀ c Y) (.inl v₀) c n k).T z ≠ 0)
      {p : Σ m, (Y m).V} {ξ} (hξ : ∃ P h, Comp P h (z (.inr p)) ξ) :
      Comp (fib (fun i => c (z (.inl v₀) i)) p.1) ((pattern hz).1 p.1) (z (.inr p)) ξ := by
    obtain ⟨P, h, hP⟩ := hξ
    obtain rfl : P = fib (fun i => c (z (.inl v₀) i)) p.1 :=
      Finset.ext fun i => (hP.ne_none_iff i).symm.trans ((pattern hz).2 p i)
    exact hP
  refine Step.of_rel ⟨(a.attach v₀ c Y).V, (a.attach v₀ c Y).y, id, id, fun _ => rfl, fun _ => rfl,
    Sum.rec (fun v x z => z (.inl v) = x (.inl v)) fun p x z => ∃ P h, Comp P h (z (.inr p)) (x (.inr p)), ?_⟩
    (fun x z hz hA => ?_) (fun x z z' hz hz' hA hA' => ?_) fun x hx => ?_
  · rintro (v | p) x₁ x₂ z₁ z₂ h h'
    · exact congrArg₂ Eq (h' _ rfl) (h _ rfl)
    · exact congrArg₂ (fun η ξ => ∃ P h, Comp P h η ξ) (h' (.inr p) rfl) (h (.inr p) rfl)
  · have hx : (fun v => x (.inl v)) = fun v => z (.inl v) := funext fun v => (hA (.inl v)).symm
    have hc := fun p => key hz (hA (.inr p))
    exact ⟨((sorted_T _ hc).trans (congrArg (· * _) (congrArg _ hx.symm))).symm,
      ((sorted_tot _ hc).trans <| Eq.symm <| (tot_mul ..).trans (congrArg (· + _) (congrArg _ hx))).ge⟩
  · funext o
    rcases o with v | p
    · exact (hA (.inl v)).trans (hA' (.inl v)).symm
    · have h1 := key hz (hA (.inr p))
      have h2 := key hz' (hA' (.inr p))
      have e : z (.inl v₀) = z' (.inl v₀) := (hA (.inl v₀)).trans (hA' (.inl v₀)).symm
      simp only [e] at h1
      exact h1.left_unique h2
  · have h : ∀ m, #(fib (fun i => c (x (.inl v₀) i)) m) = k m :=
      congrFun (cnt_eq_and_power_ne_zero_of_labelPart (left_ne_zero_of_mul hx)).1
    choose η hη using fun p : Σ m, (Y m).V => exists_comp_left (h p.1) (x (.inr p))
    let z : ∀ v, Fin n → (a.attach v₀ c Y).X v := Sum.rec (fun v => x (.inl v)) η
    refine ⟨z, (sorted_T (z := z) h hη).trans_ne hx, ?_⟩
    rintro (v | p)
    · exact rfl
    · exact ⟨_, _, hη p⟩

open Classical in
def toldAll : WeightedPlacedTensor := a.addLabelLegs v₀ c fun p : Σ m, (Y m).V => (Y p.1).y p.2

variable {a v₀ c Y n k} in
theorem toldAll_support {x : ∀ v, Fin n → (toldAll a v₀ c Y).X v}
    (hx : (lab (toldAll a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (p : Σ m, (Y m).V) :
    x (.inr p) = fun i => c (x (.inl v₀) i) := by
  classical
  exact funext fun i => (ite_ne_right_iff.1 (prod_ne_zero_iff.1 (cnt_eq_and_power_ne_zero_of_labelPart hx).2 i (mem_univ i))).1 p

variable {a v₀ c Y n k} in
theorem toldAll_T {x : ∀ v, Fin n → (toldAll a v₀ c Y).X v}
    (hx : ∀ p, x (.inr p) = fun i => c (x (.inl v₀) i)) :
    (lab (toldAll a v₀ c Y) (.inl v₀) c n k).T x = (lab a v₀ c n k).T fun v => x (.inl v) := by
  have h : pw n (toldAll a v₀ c Y).T x = pw n a.T fun v => x (.inl v) :=
    prod_congr rfl fun i _ => ite_eq_left fun p => congrFun (hx p) i
  dsimp only
  rw [h]
  rfl

theorem toldAll_tot (x : ∀ v, Fin n → (toldAll a v₀ c Y).X v) :
    (lab (toldAll a v₀ c Y) (.inl v₀) c n k).tot x = (lab a v₀ c n k).tot fun v => x (.inl v) := by
  classical
  exact (tot_pow _ n x).trans ((sum_congr rfl fun i _ => tot_labelExtension_eq ..).trans (tot_pow a n _).symm)

theorem step_sort_upper : (lab (a.attach v₀ c Y) (.inl v₀) c n k).Step
    ((lab (toldAll a v₀ c Y) (.inl v₀) c n k).mul (pi fun m => pow (Y m) (k m))) := by
  have key {z : ∀ v, Fin n → (a.attach v₀ c Y).X v} {x : ∀ v, Fin n → (toldAll a v₀ c Y).X v}
      (hx : (lab (toldAll a v₀ c Y) (.inl v₀) c n k).T x ≠ 0) (e : x (.inl v₀) = z (.inl v₀))
      {p : Σ m, (Y m).V} {ξ : Fin (k p.1) → (Y p.1).X p.2} (hξ : ∃ h, Comp (fib (x (.inr p)) p.1) h (z (.inr p)) ξ) :
      ∃ h, Comp (fib (fun i => c (z (.inl v₀) i)) p.1) h (z (.inr p)) ξ := by
    rwa [toldAll_support hx, e] at hξ
  refine Step.of_rel ⟨(a.attach v₀ c Y).V, (a.attach v₀ c Y).y, id, Sum.elim id .inr, fun _ => rfl,
    Sum.rec (Sum.rec (fun _ => rfl) fun _ => rfl) fun _ => rfl,
    Sum.rec (fun v z x => x (.inl (.inl v)) = z (.inl v))
      fun p z x => ∃ h, Comp (fib (x (.inl (.inr p))) p.1) h (z (.inr p)) (x (.inr p)), ?_⟩
    (fun z x hx hA => ?_) (fun z x x' hx hx' hA hA' => ?_) fun z hz => ?_
  · rintro (v | p) z₁ z₂ x₁ x₂ h h'
    · exact congrArg₂ Eq (h' (.inl (.inl v)) rfl) (h _ rfl)
    · exact (congrArg₂ (fun η ξ => ∃ h, Comp (fib (x₁ (.inl (.inr p))) p.1) h η ξ) (h (.inr p) rfl)
        (h' (.inr p) rfl)).trans
        (congrArg (fun μ => ∃ h, Comp (fib μ p.1) h (z₂ (.inr p)) (x₂ (.inr p))) (h' (.inl (.inr p)) rfl))
  · have h0 := left_ne_zero_of_mul hx
    have e : (fun v => x (.inl (.inl v))) = fun v => z (.inl v) := funext fun v => hA (.inl v)
    have h : ∀ m, #(fib (fun i => c (z (.inl v₀) i)) m) = k m :=
      congrFun ((congrArg (cnt c) (hA (.inl v₀))).symm.trans (cnt_eq_and_power_ne_zero_of_labelPart h0).1)
    have hc := fun p => (key h0 (hA (.inl v₀)) (hA (.inr p))).2
    exact ⟨(sorted_T h hc).trans <| congrArg (· * _) <| Eq.symm <|
        (toldAll_T (toldAll_support h0)).trans (congrArg _ e),
      ((sorted_tot h hc).trans <| Eq.symm <| (tot_mul ..).trans <| congrArg (· + _) <|
        (toldAll_tot ..).trans (congrArg _ e)).le⟩
  · have e (v : a.V) : x (.inl (.inl v)) = x' (.inl (.inl v)) := (hA (.inl v)).trans (hA' (.inl v)).symm
    funext o
    rcases o with (v | p) | p
    · exact e v
    · exact (toldAll_support (left_ne_zero_of_mul hx) p).trans <| Eq.trans
        (congrArg (fun w i => c (w i)) (e v₀)) (toldAll_support (left_ne_zero_of_mul hx') p).symm
    · exact (key (left_ne_zero_of_mul hx) (hA (.inl v₀)) (hA (.inr p))).2.right_unique
        (key (left_ne_zero_of_mul hx') (hA' (.inl v₀)) (hA' (.inr p))).2
  · obtain ⟨h, hp⟩ := pattern hz
    choose ξ hξ using fun p : Σ m, (Y m).V => exists_comp_right (h p.1) (hp p)
    let x : ∀ v, Fin n → (toldAll a v₀ c Y).X v := Sum.rec (fun v => z (.inl v)) fun _ i => c (z (.inl v₀) i)
    refine ⟨Sum.rec x ξ, fun h0 => hz ((sorted_T h hξ).trans (Eq.trans ?_ h0)), ?_⟩
    · exact congrArg (· * _) (toldAll_T (x := x) fun _ => rfl).symm
    · rintro (v | p)
      · exact rfl
      · exact ⟨_, hξ p⟩

variable {a Y} (ha : a.T ≠ 0) (hY : ∀ m, (Y m).T ≠ 0)
include hY

theorem powers_ne_zero : (pi fun m => pow (Y m) (k m)).T ≠ 0 := pi_ne_zero fun m => tensorPow_ne_zero (hY m) _

theorem value_pi_pow_eq_sum : (pi fun m => pow (Y m) (k m)).rv F = ∑ m, k m * (Y m).rv F :=
  (value_pi_eq_sum F _ fun m => tensorPow_ne_zero (hY m) _).trans (sum_congr rfl fun m _ => value_pow_eq_mul F (hY m) _)

include ha

theorem attach_ne_zero : (a.attach v₀ c Y).T ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ha
  choose ξ hξ using fun m => Function.ne_iff.1 (hY m)
  refine Function.ne_iff.2 ⟨Sum.rec x fun p => if p.1 = c (x v₀) then some (ξ p.1 p.2) else none,
    _root_.mul_ne_zero hx ?_⟩
  exact (active_eq (fun _ _ h => ite_eq_right h) fun _ => ite_eq_left rfl).trans_ne (hξ _)

theorem rv_addWt_le_rv_attach : (a.addWt v₀ fun x => (Y (c x)).rv F).rv F ≤ (a.attach v₀ c Y).rv F := by
  refine value_le_of_labelPart_le F (a := a.addWt v₀ fun x => (Y (c x)).rv F) ha v₀ c fun n k h => ?_
  have h0 := mul_ne_zero (a := lab a v₀ c n k) h (powers_ne_zero k hY)
  have hs := step_sort_lower a v₀ c Y n k
  have h1 := (Step.rv_le_of_step F hs h0).trans (value_labelPart_le F _ _ _ (attach_ne_zero v₀ c ha hY) (Step.ne_zero hs h0))
  rw [weightedValue_mul₂ F (a := lab a v₀ c n k) h (powers_ne_zero k hY), value_pi_pow_eq_sum F k hY] at h1
  exact (value_labelPart_addWt F a v₀ c (fun m => (Y m).rv F) h).trans_le h1

theorem value_attach_le :
    (a.attach v₀ c Y).rv F ≤ ((toldAll a v₀ c Y).addWt (.inl v₀) fun x => (Y (c x)).rv F).rv F := by
  have hB : (toldAll a v₀ c Y).T ≠ 0 := by
    classical
    exact Step.ne_zero (step_labelTransfer ..) ha
  refine value_le_of_labelPart_le F (attach_ne_zero v₀ c ha hY) (.inl v₀) c fun n k h => ?_
  have hs := step_sort_upper a v₀ c Y n k
  have h0 : (lab (toldAll a v₀ c Y) (.inl v₀) c n k).T ≠ 0 := fun h0 =>
    Step.ne_zero hs h (funext fun x => mul_eq_zero_of_left (congrFun h0 _) _)
  have h1 := Step.rv_le_of_step F hs h
  rw [weightedValue_mul₂ F h0 (powers_ne_zero k hY), value_pi_pow_eq_sum F k hY] at h1
  exact (h1.trans_eq (value_labelPart_addWt F _ _ _ (fun m => (Y m).rv F) h0).symm).trans
    (value_labelPart_le F ((toldAll a v₀ c Y).addWt (.inl v₀) fun x => (Y (c x)).rv F) (.inl v₀) c hB h0)

omit ha hY in
theorem step_addWt_labelTransfer_comm {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q → E2) (g : a.X v₀ → ℝ) :
    ((a.addLabelLegs v₀ c q).addWt (.inl v₀) g).Step ((a.addWt v₀ g).addLabelLegs v₀ c q) :=
  Step.of_cases (a := (a.addLabelLegs v₀ c q).addWt (.inl v₀) g) (b := (a.addWt v₀ g).addLabelLegs v₀ c q) id (fun _ => rfl)
    (fun _ _ => True) (fun _ x => x) (fun _ _ => rfl) (fun _ _ _ => trivial) fun z _ =>
    ((tot_addWt ..).trans <| Eq.symm <| (tot_labelExtension_eq (a.addWt v₀ g) v₀ c q z).trans <| (tot_addWt ..).trans <|
      congrArg (· + _) (tot_labelExtension_eq a v₀ c q z).symm).le

end AbcFoundations.Tiling.WeightedValue
