import Conjectures.RandomClusterRegular.SignedFinal

/-!
# The rest of the axes

The range `0 < y < 1` on the line `x = 0`, for graphs without bridges, following section 8 of
`signed.md`, and the value at the origin.
-/

set_option linter.unusedSectionVars false

open Filter SimpleGraph Finset
open scoped Classical Topology

namespace RandomClusterRegular

variable {n : ℕ}

/-- For graphs without bridges, `T(x, 1)` is at most a factor `exp (o(n))` times `T(x, y)`. -/
lemma T_one_le_axis (G : SimpleGraph (Fin n)) {h : ℕ} {x y t : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1)
    (y0 : 0 < y) (y1 : y ≤ 1) (t0 : 0 < t) (t1 : t ≤ 1) (br : Bridgeless G)
    (hH : ∀ F, F ⊆ G.edgeFinset → Forest F → kc F = kc G.edgeFinset →
      ∃ H ⊆ F, H.card ≤ h ∧ ∀ g ∈ G.edgeFinset \ F, ∃ f ∈ H,
        ∀ a b, g = s(a, b) → ¬ (gr (F.erase f)).Reachable a b) :
    T G.edgeFinset x 1
      ≤ (1 / y) ^ h * ((1 + t) ^ G.edgeFinset.card / t ^ h) ^ 2 * T G.edgeFinset x y := by
  set E := G.edgeFinset with hE
  have hc : (0 : ℝ) < Fintype.card ({e // e ∈ E} ≃ Fin E.card) := by
    exact_mod_cast orders_nonempty E
  refine le_of_mul_le_mul_left ?_ hc
  rw [mul_left_comm, tut_average, tut_average, mul_sum]
  refine sum_le_sum fun F hF => ?_
  have hF' := hF
  obtain ⟨FE, forest, sp, _⟩ := basis_data hF'
  have hFi : (graphic n).r F = F.card := ((graphic n).mem_bases.1 hF).2.1
  obtain ⟨H, hHF, hHc, hHit⟩ := hH F FE forest sp
  have circuit : ∀ g ∈ E \ F, ∃ f ∈ H, (graphic n).r (insert g (F.erase f)) = (graphic n).r E := by
    intro g hg
    obtain ⟨f, hf, hcut⟩ := hHit g hg
    refine ⟨f, hf, ?_⟩
    have h1 := (graphic n).indep_subset (erase_subset f F) hFi
    change n - kc (F.erase f) = (F.erase f).card at h1
    have h3 := card_erase_add_one (hHF hf)
    have h4 : (graphic n).r F = (graphic n).r E := ((graphic n).mem_bases.1 hF).2.2 ▸ hFi
    change n - kc F = n - kc E at h4
    induction g using Sym2.ind with | _ a b =>
    have h2 := kc_insert_lt (hcut a b rfl)
    show n - kc (insert s(a, b) (F.erase f)) = n - kc E
    have := kc_le_n (F.erase f)
    have := kc_le_n F
    have := kc_le_n E
    change n - kc F = F.card at hFi
    omega
  -- a representative outside the forest in the cut of each chosen edge
  have cut : ∀ f ∈ H, ∃ g ∈ E \ F,
      (graphic n).r (insert g (F.erase f)) = (graphic n).r E :=
    fun f hf => exchange_reach hF (hHF hf) br
  choose! rep repE repr using cut
  set D := H.image rep with hD
  have DF : ∀ g ∈ D, g ∈ E \ F := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := mem_image.1 hg
    exact repE f hf
  have Dc : D.card ≤ h := card_image_le.trans hHc
  set H' : Finset {e // e ∈ E} := univ.filter fun e => e.1 ∈ H with hH'
  set D' : Finset {e // e ∈ E} := univ.filter fun e => e.1 ∈ D with hD'
  have sizes : ∀ S : Finset (Sym2 (Fin n)), S ⊆ E →
      (univ.filter fun e : {e // e ∈ E} => e.1 ∈ S).card = S.card := by
    intro S hS
    refine card_bij (fun e _ => e.1) (fun e he => (mem_filter.1 he).2)
      (fun a _ b _ h => Subtype.ext h) fun e he => ?_
    exact ⟨⟨e, hS he⟩, mem_filter.2 ⟨mem_univ _, he⟩, rfl⟩
  have hH'c : H'.card = H.card := sizes H (hHF.trans FE)
  have hD'c : D'.card = D.card := sizes D fun g hg => (Finset.mem_sdiff.1 (DF g hg)).1
  have hm : Fintype.card {e // e ∈ E} = E.card := Fintype.card_coe E
  have cmp : ∀ σ : {e // e ∈ E} ≃ Fin E.card,
      (graphic n).act (keyOf E σ) x 1 E F
        ≤ (1 / y) ^ h * (graphic n).act (keyOf E (front hm D' (front hm H' σ))) x y E F := by
    intro σ
    set ρ := front hm H' σ with hρ
    set τ := front hm D' ρ with hτ
    have key : ∀ (S : Finset {e // e ∈ E}) (π : {e // e ∈ E} ≃ Fin E.card)
        (a b : Sym2 (Fin n)) (ha : a ∈ E) (hb : b ∈ E),
        (keyOf E (front hm S π) a < keyOf E (front hm S π) b
          ↔ frontKey S π ⟨a, ha⟩ < frontKey S π ⟨b, hb⟩) := by
      intro S π a b ha hb
      simp only [keyOf, dite_eq_left ha, dite_eq_left hb]
      rw [← Fin.lt_def, front, ordOf_lt]
    have first : ∀ (S : Finset (Sym2 (Fin n))) (π : {e // e ∈ E} ≃ Fin E.card)
        (a b : Sym2 (Fin n)), a ∈ E → b ∈ E → a ∈ S → b ∉ S →
        keyOf E (front hm (univ.filter fun e => e.1 ∈ S) π) a
          < keyOf E (front hm (univ.filter fun e => e.1 ∈ S) π) b := by
      intro S π a b ha hb aS bS
      have m1 : (⟨a, ha⟩ : {e // e ∈ E}) ∈ univ.filter (fun e => e.1 ∈ S) :=
        mem_filter.2 ⟨mem_univ _, aS⟩
      have m2 : (⟨b, hb⟩ : {e // e ∈ E}) ∉ univ.filter (fun e => e.1 ∈ S) :=
        fun h => bS (mem_filter.1 h).2
      rw [key _ π a b ha hb, frontKey, frontKey, ite_eq_left m1, ite_eq_right m2]
      exact lt_of_lt_of_le (π _).isLt (Nat.le_add_right _ _)
    have rest : ∀ (S : Finset (Sym2 (Fin n))) (π : {e // e ∈ E} ≃ Fin E.card)
        (a b : Sym2 (Fin n)), a ∈ E → b ∈ E → a ∉ S → b ∉ S →
        (keyOf E (front hm (univ.filter fun e => e.1 ∈ S) π) a
            ≤ keyOf E (front hm (univ.filter fun e => e.1 ∈ S) π) b
          ↔ keyOf E π a ≤ keyOf E π b) := by
      intro S π a b ha hb aS bS
      have m1 : (⟨a, ha⟩ : {e // e ∈ E}) ∉ univ.filter (fun e => e.1 ∈ S) :=
        fun h => aS (mem_filter.1 h).2
      have m2 : (⟨b, hb⟩ : {e // e ∈ E}) ∉ univ.filter (fun e => e.1 ∈ S) :=
        fun h => bS (mem_filter.1 h).2
      rw [← not_lt, ← not_lt, key _ π b a hb ha, frontKey, frontKey, ite_eq_right m2,
        ite_eq_right m1]
      simp only [keyOf, dite_eq_left ha, dite_eq_left hb]
      omega
    have notD : ∀ a ∈ F, a ∉ D := fun a ha h => (Finset.mem_sdiff.1 (DF a h)).2 ha
    have notH : ∀ g ∈ E \ F, g ∉ H := fun g hg h => (Finset.mem_sdiff.1 hg).2 (hHF h)
    have hEA : (graphic n).EA (keyOf E τ) E F ⊆ D := by
      intro g hg'
      obtain ⟨hg, hmin⟩ := (graphic n).mem_EA.1 hg'
      by_contra gD
      obtain ⟨f, hf, hr⟩ := circuit g hg
      have le := hmin f (hHF hf) hr
      have gE := (Finset.mem_sdiff.1 hg).1
      have fE := FE (hHF hf)
      have h1 : keyOf E ρ f < keyOf E ρ g := first H σ f g fE gE hf (notH g hg)
      have h2 : keyOf E τ g ≤ keyOf E τ f ↔ keyOf E ρ g ≤ keyOf E ρ f :=
        rest D ρ g f gE fE gD (notD f (hHF hf))
      have := h2.1 le
      omega
    have hIA : (graphic n).IA (keyOf E τ) E F ⊆ (graphic n).IA (keyOf E σ) E F := by
      intro a ha
      obtain ⟨aF, hmin⟩ := (graphic n).mem_IA.1 ha
      have aE := FE aF
      have aH : a ∉ H := by
        intro aH
        have le := hmin (rep a) (repE a aH) (repr a aH)
        have gE := (Finset.mem_sdiff.1 (repE a aH)).1
        have lt : keyOf E τ (rep a) < keyOf E τ a :=
          first D ρ (rep a) a gE aE (mem_image_of_mem _ aH) (notD a aF)
        omega
      refine (graphic n).mem_IA.2 ⟨aF, fun f hf hr => ?_⟩
      have le := hmin f hf hr
      have fE := (Finset.mem_sdiff.1 hf).1
      have fD : f ∉ D := by
        intro fD
        have lt : keyOf E τ f < keyOf E τ a := first D ρ f a fE aE fD (notD a aF)
        omega
      have h1 : keyOf E ρ a ≤ keyOf E ρ f := (rest D ρ a f aE fE (notD a aF) fD).1 le
      exact (rest H σ a f aE fE aH (notH f hf)).1 h1
    unfold Rk.act
    rw [one_pow, mul_one]
    set i := ((graphic n).IA (keyOf E σ) E F).card
    set j := ((graphic n).IA (keyOf E τ) E F).card
    set l := ((graphic n).EA (keyOf E τ) E F).card
    have ji : j ≤ i := card_le_card hIA
    have lh : l ≤ h := (card_le_card hEA).trans Dc
    have one : 1 ≤ (1 / y) ^ h * y ^ l := by
      have e : (1 / y) ^ h * y ^ h = 1 := by
        rw [← mul_pow, one_div_mul_cancel y0.ne', one_pow]
      calc (1 : ℝ) = (1 / y) ^ h * y ^ h := e.symm
        _ ≤ (1 / y) ^ h * y ^ l := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one y0.le y1 lh)
          (pow_nonneg (by positivity) _)
    calc x ^ i ≤ x ^ j := pow_le_pow_of_le_one x0 x1 ji
      _ = x ^ j * 1 := (mul_one _).symm
      _ ≤ x ^ j * ((1 / y) ^ h * y ^ l) := mul_le_mul_of_nonneg_left one (pow_nonneg x0 _)
      _ = (1 / y) ^ h * (x ^ j * y ^ l) := by ring
  set g : ({e // e ∈ E} ≃ Fin E.card) → ℝ := fun π => (graphic n).act (keyOf E π) x y E F with hg
  have g0 : ∀ π, 0 ≤ g π := fun π => mul_nonneg (pow_nonneg x0 _) (pow_nonneg y0.le _)
  have choose : ∀ k : ℕ, k ≤ h → (E.card.choose k : ℝ) ≤ (1 + t) ^ E.card / t ^ h := by
    intro k hk
    rw [le_div_iff₀ (pow_pos t0 _)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one t0.le t1 hk)
      (Nat.cast_nonneg _)).trans ?_
    have e := sum_pow_mul_eq_add_pow t 1 E
    simp only [one_pow, mul_one] at e
    rw [add_comm, ← e]
    have : (E.card.choose k : ℝ) * t ^ k = ∑ A ∈ E.powersetCard k, t ^ A.card := by
      rw [sum_congr rfl (g := fun _ => t ^ k) fun A hA => by
        rw [(mem_powersetCard.1 hA).2], sum_const, card_powersetCard, nsmul_eq_mul]
    rw [this]
    exact sum_le_sum_of_subset_of_nonneg
      (fun A hA => mem_powerset.2 (mem_powersetCard.1 hA).1) fun _ _ _ => pow_nonneg t0.le _
  set B := (1 + t) ^ E.card / t ^ h with hB
  have B0 : 0 ≤ B := div_nonneg (pow_nonneg (by linarith) _) (pow_nonneg t0.le _)
  have a := sum_front_le hm H' (fun π => g (front hm D' π)) fun π => g0 _
  have b := sum_front_le hm D' g g0
  rw [hH'c] at a
  rw [hD'c] at b
  have h1 : ∑ σ : {e // e ∈ E} ≃ Fin E.card, (graphic n).act (keyOf E σ) x 1 E F
      ≤ (1 / y) ^ h * ∑ σ, g (front hm D' (front hm H' σ)) := by
    rw [mul_sum]
    exact sum_le_sum fun σ _ => cmp σ
  have h2 : ∑ σ, g (front hm D' (front hm H' σ)) ≤ B * (B * ∑ π, g π) := by
    refine a.trans (mul_le_mul (choose _ hHc) (b.trans ?_) (sum_nonneg fun _ _ => g0 _) B0)
    exact mul_le_mul_of_nonneg_right (choose _ Dc) (sum_nonneg fun _ _ => g0 _)
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
  ring

/-- Below `y = 1` the normalised logarithm has the same limit as at `y = 1`, for graphs without
bridges and every `0 ≤ x ≤ 1`, including `x = 0`. -/
theorem axis_ylow {d : ℕ} {x y : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 < y) (y1 : y ≤ 1)
    {n : ℕ → ℕ} {G : (i : ℕ) → SimpleGraph (Fin (n i))} (hG : LargeGirthSeq d n G)
    (br : ∀ i, Bridgeless (G i)) (pos1 : ∀ i, 0 < n i → 0 < T (G i).edgeFinset x 1) {L : ℝ}
    (hL : Tendsto (fun i => Real.log (T (G i).edgeFinset x 1) / n i) atTop (𝓝 L)) :
    (∀ i, 0 < n i → 0 < T (G i).edgeFinset x y) ∧
      Tendsto (fun i => Real.log (T (G i).edgeFinset x y) / n i) atTop (𝓝 L) := by
  have main : ∀ (i s : ℕ) (t : ℝ), 0 < s → 0 < t → t ≤ 1 → ∃ h : ℕ,
      (h : ℝ) ≤ n i / s + d * (shortSet (G i) (2 * s + 1)).card ∧
      T (G i).edgeFinset x 1
        ≤ (1 / y) ^ h * ((1 + t) ^ (G i).edgeFinset.card / t ^ h) ^ 2
          * T (G i).edgeFinset x y := by
    intro i s t s0 t0 t1
    set S := (shortSet (G i) (2 * s + 1)).card with hS
    refine ⟨n i / s + d * S, ?_, ?_⟩
    · push_cast
      exact add_le_add Nat.cast_div_le le_rfl
    refine T_one_le_axis (G i) x0 x1 y0 y1 t0 t1 (br i) fun F hFE hF hsp => ?_
    obtain ⟨H, hH, hc, hit⟩ := hit (G i) (s := s) (fun v => hG.reg i v) hFE hF hsp
    refine ⟨H, hH, ?_, hit⟩
    rw [← hS] at hc
    have : H.card ≤ (n i + s * (d * S)) / s := by
      rw [Nat.le_div_iff_mul_le s0, mul_comm]; exact hc
    rwa [Nat.add_mul_div_left _ _ s0] at this
  have fac : ∀ (i h : ℕ) (t : ℝ), 0 < t →
      0 < (1 / y) ^ h * ((1 + t) ^ (G i).edgeFinset.card / t ^ h) ^ 2 := fun i h t t0 => by
    have : 0 < 1 + t := by linarith
    positivity
  have pos : ∀ i, 0 < n i → 0 < T (G i).edgeFinset x y := by
    intro i hn
    obtain ⟨h, _, hle⟩ := main i 1 1 one_pos one_pos le_rfl
    exact pos_of_mul_pos_right ((pos1 i hn).trans_le hle) (fac i h 1 one_pos).le
  refine ⟨pos, ?_⟩
  have diff : Tendsto (fun i => Real.log (T (G i).edgeFinset x y) / n i
      - Real.log (T (G i).edgeFinset x 1) / n i) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    set t := min 1 (ε / (2 * d + 2)) with ht
    have t0 : 0 < t := lt_min one_pos (div_pos hε (by positivity))
    have t1 : t ≤ 1 := min_le_left _ _
    have ht2 : (d : ℝ) * t ≤ ε / 2 := by
      have h1 : t * (2 * d + 2) ≤ ε := by
        rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
      linarith [show t * (2 * d + 2) = 2 * (d * t) + 2 * t by ring]
    set K := Real.log (1 / y) - 2 * Real.log t with hK
    have hK0 : 0 ≤ K := by
      have a : 0 ≤ Real.log (1 / y) := Real.log_nonneg ((one_le_div y0).2 y1)
      have b : Real.log t ≤ 0 := Real.log_nonpos t0.le t1
      linarith
    obtain ⟨s, hs⟩ := exists_nat_gt (max 1 (4 * K / ε))
    have s1 : (1 : ℝ) < s := lt_of_le_of_lt (le_max_left _ _) hs
    have s0' : (0 : ℝ) < s := by linarith
    have s0 : 0 < s := by exact_mod_cast s0'
    have hKs : K / s < ε / 4 := by
      have h1 : 4 * K / ε < s := lt_of_le_of_lt (le_max_right _ _) hs
      rw [div_lt_iff₀ hε] at h1
      rw [div_lt_iff₀ s0']
      linarith
    have hsf := (hG.short (2 * s + 1)).const_mul (K * d)
    rw [mul_zero] at hsf
    filter_upwards [hsf.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by linarith)),
      hG.top.eventually_ge_atTop 1] with i hi hn
    have hn' : (0 : ℝ) < n i := by exact_mod_cast hn
    obtain ⟨h, hh, hle⟩ := main i s t s0 t0 t1
    have low := Real.log_le_log (pos i hn) (T_mono_y (G i).edgeFinset x0 y0.le y1)
    have up := Real.log_le_log (pos1 i hn) hle
    have p1 : 0 < (1 / y) ^ h := pow_pos (by positivity) _
    have p2 : (0 : ℝ) < (1 + t) ^ (G i).edgeFinset.card := pow_pos (by linarith) _
    have p3 : 0 < t ^ h := pow_pos t0 _
    rw [Real.log_mul (fac i h t t0).ne' (pos i hn).ne',
      Real.log_mul p1.ne' (pow_pos (div_pos p2 p3) 2).ne', Real.log_pow, Real.log_pow,
      Real.log_div p2.ne' p3.ne', Real.log_pow, Real.log_pow] at up
    have hm : (2 : ℝ) * (G i).edgeFinset.card = n i * d := by exact_mod_cast card_edges hG i
    have hlt : Real.log (1 + t) ≤ t := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + t by linarith)
      linarith
    have sf : shortFraction (G i) (2 * s + 1)
        = (shortSet (G i) (2 * s + 1)).card / (n i : ℝ) := rfl
    rw [sf] at hi
    set S := ((shortSet (G i) (2 * s + 1)).card : ℝ) with hS
    have hm2 : 2 * (((G i).edgeFinset.card : ℝ) * Real.log (1 + t)) ≤ n i * (ε / 2) := by
      have := mul_le_mul_of_nonneg_left hlt (Nat.cast_nonneg (α := ℝ) (G i).edgeFinset.card)
      have a := mul_le_mul_of_nonneg_left ht2 hn'.le
      have b : 2 * (((G i).edgeFinset.card : ℝ) * t) = n i * (d * t) := by
        rw [← mul_assoc, hm, mul_assoc]
      linarith
    have hm1 : (h : ℝ) * K < n i * (ε / 2) := by
      refine (mul_le_mul_of_nonneg_right hh hK0).trans_lt ?_
      have a := mul_le_mul_of_nonneg_left hKs.le hn'.le
      have b := mul_lt_mul_of_pos_left hi hn'
      have e1 : (n i : ℝ) * (K * d * (S / n i)) = d * S * K := by
        field_simp
      have e2 : (n i : ℝ) / s * K = n i * (K / s) := by ring
      rw [e1] at b
      rw [add_mul, e2]
      linarith
    have tot : Real.log (T (G i).edgeFinset x 1) - Real.log (T (G i).edgeFinset x y)
        < n i * ε := by
      have e : (h : ℝ) * K = h * Real.log (1 / y) - 2 * (h * Real.log t) := by rw [hK]; ring
      push_cast at up
      linarith
    rw [Real.dist_eq, sub_zero, ← sub_div, abs_div, abs_of_pos hn', div_lt_iff₀ hn', abs_sub_comm,
      abs_of_nonneg (by linarith), mul_comm ε]
    exact tot
  have := diff.add hL
  rw [zero_add] at this
  exact this.congr fun i => by ring

/-- The Tutte polynomial of a graph with an edge vanishes at the origin. -/
lemma T_zero_zero (E : Finset (Sym2 (Fin n))) (ne : E.Nonempty) : T E 0 0 = 0 := by
  have each : ∀ A ∈ E.powerset, term E 0 0 A = (-1) ^ (kc E + n) * (-1) ^ A.card := by
    intro A hA
    have k := kc_anti (mem_powerset.1 hA)
    have c := card_add_kc_ge A
    have sq : ∀ m : ℕ, (-1 : ℝ) ^ m * (-1) ^ m = 1 := fun m => by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have ex : (kc A - kc E) + (A.card + kc A - n) + (kc E + n) = A.card + 2 * kc A := by omega
    have h : (-1 : ℝ) ^ (kc A - kc E) * (-1) ^ (A.card + kc A - n) * (-1) ^ (kc E + n)
        = (-1) ^ A.card := by
      rw [← pow_add, ← pow_add, ex, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [term, zero_sub, ← h, mul_comm ((-1 : ℝ) ^ (kc E + n)), mul_assoc, sq, mul_one]
  unfold T
  rw [sum_congr rfl each, ← mul_sum]
  have z : ∑ A ∈ E.powerset, (-1 : ℝ) ^ A.card = 0 := by
    have h := sum_pow_mul_eq_add_pow (-1 : ℝ) 1 E
    simp only [one_pow, mul_one] at h
    rw [h, neg_add_cancel, zero_pow (card_pos.2 ne).ne']
  rw [z, mul_zero]

end RandomClusterRegular
