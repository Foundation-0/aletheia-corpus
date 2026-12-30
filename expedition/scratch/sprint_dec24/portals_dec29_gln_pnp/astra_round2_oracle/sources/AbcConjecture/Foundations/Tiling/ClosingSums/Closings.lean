module

public import AbcConjecture.Foundations.Tiling.ClosedArrays
public import AbcConjecture.Foundations.Tiling.ClosingSums.Words

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling.ClosingSums
variable {V : Type} {Zi Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Zi v)] [∀ v, Fintype (Wo v)]

abbrev FreeLegTensors (Zi Wo : V → Type) (m ν : ℕ) : Type := (∀ s : Free V m, Fin ν → Zi s.1.2 × Wo s.1.2) → ℚ

abbrev freePlace (y : V → E2) (m : ℕ) (s : Free V m) : E2 := slotPlace y s.1

def IsClosing (T : (∀ v, Zi v × Wo v) → ℚ) (m R ν : ℕ) (a : FreeLegTensors Zi Wo m ν) : Prop :=
  ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ a = ((arrayObj T m R).pw ν).close u θ

variable {T : (∀ v, Zi v × Wo v) → ℚ} {m R ν n : ℕ} {ι : Type}

def blocks (A : Type) (n ν : ℕ) : (Fin (n * ν) → A) ≃ (Fin n → Fin ν → A) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl A)).trans (Equiv.curry _ _ _)

omit [∀ v, Fintype (Wo v)] in
theorem isClosing_wordProd {a : ι → FreeLegTensors Zi Wo m ν} (h : ∀ i, IsClosing T m R ν (a i)) (w : Fin n → ι) :
    IsClosing T m R (n * ν) fun x => wordProd a w fun s => blocks _ n ν (x s) := by
  choose u θ hθ ha using h
  obtain ⟨u', θ', hθ', h'⟩ := (arrayObj T m R).prod_close n ν (fun k => u (w k)) (fun k => θ (w k)) fun k => hθ _
  refine ⟨u', θ', hθ', funext fun x => ?_⟩
  rw [h', wordProd]
  exact prod_congr rfl fun k _ => by rw [ha]; rfl

theorem IsClosing.exists_pow {a : FreeLegTensors Zi Wo m ν} (h : IsClosing T m R ν a) (h0 : a ≠ 0) (n : ℕ) :
    ∃ a' : FreeLegTensors Zi Wo m (n * ν), IsClosing T m R _ a' ∧ a' ≠ 0 ∧
      ∀ (G : Flat) (p : Free V m → E2), G.val (at' a' p) = n * G.val (at' a p) := by
  have e : ZEquiv (fun x => wordProd (fun _ : Unit => a) (fun _ : Fin n => ()) fun s => blocks _ n ν (x s))
      (pw n a) := ZEquiv.of_equiv (fun _ => blocks _ n ν) fun _ => rfl
  exact ⟨_, isClosing_wordProd (fun _ => h) _, e.2.res.ne_zero (tensorPow_ne_zero h0 n),
    fun G p => by rw [G.congr e, G.pow]⟩

theorem exists_cover [Nonempty V] (h0 : T ≠ 0) (y : V → E2) {c s : ℝ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) {K : Set Flat} (hK : IsCompact K)
    (hth : ∀ G ∈ K, ThickAt G T y c) (hs : ∀ G ∈ K, s < G.val (at' T y)) (m : ℕ) :
    ∃ (r ν₀ : ℕ), 0 < ν₀ ∧ ∀ ν, ν₀ ∣ ν → ∃ a : Fin r → FreeLegTensors Zi Wo m ν, (∀ i, IsClosing T m R ν (a i) ∧ a i ≠ 0) ∧
      ∀ G ∈ K, ∃ i, ν * (m + 1) ^ Fintype.card V * s ≤ G.val (at' (a i) (freePlace y m)) := by
  have one (G : K) : ∃ ν > 0, ∃ a : FreeLegTensors Zi Wo m ν, IsClosing T m R ν a ∧ a ≠ 0 ∧
      ν * (m + 1) ^ Fintype.card V * s < G.1.val (at' a (freePlace y m)) := by
    have hε := sub_pos.2 (hs G G.2)
    obtain ⟨ν, hν, u, θ, hθ, ha, hv⟩ := array_lower G h0 y (hth G G.2) hR hc m (half_pos hε)
    refine ⟨ν, hν, _, ⟨u, θ, hθ, rfl⟩, ha, lt_of_lt_of_le ?_ hv⟩
    have hB : (1 : ℝ) ≤ (m + 1) ^ Fintype.card V := one_le_pow₀ (by simp)
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left (by nlinarith) (by exact_mod_cast hν)
  choose ν hν a hcl ha hv using one
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun G : K => {G' : Flat | ν G * (m + 1) ^ Fintype.card V * s < G'.val (at' (a G) (freePlace y m))})
    (fun G => isOpen_lt continuous_const (Flat.continuous_val _)) fun G hG => Set.mem_iUnion.2 ⟨⟨G, hG⟩, hv _⟩
  refine ⟨#t, ∏ G ∈ t, ν G, prod_pos fun G _ => hν G, fun ν' hν' => ?_⟩
  have pow (G : t) : ∃ a' : FreeLegTensors Zi Wo m ν', (IsClosing T m R ν' a' ∧ a' ≠ 0) ∧ ∀ G' : Flat,
      ν G * (m + 1) ^ Fintype.card V * s < G'.val (at' (a G) (freePlace y m)) →
      ν' * (m + 1) ^ Fintype.card V * s ≤ G'.val (at' a' (freePlace y m)) := by
    obtain ⟨n, rfl⟩ := exists_eq_mul_left_of_dvd ((dvd_prod_of_mem ν G.2).trans hν')
    obtain ⟨a', h1, h2, h3⟩ := (hcl G).exists_pow (ha G) n
    refine ⟨a', ⟨h1, h2⟩, fun G' hG' => ?_⟩
    rw [h3, Nat.cast_mul, mul_assoc, mul_assoc, ← mul_assoc (ν G : ℝ)]
    exact mul_le_mul_of_nonneg_left hG'.le n.cast_nonneg
  choose a' h1 h2 using pow
  refine ⟨fun i => a' (t.equivFin.symm i), fun i => h1 _, fun G hG => ?_⟩
  obtain ⟨G₀, hG₀, h⟩ := Set.mem_iUnion₂.1 (ht hG)
  exact ⟨t.equivFin ⟨G₀, hG₀⟩, by simpa only [Equiv.symm_apply_apply] using h2 ⟨G₀, hG₀⟩ G h⟩

theorem abs_wordProd_le {a : ι → FreeLegTensors Zi Wo m ν} (ha : ∀ i, IsClosing T m R ν (a i)) {ord : V → ℕ} {h : ℝ}
    (hT : HasSequentialSubprobabilityBound T ord h) (hR : 0 < R) (w : Fin n → ι) (z) :
    |(wordProd a w z : ℝ)| ≤ Real.exp (n * ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  obtain ⟨u, θ, hθ, he⟩ := isClosing_wordProd ha w
  have := abs_closed_le (u := u) hT hR hθ fun s => (blocks _ n ν).symm (z s)
  rw [← he, Nat.cast_mul] at this
  simpa only [Equiv.apply_symm_apply] using this

theorem near_wordProd (F : Flat) (y : V → E2) (hT : Integral T) (h0 : T ≠ 0) {Y : (∀ v, Zi v × Wo v) → ℚ}
    (hY : Integral Y) {N : ℕ} (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n) {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (at' Y y) ≤ F.val (at' T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν n : ℕ) (ε : ℝ), Flat.V1 (freePlace y m) * Real.log ((n * ν : ℕ) + 1) ≤ ε * (n * ν : ℕ) →
      ∀ {ι : Type} (a : ι → FreeLegTensors Zi Wo m ν), (∀ i, IsClosing T m R ν (a i)) → ∀ w : Fin n → ι,
      ∃ B, Near F (freePlace y m) (wordProd a w) B (N ^ ⌊(1 - κ) * ((n * ν : ℕ) * (m + 1) ^ Fintype.card V)⌋₊)
        (H * ν * n) (ν * (m + 1) ^ Fintype.card V * (F.val (at' T y) + Flat.V1 y * Real.log 4 - κ * η + ε) * n) := by
  obtain ⟨H, hH⟩ := closed_split F y hT h0 hY hN hη hκ hF m R
  refine ⟨H, fun ν n ε hε ι a ha w => ?_⟩
  obtain ⟨u, θ, hθ, he⟩ := isClosing_wordProd ha w
  obtain ⟨A, h1, h2, h3, h4⟩ := hH (n * ν) u θ hθ
  have res : Res (fun z => A fun s => (blocks _ n ν).symm (z s)) A :=
    Res.sub' (fun _ => (blocks _ n ν).symm) fun _ => rfl
  refine ⟨fun z => A fun s => (blocks _ n ν).symm (z s), fun z => h1 _, fun z => ?_, fun z => ?_, fun hne => ?_⟩
  · exact (h2 _).trans_eq (by push_cast; ring_nf)
  · simpa only [← he, Equiv.apply_symm_apply] using h3 fun s => (blocks _ n ν).symm (z s)
  · refine (F.res res _).trans ((h4 (res.ne_zero hne)).trans ?_)
    have := mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ (m + 1) ^ Fintype.card V)
    push_cast at this ⊢
    linarith

end AbcFoundations.Tiling.ClosingSums
