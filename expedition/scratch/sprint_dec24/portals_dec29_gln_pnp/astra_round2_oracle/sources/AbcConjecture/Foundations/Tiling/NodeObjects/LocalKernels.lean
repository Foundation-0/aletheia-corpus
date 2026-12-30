module

public import AbcConjecture.Foundations.Spectral.Degeneration

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.NodeObjects
variable {P V V' V'' : Type} {X : V → Type} {X' : V' → Type} {X'' : V'' → Type}

def LocAt (y' : V' → P) (y : V → P) (p : P) (k : (∀ v, X' v) → (∀ v, X v) → ℚ) : Prop :=
  ∀ a a' b b', (∀ v, y' v = p → a v = a' v) → (∀ v, y v = p → b v = b' v) → k a b = k a' b'

def Loc (y' : V' → P) (y : V → P) (K : (∀ v, X' v) → (∀ v, X v) → ℚ) : Prop :=
  ∃ (s : Finset P) (k : P → (∀ v, X' v) → (∀ v, X v) → ℚ), (∀ p, LocAt y' y p (k p)) ∧
    ∀ a b, K a b = ∏ p ∈ s, k p a b

def kernelImage [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (K : (∀ v, X' v) → (∀ v, X v) → ℚ)
    (T : (∀ v, X v) → ℚ) (a : ∀ v, X' v) : ℚ :=
  ∑ b, K a b * T b

section closure
variable {y' : V' → P} {y : V → P} {K K' : (∀ v, X' v) → (∀ v, X v) → ℚ}

theorem Loc.one : Loc y' y (fun (_ : ∀ v, X' v) (_ : ∀ v, X v) => (1 : ℚ)) :=
  ⟨∅, fun _ _ _ => 1, fun _ _ _ _ _ _ _ => rfl, fun _ _ => by simp⟩

theorem LocAt.loc {p : P} (h : LocAt y' y p K) : Loc y' y K := by
  classical
  refine ⟨{p}, fun q => if q = p then K else fun _ _ => 1, fun q a a' b b' ha hb => ?_, fun a b => by simp⟩
  by_cases hq : q = p
  · subst hq; simpa using h a a' b b' ha hb
  · simp [hq]

theorem Loc.exists_superset (h : Loc y' y K) (t : Finset P) :
    ∃ (s : Finset P) (k : P → (∀ v, X' v) → (∀ v, X v) → ℚ), t ⊆ s ∧ (∀ p, LocAt y' y p (k p)) ∧
      ∀ u, s ⊆ u → ∀ a b, K a b = ∏ p ∈ u, k p a b := by
  classical
  obtain ⟨s, k, hk, hK⟩ := h
  refine ⟨t ∪ s, fun p => if p ∈ s then k p else fun _ _ => 1, subset_union_left, fun p a a' b b' ha hb => ?_,
    fun u hu a b => ?_⟩
  · by_cases hp : p ∈ s
    · simpa [hp] using hk p a a' b b' ha hb
    · simp [hp]
  · rw [hK, ← prod_subset (subset_union_right.trans hu) (fun p _ hp => by simp [hp])]
    exact prod_congr rfl fun p hp => by simp [hp]

theorem Loc.mul (h : Loc y' y K) (h' : Loc y' y K') : Loc y' y fun a b => K a b * K' a b := by
  classical
  obtain ⟨s, k, -, hk, hK⟩ := h.exists_superset ∅
  obtain ⟨s', k', hs, hk', hK'⟩ := h'.exists_superset s
  refine ⟨s', fun p a b => k p a b * k' p a b, fun p a a' b b' ha hb => ?_, fun a b => ?_⟩
  · simp only [hk p a a' b b' ha hb, hk' p a a' b b' ha hb]
  · simp only [hK s' hs, hK' s' subset_rfl, prod_mul_distrib]

theorem Loc.prod {ι : Type} (t : Finset ι) {L : ι → (∀ v, X' v) → (∀ v, X v) → ℚ} (h : ∀ i ∈ t, Loc y' y (L i)) :
    Loc y' y fun a b => ∏ i ∈ t, L i a b := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Loc.one
  | insert i t hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Loc.congr (h : Loc y' y K) (e : ∀ a b, K' a b = K a b) : Loc y' y K' := by
  have : K' = K := funext fun a => funext (e a)
  rwa [this]

theorem Loc.tables [Fintype V] {Y : V → Type} (y : V → P) (L : ∀ v, Y v → X v → ℚ) :
    Loc y y fun (a : ∀ v, Y v) (b : ∀ v, X v) => ∏ v, L v (a v) (b v) :=
  Loc.prod _ fun v _ => LocAt.loc (p := y v) fun a a' b b' ha hb => by simp only [ha v rfl, hb v rfl]

def Reads (y' : V' → P) (y : V → P) (g : (∀ v, X' v) → ∀ v, X v) : Prop :=
  ∀ v a a', (∀ u, y' u = y v → a u = a' u) → g a v = g a' v

open Classical in
theorem Loc.subst [Fintype V] {g : (∀ v, X' v) → ∀ v, X v} (hg : Reads y' y g) :
    Loc y' y fun a b => if b = g a then (1 : ℚ) else 0 := by
  refine (Loc.prod (univ : Finset V) (L := fun v a b => if b v = g a v then (1 : ℚ) else 0) fun v _ =>
    LocAt.loc (p := y v) fun a a' b b' ha hb => by simp only [hb v rfl, hg v a a' ha]).congr fun a b => ?_
  simp only [prod_ite_zero, prod_const_one, mem_univ, forall_const, funext_iff]

theorem Reads.of_map {h : V → V'} (hy : ∀ v, y' (h v) = y v) (r : ∀ v, X' (h v) → X v) :
    Reads y' y fun (a : ∀ v, X' v) v => r v (a (h v)) :=
  fun v a a' H => by simp only [H (h v) (hy v)]

theorem Loc.comp_reads {U U' : Type} {Y : U → Type} {Y' : U' → Type} {w : U → P} {w' : U' → P} (h : Loc y' y K)
    {g : (∀ u, Y u) → ∀ v, X v} {g' : (∀ u, Y' u) → ∀ v, X' v} (hg : Reads w y g) (hg' : Reads w' y' g') :
    Loc w' w fun a b => K (g' a) (g b) := by
  obtain ⟨s, k, hk, hK⟩ := h
  refine ⟨s, fun p a b => k p (g' a) (g b), fun p a a' b b' ha hb => hk p _ _ _ _ ?_ ?_, fun a b => hK _ _⟩
  · rintro v rfl; exact hg' v a a' ha
  · rintro v rfl; exact hg v b b' hb

end closure

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

theorem kernelMap_add (K : (∀ v, X' v) → (∀ v, X v) → ℚ) (S T : (∀ v, X v) → ℚ) :
    kernelImage K (S + T) = kernelImage K S + kernelImage K T := by
  funext a; simp [kernelImage, mul_add, sum_add_distrib]

theorem kernelImage_zero (K : (∀ v, X' v) → (∀ v, X v) → ℚ) : kernelImage K (0 : (∀ v, X v) → ℚ) = 0 := by
  funext a; simp [kernelImage]

open Classical in
theorem kernelMap_substitution_apply (c : (∀ v, X' v) → ℚ) (g : (∀ v, X' v) → ∀ v, X v) (T : (∀ v, X v) → ℚ) (a : ∀ v, X' v) :
    kernelImage (fun a b => c a * if b = g a then (1 : ℚ) else 0) T a = c a * T (g a) := by
  simp [kernelImage]

def spread {ι : Type} [DecidableEq ι] (β : V → ι) (x₀ m : ∀ v, X v) (i : ι) (v : V) : X v :=
  if β v = i then m v else x₀ v

open Classical in
theorem sum_spread {ι : Type} [Fintype ι] [DecidableEq ι] (β : V → ι) (x₀ : ∀ v, X v)
    (H : (ι → ∀ v, X v) → ℚ) :
    ∑ μ : ι → ∀ v, X v, (∏ i, if ∀ v, β v ≠ i → μ i v = x₀ v then (1 : ℚ) else 0) * H μ =
      ∑ m, H (spread β x₀ m) := by
  have inj : Function.Injective (spread β x₀) := fun m m' h => funext fun v => by
    simpa [spread] using congrFun (congrFun h (β v)) v
  rw [← sum_image (f := H) (s := univ) (fun a _ b _ h => inj h)]
  simp only [prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext μ
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro h
    refine ⟨fun v => μ (β v) v, funext fun i => funext fun v => ?_⟩
    by_cases hv : β v = i
    · simp [spread, hv]
    · simp [spread, hv, h i v hv]
  · rintro ⟨m, rfl⟩ i v hv
    simp [spread, hv]

theorem Loc.comp {y'' : V'' → P} {y : V → P} {y' : V' → P} {K : (∀ v, X'' v) → (∀ v, X v) → ℚ}
    {K' : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : Loc y'' y K) (h' : Loc y y' K') (x₀ : ∀ v, X v) :
    Loc y'' y' fun a c => ∑ b, K a b * K' b c := by
  classical
  obtain ⟨s, k, hs, hk, hK⟩ := h.exists_superset (univ.image y)
  obtain ⟨u, k', hu, hk', hK'⟩ := h'.exists_superset s
  let β : V → u := fun v => ⟨y v, hu (hs (mem_image_of_mem y (mem_univ v)))⟩
  refine ⟨u, fun p a c => ∑ m : ∀ v, X v, (if ∀ v, y v ≠ p → m v = x₀ v then 1 else 0) * (k p a m * k' p m c),
    fun p a a' c c' ha hc => sum_congr rfl fun m _ => ?_, fun a c => ?_⟩
  · rw [hk p a a' m m ha fun _ _ => rfl, hk' p m m c c' (fun _ _ => rfl) hc]
  · rw [← prod_coe_sort u, prod_univ_sum, Fintype.piFinset_univ]
    have := sum_spread β x₀ fun μ => ∏ i : u, k i a (μ i) * k' i (μ i) c
    simp only [prod_mul_distrib] at this ⊢
    refine Eq.trans (sum_congr rfl fun m _ => ?_) (this.symm.trans (sum_congr rfl fun μ _ => ?_))
    · rw [hK u hu, hK' u subset_rfl, ← prod_coe_sort u, ← prod_coe_sort u]
      have hm : ∀ (i : u) v, y v = i → m v = spread β x₀ m i v := fun i v hv => by
        rw [spread, ite_eq_left (Subtype.ext hv)]
      congr 1
      · exact prod_congr rfl fun i _ => hk i _ _ _ _ (fun _ _ => rfl) (hm i)
      · exact prod_congr rfl fun i _ => hk' i _ _ _ _ (hm i) fun _ _ => rfl
    · simp only [β, Ne, Subtype.ext_iff]

theorem kernelImage_kernelImage [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] (K : (∀ v, X'' v) → (∀ v, X v) → ℚ)
    (K' : (∀ v, X v) → (∀ v, X' v) → ℚ) (T : (∀ v, X' v) → ℚ) :
    kernelImage K (kernelImage K' T) = kernelImage (fun a c => ∑ b, K a b * K' b c) T := by
  funext a
  simp only [kernelImage, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

theorem Loc.exists_tables [Fintype V'] {y' : V' → P} {y : V → P} {K : (∀ v, X' v) → (∀ v, X v) → ℚ}
    (h : Loc y' y K) (x₀ : ∀ v, X v) :
    ∃ (s : Finset P) (α : V' → s) (β : V → s) (L : s → (∀ v, X' v) → (∀ v, X v) → ℚ),
      Subtype.val ∘ α = y' ∧ Subtype.val ∘ β = y ∧ open Classical in
      ∀ T x, push α (kernelImage K T) x = tensorImage (X := fun _ => ∀ v, X' v) (Y := fun _ => ∀ v, X v) L (push β T) x := by
  classical
  obtain ⟨s, k, hs, hk, hK⟩ := h.exists_superset (univ.image y ∪ univ.image y')
  let β : V → s := fun v => ⟨y v, hs (mem_union_left _ (mem_image_of_mem y (mem_univ v)))⟩
  let α : V' → s := fun v => ⟨y' v, hs (mem_union_right _ (mem_image_of_mem y' (mem_univ v)))⟩
  refine ⟨s, α, β, fun i a m => (if ∀ v, β v ≠ i → m v = x₀ v then 1 else 0) * k i a m, rfl, rfl, fun T x => ?_⟩
  have := sum_spread β x₀ fun μ => (∏ i : s, k i (x i) (μ i)) * push β T μ
  simp only [tensorImage, prod_mul_distrib, mul_assoc]
  refine Eq.trans (sum_congr rfl fun m _ => ?_) this.symm
  rw [hK s subset_rfl, ← prod_coe_sort s]
  congr 1
  · refine prod_congr rfl fun i _ => hk i _ _ _ _ (fun v hv => ?_) fun v hv => ?_
    · rw [show α v = i from Subtype.ext hv]
    · rw [spread, ite_eq_left (Subtype.ext hv)]
  · simp [push, spread]

theorem val_kernelMap_le_of_local [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] (F : PFun P) {y' : V' → P} {y : V → P}
    {K : (∀ v, X' v) → (∀ v, X v) → ℚ} (h : Loc y' y K) (T : (∀ v, X v) → ℚ) :
    F.val (at' (kernelImage K T) y') ≤ F.val (at' T y) := by
  classical
  by_cases h0 : T = 0
  · rw [h0, kernelImage_zero, F.zero, F.zero]
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 h0
  obtain ⟨s, α, β, L, rfl, rfl, H⟩ := h.exists_tables x₀
  rw [← F.push', ← F.push']
  exact F.res ⟨L, H T⟩ _

end AbcFoundations.Tiling.NodeObjects
