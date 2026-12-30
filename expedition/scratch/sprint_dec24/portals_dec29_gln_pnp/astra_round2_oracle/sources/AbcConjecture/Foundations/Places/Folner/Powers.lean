module

public import AbcConjecture.Foundations.Places.Folner.Defs
import AbcConjecture.Foundations.Places.FolnerCopies.Family
import AbcConjecture.Foundations.Places.FolnerCopies.Sets

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard FolnerCopies
set_option warn.classDefReducibility false
universe u

section Estimate
variable (P : PModel) {f : SysFun Name} (hf : Under LeveledPartitionParty.Plus P.J f) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {v : Matrix ρ κ ℤ} (hv : HasUnits v) (β : κ → ℝ)
include hf hv

private theorem abs_drop_le {I I' : Finset Name} (hd : Disjoint I I') {a b : κ → LeveledPartitionParty Name}
    (ha : ∀ i, (a i).IsOn I) (hb : ∀ i, (b i).IsOn I') :
    |f ⟨v, fun i => (a i).add (b i), β⟩ - f ⟨v, a, β⟩| ≤ ∑ i, (b i).norm := by
  have plus : ∀ i, (a i).Plus := fun i => ⟨I, ha i⟩
  have plus' : ∀ i, ((a i).add (b i)).Plus := fun i => ⟨_, (ha i).add (hb i) hd⟩
  have dist_eq : ∀ i, dist (P.F (a i)) (P.F ((a i).add (b i))) = (b i).norm := fun i => by
    rw [P.add I I' _ _ (ha i) (hb i) hd, dist_box_self, (P.rep.mean_eq isLeveledPartitionPartyClass_plus P.model ⟨I', hb i⟩).2]
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · refine (hf.sub_le isLeveledPartitionPartyClass_plus P.model ⟨v, fun i => (a i).add (b i), β⟩ a ⟨plus', hv⟩ plus).trans
      (Finset.sum_le_sum fun i _ => ?_)
    rw [← dist_eq, dist_comm]
    exact P.rep.pair_zero_le isLeveledPartitionPartyClass_plus P.model (plus' i) (plus i)
  · refine (hf.sub_le isLeveledPartitionPartyClass_plus P.model ⟨v, a, β⟩ _ ⟨plus, hv⟩ plus').trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← dist_eq]
    exact P.rep.pair_zero_le isLeveledPartitionPartyClass_plus P.model (plus i) (plus' i)

private theorem abs_family_le {m : ℕ} {I : Fin m → Finset Name} {A A' : Type} [DecidableEq A] [DecidableEq A']
    (𝓕 : Family I A) (𝓖 : Family I A') {t : Finset A} (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a)
    {x : κ → Fin m → LeveledPartitionParty Name} (hx : ∀ i j, (x i j).IsOn (I j))
    (total : ∀ i, (𝓕.ap 𝓕.s (x i)).norm = (𝓖.ap 𝓖.s (x i)).norm) :
    |f ⟨v, fun i => 𝓕.ap 𝓕.s (x i), β⟩ - f ⟨v, fun i => 𝓖.ap 𝓖.s (x i), β⟩| ≤
      2 * ∑ i, (𝓕.ap (𝓕.s \ t) (x i)).norm := by
  obtain ⟨g, ren, hg⟩ := 𝓕.exists_renaming 𝓖 ht inj mem hj hw
  have on := fun i => 𝓕.isOn_ap (hx i) ht
  have on' := fun i => 𝓖.isOn_ap (hx i) mem
  have off := fun i => 𝓕.isOn_ap (hx i) (Finset.sdiff_subset (t := t))
  have off' := fun i => 𝓖.isOn_ap (hx i) (Finset.sdiff_subset (t := t.image e))
  have matched : f ⟨v, fun i => 𝓖.ap (t.image e) (x i), β⟩ = f ⟨v, fun i => 𝓕.ap t (x i), β⟩ := by
    simpa only [Sys.mapLeveledPartitionParty, fun i => hg (x i) (hx i)] using
      hf.laws.move ⟨v, fun i => 𝓕.ap t (x i), β⟩ g ⟨fun i => ⟨_, on i⟩, hv⟩ ren
  have rest : ∀ i, (𝓖.ap (𝓖.s \ t.image e) (x i)).norm = (𝓕.ap (𝓕.s \ t) (x i)).norm := fun i => by
    have sq := congrArg (· ^ 2) (total i)
    simp only [𝓕.ap_split ht, 𝓖.ap_split mem] at sq
    rw [LeveledPartitionParty.norm_add_sq (on i) (off i) (𝓕.disjoint_split ht),
      LeveledPartitionParty.norm_add_sq (on' i) (off' i) (𝓖.disjoint_split mem), ← hg (x i) (hx i),
      LeveledPartitionParty.Plus.norm_move ⟨_, on i⟩ ren, add_right_inj] at sq
    exact (sq_eq_sq₀ (LeveledPartitionParty.norm_nonneg _) (LeveledPartitionParty.norm_nonneg _)).1 sq.symm
  have left := abs_drop_le P hf hv β (𝓕.disjoint_split ht) on off
  have right := abs_drop_le P hf hv β (𝓖.disjoint_split mem) on' off'
  simp only [← 𝓕.ap_split ht, ← 𝓖.ap_split mem, matched, rest] at left right
  rw [abs_sub_comm] at right
  linarith [abs_sub_le (f ⟨v, fun i => 𝓕.ap 𝓕.s (x i), β⟩) (f ⟨v, fun i => 𝓕.ap t (x i), β⟩)
    (f ⟨v, fun i => 𝓖.ap 𝓖.s (x i), β⟩)]

omit hf hv in
private theorem norm_rest_le {m : ℕ} {W : CopyWord} (c : Copies m) {δ : ℝ} (hδ : 0 ≤ δ) {T : Fin m → Finset ℕ}
    (hT : ∀ j, ∑ n ∈ W.s \ T j, W.w n ^ 2 ≤ δ ^ 2) {x : Fin m → LeveledPartitionParty Name} (hx : ∀ j, (x j).IsOn (c.I j)) :
    ((power W c).ap ((power W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) x).norm ≤
      δ * √(∑ j, (x j).norm ^ 2) := by
  have rest : ((power W c).s \ Finset.univ.sigma fun j => Finset.univ ×ˢ T j) =
      Finset.univ.sigma fun j => Finset.univ ×ˢ (W.s \ T j) := by
    ext a
    simp [power]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [(power W c).norm_ap_sq hx Finset.sdiff_subset, rest, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum, Finset.sum_sigma]
  refine Finset.sum_le_sum fun j _ => ?_
  have pos : (0 : ℝ) < c.q j := Nat.cast_pos.2 (c.pos j)
  simp only [power, Finset.sum_product, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    div_pow, Real.sq_sqrt pos.le, ← Finset.sum_mul]
  calc _ = (∑ n ∈ W.s \ T j, W.w n ^ 2) * (x j).norm ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hT j) (sq_nonneg _)

private theorem abs_pow_le {m : ℕ} {W : CopyWord} (c : Copies m) {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ j, ∃ T e, Absorbs W (c.q j) (δ ^ 2) T e) {x : κ → Fin m → LeveledPartitionParty Name}
    (hx : ∀ i j, (x i j).IsOn (c.I j)) :
    |f ⟨v, fun i => W.ap (c.pow (x i)), β⟩ - f ⟨v, fun i => W.ap (LeveledPartitionParty.addList (List.ofFn (x i))), β⟩| ≤
      δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := by
  classical
  choose T e h using hW
  have mem : ∀ {a : Σ j, Fin (c.q j) × ℕ}, a ∈ (Finset.univ.sigma fun j => Finset.univ ×ˢ T j) → a.2.2 ∈ T a.1 :=
    fun ha => (Finset.mem_product.1 (Finset.mem_sigma.1 ha).2).2
  have bound := abs_family_le P hf hv β (power W c) (plain W c) (t := Finset.univ.sigma fun j => Finset.univ ×ˢ T j)
    (Finset.sigma_mono Finset.Subset.rfl fun j => Finset.product_subset_product_right (h j).sub)
    (e := fun a => (a.1, e a.1 a.2)) ?_ ?_ (fun _ _ => rfl) (fun a ha => (h a.1).weight _ _ (mem ha)) hx fun i => ?_
  · simp only [ap_power W c (hx _), ap_plain W c (hx _)]
    refine bound.trans ?_
    rw [mul_left_comm, Finset.mul_sum Finset.univ _ δ]
    gcongr with i
    exact norm_rest_le c hδ (fun j => (h j).rest) (hx i)
  · rintro ⟨j, a⟩ ⟨j', a'⟩ eq
    obtain ⟨rfl, eq⟩ := Prod.mk.inj eq
    exact congrArg (Sigma.mk j) ((h j).inj eq)
  · exact Finset.image_subset_iff.2 fun a ha => Finset.mem_product.2 ⟨Finset.mem_univ _, (h a.1).mem _ _ (mem ha)⟩
  · rw [← ap_power W c (hx i), ← ap_plain W c (hx i), W.norm_ap (c.plus_pow (hx i)).1,
      W.norm_ap (c.plus_pow (hx i)).2, c.norm_pow (hx i)]
end Estimate

private theorem keptByPowers (P : PModel) {f f' : SysFun Name} (hf : Under LeveledPartitionParty.Plus P.J f) {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) (lim : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys Name ρ κ),
      s.Valid LeveledPartitionParty.Plus → Tendsto (fun i => f (s.mapLeveledPartitionParty (word i).ap)) l (𝓝 (f' s))) : KeptByPowers f' := by
  intro m c ρ κ _ _ _ v x β hv hx
  have diff := ((lim ⟨v, fun i => c.pow (x i), β⟩ ⟨fun i => (c.plus_pow (hx i)).1, hv⟩).sub
    (lim ⟨v, fun i => LeveledPartitionParty.addList (List.ofFn (x i)), β⟩ ⟨fun i => (c.plus_pow (hx i)).2, hv⟩)).abs
  have small : ∀ δ : ℝ, 0 < δ → _ ≤ δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2)) := fun δ hδ =>
    le_of_tendsto diff <| ((eventually_all.2 fun j => eventually_absorbs (c.pos j) (pow_pos hδ 2)).filter_mono hl).mono
      fun _ h => abs_pow_le P hf hv β c hδ.le h hx
  have lim₀ : Tendsto (fun δ : ℝ => δ * (2 * ∑ i, √(∑ j, (x i j).norm ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, id] using (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (a := (0 : ℝ)) _
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto lim₀ (eventually_mem_nhdsWithin.mono small)))

theorem exists_folner : ∃ W : ℕ → CopyWord, CopyWord.Fine W ∧ ∀ (P : PModel) (𝒰 : Ultrafilter ℕ) J Δ,
    (𝒰 : Filter ℕ) ≤ atTop → P.IsWordLim W 𝒰 J Δ → KeptByPowers J ∧ ∀ ℓ, ℓ.Prime → KeptByPowers (Δ ℓ) :=
  ⟨word, fine_word, fun P _ _ _ h𝒰 lim => ⟨keptByPowers P P.model.under h𝒰 fun s hs => (lim s hs).1,
    fun ℓ hℓ => keptByPowers P (P.model.under_prime hℓ) h𝒰 fun s hs => (lim s hs).2 ℓ hℓ⟩⟩

end AbcFoundations
