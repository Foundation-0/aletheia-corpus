module

public import AbcConjecture.Foundations.HadamardValuedLattices.RelativeLengthLemmas
public import AbcConjecture.Foundations.HadamardValuedLattices.RealUltralimit

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace AbcFoundations.LengthUltraproduct
universe u
variable {R : Type} [CommRing R] {I : Type} (𝒰 : Ultrafilter I) (M : I → PreLen.{u} R)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem tendsto_limUnder (f : I → ℝ≥0∞) : Tendsto f 𝒰 (𝓝 (limUnder (𝒰 : Filter I) f)) :=
  tendsto_nhds_limUnder ⟨_, (𝒰.map f).le_nhds_lim⟩

def limRel (A B : (PP.pi fun i => (M i).toPP).Sub ι) : ℝ≥0∞ :=
  limUnder (𝒰 : Filter I) fun i => (M i).rel (PP.piComp A i) (PP.piComp B i)

theorem tendsto_limRel (S T : ∀ i, (M i).toPP.Sub ι) :
    Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰 (𝓝 (limRel 𝒰 M (PP.piSub S) (PP.piSub T))) := by
  rw [limRel, PP.piComp_piSub, PP.piComp_piSub]
  exact tendsto_limUnder 𝒰 _

theorem isPreLen_limRel : IsPreLen (PP.pi fun i => (M i).toPP) (limRel 𝒰 M) where
  rel_of_le {ι _ A B} h := by
    obtain ⟨S, rfl⟩ := PP.piSub_bijective.2 A
    obtain ⟨T, rfl⟩ := PP.piSub_bijective.2 B
    refine tendsto_nhds_unique (tendsto_limRel 𝒰 M S T) ?_
    simp only [fun i => (M i).rel_of_le (PP.piSub_le.1 h i), tendsto_const_nhds]
  rel_inf {ι _} A B := by
    obtain ⟨S, rfl⟩ := PP.piSub_bijective.2 A
    obtain ⟨T, rfl⟩ := PP.piSub_bijective.2 B
    rw [← PP.piSub_inf]
    refine tendsto_nhds_unique (tendsto_limRel 𝒰 M S (S ⊓ T)) ?_
    simpa only [Pi.inf_apply, PreLen.rel_inf] using tendsto_limRel 𝒰 M S T
  rel_add {ι _ A B C} h h' := by
    obtain ⟨S, rfl⟩ := PP.piSub_bijective.2 A
    obtain ⟨T, rfl⟩ := PP.piSub_bijective.2 B
    obtain ⟨V, rfl⟩ := PP.piSub_bijective.2 C
    refine tendsto_nhds_unique (tendsto_limRel 𝒰 M S V) ?_
    simpa only [fun i => (M i).rel_add (PP.piSub_le.1 h i) (PP.piSub_le.1 h' i)] using
      (tendsto_limRel 𝒰 M S T).add (tendsto_limRel 𝒰 M T V)
  rel_map {ι κ _ _} t A B := by
    obtain ⟨S, rfl⟩ := PP.piSub_bijective.2 A
    obtain ⟨T, rfl⟩ := PP.piSub_bijective.2 B
    rw [← PP.piSub_map, ← PP.piSub_sup, ← PP.piSub_comap]
    refine tendsto_nhds_unique (tendsto_limRel 𝒰 M _ T) ?_
    simpa only [Pi.sup_apply, PreLen.rel_map] using tendsto_limRel 𝒰 M S fun i => (T i).comap t

abbrev pre : PreLen.{u} R := PreLen.of (PP.pi fun i => (M i).toPP) (limRel 𝒰 M) (isPreLen_limRel 𝒰 M)

def sym (N : PreLen.{u} R) (A B : N.toPP.Sub ι) : ℝ≥0∞ := N.rel A B + N.rel B A

theorem sym_triangle (N : PreLen.{u} R) (A B C : N.toPP.Sub ι) : sym N A C ≤ sym N A B + sym N B C := by
  rw [sym, sym, sym, add_add_add_comm, add_comm (N.rel B A)]
  exact add_le_add (N.rel_triangle A B C) (N.rel_triangle C B A)

theorem tendsto_sym (S T : ∀ i, (M i).toPP.Sub ι) :
    Tendsto (fun i => sym (M i) (S i) (T i)) 𝒰 (𝓝 (sym (pre 𝒰 M) (PP.piSub S) (PP.piSub T))) :=
  (tendsto_limRel 𝒰 M S T).add (tendsto_limRel 𝒰 M T S)

theorem sym_le_of_tendsto {N : PreLen.{u} R} {T : ℕ → N.toPP.Sub ι} {B : N.toPP.Sub ι}
    (hB : Tendsto (fun n => sym N (T n) B) atTop (𝓝 0)) {j : ℕ} {δ : ℝ≥0∞}
    (h : ∀ n ≥ j, sym N (T j) (T n) ≤ δ) : sym N (T j) B ≤ δ := by
  refine ge_of_tendsto (x := atTop) (f := fun n => δ + sym N (T n) B) (by simpa using hB.const_add δ) ?_
  exact (eventually_ge_atTop j).mono fun n hn => (sym_triangle N _ _ _).trans (add_le_add (h n hn) le_rfl)

theorem exists_end_term {N : PreLen.{u} R} (T : ℕ → N.toPP.Sub ι) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (m : ℕ∞) (hm : m = ⊤ → N.Complete) (h : ∀ n : ℕ, n < m → ∀ j ≤ n, sym N (T j) (T n) ≤ δ j) :
    ∃ B, ∀ j : ℕ, j < m → sym N (T j) B ≤ δ j := by
  induction m using ENat.recTopCoe with
  | top =>
    have tail : ∀ j, ∀ n ≥ j, sym N (T j) (T n) ≤ δ j := fun j n hn => h n (ENat.natCast_lt_top n) j hn
    obtain ⟨B, hB⟩ := (hm rfl).exists_lim T fun ε hε => by
      obtain ⟨k, hk⟩ := (ENNReal.tendsto_atTop_zero.1 hδ) ε hε
      refine ⟨k, fun a ha b hb => ?_⟩
      rcases le_total a b with l | l
      · exact (le_self_add.trans (tail a b l)).trans (hk a ha)
      · exact (le_add_self.trans (tail b a l)).trans (hk b hb)
    exact ⟨B, fun j _ => sym_le_of_tendsto hB (tail j)⟩
  | coe m =>
    refine ⟨T (m - 1), fun j hj => ?_⟩
    have hj' : j < m := by exact_mod_cast hj
    exact h (m - 1) (by exact_mod_cast (by omega : m - 1 < m)) j (by omega)

theorem exists_diag_family (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).Complete)
    (S : ℕ → ∀ i, (M i).toPP.Sub ι) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ n, ∀ j ≤ n, sym (pre 𝒰 M) (PP.piSub (S j)) (PP.piSub (S n)) < δ j) :
    ∃ B, ∀ j, sym (pre 𝒰 M) (PP.piSub (S j)) B ≤ δ j := by
  obtain ⟨s, hs, hc⟩ := hc
  have near : ∀ n, ∀ᶠ i in (𝒰 : Filter I), ∀ j ≤ n, sym (M i) (S j i) (S n i) ≤ δ j := fun n =>
    (Set.finite_le_nat n).eventually_all.2 fun j hj =>
      ((tendsto_sym 𝒰 M (S j) (S n)).eventually_lt_const (h n j hj)).mono fun _ => le_of_lt
  obtain ⟨m, hm, hp⟩ := exists_diag_top 𝒰 (fun n i => i ∈ s n ∧ ∀ j ≤ n, sym (M i) (S j i) (S n i) ≤ δ j)
    fun n => Eventually.and (hs n) (near n)
  choose B hB using fun i => exists_end_term (fun n => S n i) hδ (m i)
    (fun e => hc i fun n => (hp i n (e ▸ ENat.natCast_lt_top n)).1) fun n hn => (hp i n hn).2
  refine ⟨PP.piSub B, fun j => le_of_tendsto (tendsto_sym 𝒰 M (S j) B) ?_⟩
  exact (hm (j + 1)).mono fun i hi => hB i j (lt_of_lt_of_le (by exact_mod_cast j.lt_succ_self) hi)

theorem complete_of_fast {N : PreLen.{u} R} {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0)) (pos : ∀ j, 0 < δ j)
    (h : ∀ ι [Fintype ι] (A : ℕ → N.toPP.Sub ι), (∀ n, ∀ j ≤ n, sym N (A j) (A n) < δ j) →
      ∃ B, ∀ j, sym N (A j) B ≤ δ j) : N.Complete := by
  refine PreLen.complete_of_lim fun ι _ A hA => ?_
  have cauchy : ∀ j, ∃ k, ∀ a ≥ k, ∀ b ≥ k, sym N (A a) (A b) < δ j := fun j => by
    obtain ⟨ε, h₀, h₁⟩ := exists_between (pos j)
    obtain ⟨k, hk⟩ := hA (ε / 2) (ENNReal.half_pos h₀.ne')
    refine ⟨k, fun a ha b hb => lt_of_le_of_lt ?_ h₁⟩
    exact (add_le_add (hk a ha b hb) (hk b hb a ha)).trans_eq (ENNReal.add_halves ε)
  choose k₀ hk₀ using cauchy
  have le_k : ∀ {j n}, j ≤ n → k₀ j ≤ partialSups k₀ n := fun l => le_partialSups_of_le k₀ l
  obtain ⟨B, hB⟩ := h ι (fun n => A (partialSups k₀ n)) fun n j l => hk₀ j _ (le_k le_rfl) _ (le_k l)
  refine ⟨B, ENNReal.tendsto_atTop_zero.2 fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := ENNReal.tendsto_atTop_zero.1 hδ (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨k₀ j, fun n hn => (sym_triangle N _ (A (partialSups k₀ j)) B).trans ?_⟩
  refine le_trans (add_le_add (hk₀ j _ hn _ (le_k le_rfl)).le (hB j)) ?_
  exact (add_le_add (hj j le_rfl) (hj j le_rfl)).trans_eq (ENNReal.add_halves ε)

theorem complete_pre (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).Complete) :
    (pre 𝒰 M).Complete := by
  refine complete_of_fast ENNReal.tendsto_inv_nat_nhds_zero (fun j => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top j))
    fun ι _ A hA => ?_
  choose S hS using fun n => PP.piSub_bijective.2 (A n)
  obtain rfl : A = fun n => PP.piSub (S n) := funext fun n => (hS n).symm
  exact exists_diag_family 𝒰 M hc S ENNReal.tendsto_inv_nat_nhds_zero hA

theorem exists_len (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ∀ i, (∀ n, i ∈ s n) → (M i).Complete) :
    ∃ (N : Len.{u} R) (φ : (PP.pi fun i => (M i).toPP).Hom N.toPP), (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
      ∀ ι [Fintype ι] (S T : ∀ i, (M i).toPP.Sub ι), Tendsto (fun i => (M i).rel (S i) (T i)) 𝒰
        (𝓝 (N.rel (φ.app ι (PP.piSub S)) (φ.app ι (PP.piSub T)))) := by
  obtain ⟨N, φ, hs, h⟩ := (pre 𝒰 M).exists_len (complete_pre 𝒰 M hc)
  exact ⟨N, φ, hs, fun ι _ S T => (h ι _ _).symm ▸ tendsto_limRel 𝒰 M S T⟩

end AbcFoundations.LengthUltraproduct
