module

public import AbcConjecture.Foundations.Places.ClosedSubobjects
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthPower
public import AbcConjecture.Foundations.Preliminaries.ValuedLattices.Extension

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations
namespace BarExtension
open PP PP.Sub Closed
variable {T : Closed} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' : T.Sub ι}

theorem rel_uniformizerPow_integers_ne_top_of_closed (hS : S ∈ T.C ι) (φ : ℝ) : T.rel S (T.pw φ (T.o.pow ι)) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨rel_o_ne_top hS, (T.fin _ (uniformizerPow_mem_L φ (T.o_mem ι))).2⟩)
    (T.rel_triangle _ _ _)

theorem ell_mono (hS' : S' ∈ T.C ι) (h : S ≤ S') (φ : ℝ) : T.ell S φ ≤ T.ell S' φ :=
  ENNReal.toReal_mono (rel_uniformizerPow_integers_ne_top_of_closed hS' φ) (T.rel_mono_left h _)

theorem rk_mono (hS' : S' ∈ T.C ι) (h : S ≤ S') : T.rk S ≤ T.rk S' := ell_mono hS' h 1

theorem sat_eq (hS : T.Pure S) : T.sat S = S :=
  le_antisymm (sat_le hS.1 hS le_rfl) (pure_sat hS.1 hS.2.1).2.1

theorem map_le_o (t : Matrix κ ι ℤ) (h : S ≤ T.o.pow ι) : S.map t ≤ T.o.pow κ :=
  (map_mono t h).trans (map_pow_le t T.o)

theorem ell_le_add (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (φ : ℝ) :
    T.ell S φ ≤ (T.rel S (T.win φ S')).toReal + T.ell S' φ := by
  have h := T.rel_triangle S (T.win φ S') (T.pw φ (T.o.pow ι))
  rw [win, T.rel_sup_left] at h
  have fin : T.rel S (T.win φ S') ≠ ∞ :=
    ne_top_of_le_ne_top (rel_uniformizerPow_integers_ne_top_of_closed hS φ) (T.rel_anti_right S le_sup_right)
  rw [ell, ell, ← ENNReal.toReal_add fin (rel_uniformizerPow_integers_ne_top_of_closed hS' φ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, rel_uniformizerPow_integers_ne_top_of_closed hS' φ⟩) h

theorem pure_of_tendsto_ell {α : Type} {l : Filter α} [l.NeBot] {A : α → T.Sub ι} (hA : ∀ x, T.Pure (A x))
    (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (h : ∀ φ, Tendsto (fun x => T.ell (A x) φ) l (𝓝 (T.ell S φ))) :
    T.Pure S ∧ Tendsto (fun x => T.rk (A x)) l (𝓝 (T.rk S)) := by
  refine ⟨(pure_iff_ell hS ho).2 fun φ hφ => tendsto_nhds_unique (h φ) ?_, h 1⟩
  exact ((h 1).const_mul φ).congr fun x => ((pure_iff_ell (hA x).1 (hA x).2.1).1 (hA x) φ hφ).symm

theorem exists_pure_up {A : ℕ → T.Sub ι} (hA : ∀ n, T.Pure (A n)) (mono : Monotone A) :
    ∃ S, T.Pure S ∧ (∀ n, A n ≤ S) ∧ Tendsto (fun n => T.rk (A n)) atTop (𝓝 (T.rk S)) := by
  obtain ⟨⟨hS, le, lub⟩, lim⟩ := exists_closedSup (A := fun t : ℝ≥0 => A ⌊t⌋₊) (fun _ => (hA _).1)
    (mono.comp Nat.floor_mono) o_mem_C fun _ => (hA _).2.1
  set S := T.csup (Set.range fun t : ℝ≥0 => A ⌊t⌋₊)
  have le' : ∀ n, A n ≤ S := fun n => le _ ⟨n, by simp⟩
  have ho : S ≤ T.o.pow ι := lub _ o_mem_C (by rintro _ ⟨t, rfl⟩; exact (hA _).2.1)
  refine (fun h => ⟨S, h.1, le', h.2⟩) (pure_of_tendsto_ell hA hS ho fun φ => ?_)
  have lim' : Tendsto (fun n => (T.rel S (T.win φ (A n))).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using lim'.const_sub (T.ell S φ)) tendsto_const_nhds
    (fun n => ?_) fun n => ell_mono hS (le' n) φ
  exact sub_le_iff_le_add'.2 (ell_le_add hS (hA n).1 φ)

theorem exists_pure_down {A : ℕ → T.Sub ι} (hA : ∀ n, T.Pure (A n)) (anti : Antitone A) :
    ∃ S, T.Pure S ∧ (∀ n, S ≤ A n) ∧ Tendsto (fun n => T.rk (A n)) atTop (𝓝 (T.rk S)) := by
  obtain ⟨⟨hS, le, -⟩, lim⟩ := exists_closed_inf_tendsto_rel_window (A := fun t : ℝ => A ⌊t⌋₊) (fun _ => (hA _).1)
    (anti.comp_monotone Nat.floor_mono)
  set S := T.closedInf (Set.range fun t : ℝ => A ⌊t⌋₊)
  have le' : ∀ n, S ≤ A n := fun n => le _ ⟨n, by simp⟩
  refine (fun h => ⟨S, h.1, le', h.2⟩) (pure_of_tendsto_ell hA hS ((le' 0).trans (hA 0).2.1) fun φ => ?_)
  have lim' : Tendsto (fun n => (T.rel (A n) (T.win φ S)).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((lim φ).comp tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using lim'.add_const (T.ell S φ))
    (fun n => ell_mono (hA n).1 (le' n) φ) fun n => ell_le_add (hA n).1 hS φ

variable (T ι) in
def PureSub : Type := {S : T.Sub ι // T.Pure S}

def pureSaturation (S : T.Sub ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : PureSub T ι := ⟨T.sat S, (pure_sat hS ho).1⟩

instance : SemilatticeInf (PureSub T ι) := Subtype.semilatticeInf fun _ _ => Pure.inf

theorem le_pureSaturation (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : S ≤ (pureSaturation S hS ho).1 := (pure_sat hS ho).2.1

instance : Lattice (PureSub T ι) where
  sup X Y := pureSaturation (X.1 ⊔ Y.1) ((T.C ι).sup_mem X.2.1 Y.2.1) (sup_le X.2.2.1 Y.2.2.1)
  le_sup_left _ _ := le_sup_left.trans (le_pureSaturation _ _)
  le_sup_right _ _ := le_sup_right.trans (le_pureSaturation _ _)
  sup_le X Y Z h h' := sat_le ((T.C ι).sup_mem X.2.1 Y.2.1) Z.2 (sup_le h h')
  __ := (inferInstance : SemilatticeInf (PureSub T ι))

theorem rk_modular (X Y : PureSub T ι) : T.rk (X ⊔ Y).1 + T.rk (X ⊓ Y).1 = T.rk X.1 + T.rk Y.1 := by
  have e := rk_sat_sup X.2.1 X.2.2.1 Y.2.1 Y.2.2.1
  rwa [sat_eq X.2, sat_eq Y.2, sat_eq (X.2.inf Y.2)] at e

theorem rk_strictMono : StrictMono fun X : PureSub T ι => T.rk X.1 := fun X Y h =>
  lt_of_not_ge fun h' => h.ne (Subtype.ext (X.2.eq_of_le Y.2 h.le h'))

instance : ValLat (PureSub T ι) where
  val X := T.rk X.1
  modular := rk_modular
  strict := rk_strictMono
  up A h _ := (exists_pure_up (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩
  down A h _ := (exists_pure_down (fun n => (A n).2) h).elim fun S hS => ⟨⟨S, hS.1⟩, hS.2⟩

def saturatedImage (t : Matrix κ ι ℤ) (X : PureSub T ι) : PureSub T κ :=
  pureSaturation (X.1.map t) (T.map_mem'' t _ X.2.1) (map_le_o t X.2.2.1)

theorem saturatedImage_mono (t : Matrix κ ι ℤ) : Monotone (saturatedImage (T := T) t) := fun X Y h =>
  sat_le (T.map_mem'' t _ X.2.1) (saturatedImage t Y).2 ((map_mono t h).trans (le_pureSaturation _ _))

theorem rk_eq_map_add_ker (hS : T.Pure S) (t : Matrix κ ι ℤ) :
    T.rk S = T.rk (T.sat (S.map t)) + T.rk (S ⊓ comap t ⊥) := by
  have e := rk_sat_map t hS.1 hS.2.1
  rwa [sat_eq hS, sat_eq (hS.inf_comap t pure_bot.1)] at e

theorem d1_saturatedImage_le (t : Matrix κ ι ℤ) (X Y : PureSub T ι) : ValLat.d1 (saturatedImage t X) (saturatedImage t Y) ≤ ValLat.d1 X Y := by
  refine ValLat.d1_map_le_of_sub_le (saturatedImage_mono t) (fun X Y h => ?_) X Y
  have h' : T.rk (Y.1 ⊓ comap t ⊥) ≤ T.rk (X.1 ⊓ comap t ⊥) :=
    rk_mono (X.2.inf_comap t pure_bot.1).1 (inf_le_inf_right _ h)
  change T.rk (T.sat (X.1.map t)) - T.rk (T.sat (Y.1.map t)) ≤ T.rk X.1 - T.rk Y.1
  linarith [rk_eq_map_add_ker X.2 t, rk_eq_map_add_ker Y.2 t]

end BarExtension
end AbcFoundations
