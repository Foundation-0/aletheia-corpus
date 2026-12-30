import AbcConjecture.NumberFields.AllDegrees.Words.Frame.Statement

open Filter Topology
noncomputable section
namespace AbcNumberFields.DegreeFree.Words
open AbcFoundations AbcFoundations.WittJets

private theorem eval_le_eval {α : Type} {L : Type*} [Lattice L] {g h : α → L} (hgh : ∀ a, g a ≤ h a)
    (x : LatticeWord α) : x.eval g ≤ x.eval h := by
  induction x with
  | atom a => exact hgh a
  | sup x y hx hy => exact sup_le_sup hx hy
  | inf x y hx hy => exact inf_le_inf hx hy

private theorem val_sup_sub_le {L : Type*} [Lattice L] [ValLat L] {a b a' b' : L} (h : b ≤ a) (h' : b' ≤ a') :
    val (a ⊔ a') - val (b ⊔ b') ≤ (val a - val b) + (val a' - val b') := by
  have := ValLat.val_mono (inf_le_inf h h')
  linarith [ValLat.modular a a', ValLat.modular b b']

private theorem val_inf_sub_le {L : Type*} [Lattice L] [ValLat L] {a b a' b' : L} (h : b ≤ a) (h' : b' ≤ a') :
    val (a ⊓ a') - val (b ⊓ b') ≤ (val a - val b) + (val a' - val b') := by
  have := ValLat.val_mono (sup_le_sup h h')
  linarith [ValLat.modular a a', ValLat.modular b b']

private theorem tendsto_val_op {L : Type*} [Lattice L] [ValLat L] (op : L → L → L)
    (mono : ∀ {a b a' b' : L}, b ≤ a → b' ≤ a' → op b b' ≤ op a a')
    (bound : ∀ {a b a' b' : L}, b ≤ a → b' ≤ a' → val (op a a') - val (op b b') ≤ (val a - val b) + (val a' - val b'))
    {u v : ℝ → L} {u₀ v₀ : L} (hu₀ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u₀ ≤ u ε) (hv₀ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), v₀ ≤ v ε)
    (hu : Tendsto (fun ε => val (u ε)) (𝓝[>] 0) (𝓝 (val u₀)))
    (hv : Tendsto (fun ε => val (v ε)) (𝓝[>] 0) (𝓝 (val v₀))) :
    Tendsto (fun ε => val (op (u ε) (v ε))) (𝓝[>] 0) (𝓝 (val (op u₀ v₀))) := by
  have hup := (tendsto_const_nhds (x := val (op u₀ v₀))).add ((hu.sub_const (val u₀)).add (hv.sub_const (val v₀)))
  simp only [sub_self, add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hu₀, hv₀] with ε h h' using ValLat.val_mono (mono h h')
  · filter_upwards [hu₀, hv₀] with ε h h'
    linarith [bound h h']

private theorem tendsto_val_step_sub {L : Type*} [RkLat L] (y : Fil L) (c : ℝ) :
    Tendsto (fun ε => val (y.step (c - ε))) (𝓝[>] 0) (𝓝 (val (y.step c))) := by
  have : Nonempty (Set.Iio c) := ⟨⟨c - 1, by simp⟩⟩
  have hglb : IsGLB (Set.range fun b : Set.Iio c => val (y.step b)) (val (y.step c)) := by
    have h := RkLat.isGLB_val_iInf (y.anti.comp_monotone (fun _ _ h => h : Monotone ((↑) : Set.Iio c → ℝ))).directed_ge
    rwa [Function.comp_def, iInf_subtype'', ← y.left c] at h
  refine tendsto_order.2 ⟨fun a' ha' => ?_, fun a' ha' => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ha'.trans_le (ValLat.val_mono (y.anti (by linarith)))
  · obtain ⟨_, ⟨⟨b, hb⟩, rfl⟩, -, hlt⟩ := hglb.exists_between ha'
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (Set.mem_Iio.1 hb))] with ε hε
    exact (ValLat.val_mono (y.anti (show b ≤ c - ε by linarith [hε.2]))).trans_lt hlt

theorem wordLeftLimit : WordLeftLimit := by
  intro α L _ x f b
  have low : ∀ z : LatticeWord α, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      z.eval (fun a => (f a).step (b a)) ≤ z.eval (fun a => (f a).step (b a - ε)) := fun z => by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact eval_le_eval (fun a => (f a).anti (by linarith)) z
  induction x with
  | atom a => exact tendsto_val_step_sub (f a) (b a)
  | sup x y hx hy => exact tendsto_val_op (· ⊔ ·) sup_le_sup val_sup_sub_le (low x) (low y) hx hy
  | inf x y hx hy => exact tendsto_val_op (· ⊓ ·) inf_le_inf val_inf_sub_le (low x) (low y) hx hy

end AbcNumberFields.DegreeFree.Words
