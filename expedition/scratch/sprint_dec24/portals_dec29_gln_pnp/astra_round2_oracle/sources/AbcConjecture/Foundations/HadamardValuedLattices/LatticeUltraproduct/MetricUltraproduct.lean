module

public import AbcConjecture.Foundations.HadamardValuedLattices.ValuedLatticeLemmas
public import AbcConjecture.Foundations.HadamardValuedLattices.RealUltralimit

@[expose] public section

open Filter Topology
noncomputable section
namespace AbcFoundations.LatticeUltraproduct
open ValLat
universe u

variable {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, RkLat (L i)]

def Near (a b : ∀ i, L i) : Prop := Tendsto (fun i => d1 (a i) (b i)) 𝒰 (𝓝 0)

variable {𝒰 L}

theorem Near.of_le {a b : ∀ i, L i} {f : I → ℝ} (hf : Tendsto f 𝒰 (𝓝 0)) (h : ∀ i, d1 (a i) (b i) ≤ f i) :
    Near 𝒰 L a b := squeeze_zero (fun _ => d1_nonneg ..) h hf

theorem Near.of_eventuallyEq {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : Near 𝒰 L a b :=
  tendsto_const_nhds.congr' (h.mono fun i hi => by simp only [hi, d1_self])

theorem Near.symm {a b : ∀ i, L i} (h : Near 𝒰 L a b) : Near 𝒰 L b a := .of_le h fun _ => (d1_comm ..).le

theorem Near.trans {a b c : ∀ i, L i} (h : Near 𝒰 L a b) (h' : Near 𝒰 L b c) : Near 𝒰 L a c :=
  .of_le (by simpa using Tendsto.add h h') fun i => d1_triangle _ (b i) _

theorem Near.sup {a a' b b' : ∀ i, L i} (h : Near 𝒰 L a a') (h' : Near 𝒰 L b b') : Near 𝒰 L (a ⊔ b) (a' ⊔ b') := by
  have h₁ : Near 𝒰 L (a ⊔ b) (a' ⊔ b) := .of_le h fun _ => d1_sup_le ..
  have h₂ : Near 𝒰 L (b ⊔ a') (b' ⊔ a') := .of_le h' fun _ => d1_sup_le ..
  rw [sup_comm b, sup_comm b'] at h₂
  exact h₁.trans h₂

theorem Near.inf {a a' b b' : ∀ i, L i} (h : Near 𝒰 L a a') (h' : Near 𝒰 L b b') : Near 𝒰 L (a ⊓ b) (a' ⊓ b') := by
  have h₁ : Near 𝒰 L (a ⊓ b) (a' ⊓ b) := .of_le h fun _ => d1_inf_le ..
  have h₂ : Near 𝒰 L (b ⊓ a') (b' ⊓ a') := .of_le h' fun _ => d1_inf_le ..
  rw [inf_comm b, inf_comm b'] at h₂
  exact h₁.trans h₂

variable (𝒰 L)

def nearSetoid : Setoid (∀ i, L i) := ⟨Near 𝒰 L, fun _ => .of_eventuallyEq (.of_forall fun _ => rfl), .symm, .trans⟩

def LatticeMetricUltraproduct : Type u := Quotient (nearSetoid 𝒰 L)

variable {L}

def LatticeMetricUltraproduct.mk (a : ∀ i, L i) : LatticeMetricUltraproduct 𝒰 L := Quotient.mk (nearSetoid 𝒰 L) a

variable {𝒰}

theorem LatticeMetricUltraproduct.mk_surj : Function.Surjective (LatticeMetricUltraproduct.mk 𝒰 (L := L)) := Quotient.mk_surjective

theorem LatticeMetricUltraproduct.mk_eq {a b : ∀ i, L i} : LatticeMetricUltraproduct.mk 𝒰 a = LatticeMetricUltraproduct.mk 𝒰 b ↔ Near 𝒰 L a b := Quotient.eq

instance : Max (LatticeMetricUltraproduct 𝒰 L) := ⟨Quotient.map₂ (· ⊔ ·) fun _ _ h _ _ h' => Near.sup h h'⟩
instance : Min (LatticeMetricUltraproduct 𝒰 L) := ⟨Quotient.map₂ (· ⊓ ·) fun _ _ h _ _ h' => Near.inf h h'⟩

theorem LatticeMetricUltraproduct.mk_sup (a b : ∀ i, L i) : LatticeMetricUltraproduct.mk 𝒰 (a ⊔ b) = LatticeMetricUltraproduct.mk 𝒰 a ⊔ LatticeMetricUltraproduct.mk 𝒰 b := rfl
theorem LatticeMetricUltraproduct.mk_inf (a b : ∀ i, L i) : LatticeMetricUltraproduct.mk 𝒰 (a ⊓ b) = LatticeMetricUltraproduct.mk 𝒰 a ⊓ LatticeMetricUltraproduct.mk 𝒰 b := rfl

instance : Lattice (LatticeMetricUltraproduct 𝒰 L) :=
  Lattice.mk'
    (LatticeMetricUltraproduct.mk_surj.forall₂.2 fun a b => congrArg (LatticeMetricUltraproduct.mk 𝒰) (sup_comm a b))
    (LatticeMetricUltraproduct.mk_surj.forall₃.2 fun a b c => congrArg (LatticeMetricUltraproduct.mk 𝒰) (sup_assoc a b c))
    (LatticeMetricUltraproduct.mk_surj.forall₂.2 fun a b => congrArg (LatticeMetricUltraproduct.mk 𝒰) (inf_comm a b))
    (LatticeMetricUltraproduct.mk_surj.forall₃.2 fun a b c => congrArg (LatticeMetricUltraproduct.mk 𝒰) (inf_assoc a b c))
    (LatticeMetricUltraproduct.mk_surj.forall₂.2 fun _ _ => congrArg (LatticeMetricUltraproduct.mk 𝒰) sup_inf_self)
    (LatticeMetricUltraproduct.mk_surj.forall₂.2 fun _ _ => congrArg (LatticeMetricUltraproduct.mk 𝒰) inf_sup_self)

variable (𝒰 L) in
def LatticeMetricUltraproduct.cls : LatticeHom (∀ i, L i) (LatticeMetricUltraproduct 𝒰 L) := ⟨⟨LatticeMetricUltraproduct.mk 𝒰, LatticeMetricUltraproduct.mk_sup⟩, LatticeMetricUltraproduct.mk_inf⟩

theorem LatticeMetricUltraproduct.mk_mono : Monotone (LatticeMetricUltraproduct.mk 𝒰 (L := L)) := OrderHomClass.mono (LatticeMetricUltraproduct.cls 𝒰 L)

theorem LatticeMetricUltraproduct.mk_le_of_eventually {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i ≤ b i) :
    LatticeMetricUltraproduct.mk 𝒰 a ≤ LatticeMetricUltraproduct.mk 𝒰 b :=
  sup_eq_right.1 (LatticeMetricUltraproduct.mk_eq.2 (.of_eventuallyEq (h.mono fun _ hi => sup_eq_right.2 hi)))

instance : BoundedOrder (LatticeMetricUltraproduct 𝒰 L) where
  top := LatticeMetricUltraproduct.mk 𝒰 ⊤
  le_top := LatticeMetricUltraproduct.mk_surj.forall.2 fun _ => LatticeMetricUltraproduct.mk_mono le_top
  bot := LatticeMetricUltraproduct.mk 𝒰 ⊥
  bot_le := LatticeMetricUltraproduct.mk_surj.forall.2 fun _ => LatticeMetricUltraproduct.mk_mono bot_le

theorem exists_upper {a : ℕ → ∀ i, L i} (ha : Monotone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, w n ≤ M) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), a n i ≤ b i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), val (b i) ≤ M + 1 / (k + 1) := by
  obtain ⟨m, hm, hp⟩ := exists_diag_top 𝒰 (fun n i => val (a n i) < M + 1 / (n + 1)) fun n =>
    (hw n).eventually (gt_mem_nhds ((hM n).trans_lt (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨆ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact le_iSup (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have mono : Monotone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (RkLat.isLUB_val_iSup mono.directed_le).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (val_mono (ha h i)).trans (hp i k hi).le
    · exact (hp i n n.2).le.trans (add_le_add_right (Nat.one_div_le_one_div h) M)

theorem exists_lower {a : ℕ → ∀ i, L i} (ha : Antitone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, M ≤ w n) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), b i ≤ a n i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), M - 1 / (k + 1) ≤ val (b i) := by
  obtain ⟨m, hm, hp⟩ := exists_diag_top 𝒰 (fun n i => M - 1 / (n + 1) < val (a n i)) fun n =>
    (hw n).eventually (lt_mem_nhds ((sub_lt_self _ Nat.one_div_pos_of_nat).trans_le (hM n)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨅ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact iInf_le (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have anti : Antitone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (RkLat.isGLB_val_iInf anti.directed_ge).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (hp i k hi).le.trans (val_mono (ha h i))
    · exact (sub_le_sub_left (Nat.one_div_le_one_div h) M).trans (hp i n n.2).le

theorem LatticeMetricUltraproduct.exists_monotone {A : ℕ → LatticeMetricUltraproduct 𝒰 L} (hA : Monotone A) :
    ∃ a : ℕ → ∀ i, L i, Monotone a ∧ ∀ n, LatticeMetricUltraproduct.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => LatticeMetricUltraproduct.mk_surj (A n)
  refine ⟨partialSups r, (partialSups r).monotone, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [partialSups_add_one, LatticeMetricUltraproduct.mk_sup, ih, hr]
    exact sup_eq_right.2 (hA n.le_succ)

theorem LatticeMetricUltraproduct.exists_antitone {A : ℕ → LatticeMetricUltraproduct 𝒰 L} (hA : Antitone A) :
    ∃ a : ℕ → ∀ i, L i, Antitone a ∧ ∀ n, LatticeMetricUltraproduct.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => LatticeMetricUltraproduct.mk_surj (A n)
  refine ⟨fun n => n.rec (r 0) fun k c => c ⊓ r (k + 1), antitone_nat_of_succ_le fun _ => inf_le_left, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [LatticeMetricUltraproduct.mk_inf, ih, hr]
    exact inf_eq_right.2 (hA n.le_succ)

variable {C : ℝ} (hC : ∀ᶠ i in (𝒰 : Filter I), mass (L i) ≤ C)
include hC

theorem tendsto_ultralimit_val (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (ulim 𝒰 fun i => val (a i))) :=
  tendsto_ultralimit_of_bounded 𝒰 (hC.mono fun _ hi => (abs_of_nonneg (RkLat.val_nonneg _)).trans_le ((RkLat.val_le_mass _).trans hi))

theorem Near.ultralimit_val_eq_of_near {a b : ∀ i, L i} (h : Near 𝒰 L a b) :
    (ulim 𝒰 fun i => val (a i)) = ulim 𝒰 fun i => val (b i) :=
  sub_eq_zero.1 <| abs_nonpos_iff.1 <| le_of_tendsto_of_tendsto'
    ((tendsto_ultralimit_val hC a).sub (tendsto_ultralimit_val hC b)).abs h fun _ => abs_val_sub_le ..

def LatticeMetricUltraproduct.val : LatticeMetricUltraproduct 𝒰 L → ℝ := Quotient.lift (fun a => ulim 𝒰 fun i => AbcFoundations.val (a i)) fun _ _ h => Near.ultralimit_val_eq_of_near hC h

theorem LatticeMetricUltraproduct.tendsto_val (a : ∀ i, L i) : Tendsto (fun i => AbcFoundations.val (a i)) 𝒰 (𝓝 (LatticeMetricUltraproduct.val hC (LatticeMetricUltraproduct.mk 𝒰 a))) :=
  tendsto_ultralimit_val hC a

theorem LatticeMetricUltraproduct.modular (A B : LatticeMetricUltraproduct 𝒰 L) : LatticeMetricUltraproduct.val hC (A ⊔ B) + LatticeMetricUltraproduct.val hC (A ⊓ B) = LatticeMetricUltraproduct.val hC A + LatticeMetricUltraproduct.val hC B := by
  obtain ⟨a, rfl⟩ := LatticeMetricUltraproduct.mk_surj A
  obtain ⟨b, rfl⟩ := LatticeMetricUltraproduct.mk_surj B
  exact tendsto_nhds_unique ((LatticeMetricUltraproduct.tendsto_val hC (a ⊔ b)).add (LatticeMetricUltraproduct.tendsto_val hC (a ⊓ b)))
    (((LatticeMetricUltraproduct.tendsto_val hC a).add (LatticeMetricUltraproduct.tendsto_val hC b)).congr fun i => (ValLat.modular (a i) (b i)).symm)

theorem LatticeMetricUltraproduct.strict : StrictMono (LatticeMetricUltraproduct.val hC) := by
  intro A B hAB
  obtain ⟨a, rfl⟩ := LatticeMetricUltraproduct.mk_surj A
  obtain ⟨b, rfl⟩ := LatticeMetricUltraproduct.mk_surj B
  have hb : LatticeMetricUltraproduct.mk 𝒰 (a ⊔ b) = LatticeMetricUltraproduct.mk 𝒰 b := sup_eq_right.2 hAB.le
  rw [← hb] at hAB ⊢
  have hd : Tendsto (fun i => d1 (a i) ((a ⊔ b) i)) 𝒰 (𝓝 (LatticeMetricUltraproduct.val hC (LatticeMetricUltraproduct.mk 𝒰 (a ⊔ b)) - LatticeMetricUltraproduct.val hC (LatticeMetricUltraproduct.mk 𝒰 a))) :=
    ((LatticeMetricUltraproduct.tendsto_val hC (a ⊔ b)).sub (LatticeMetricUltraproduct.tendsto_val hC a)).congr fun i => (d1_of_le le_sup_left).symm
  refine sub_pos.1 ((ge_of_tendsto' hd fun _ => d1_nonneg ..).lt_of_ne fun h => hAB.ne (LatticeMetricUltraproduct.mk_eq.2 ?_))
  rwa [← h] at hd

theorem LatticeMetricUltraproduct.up (A : ℕ → LatticeMetricUltraproduct 𝒰 L) (hA : Monotone A) (hb : BddAbove (Set.range fun n => LatticeMetricUltraproduct.val hC (A n))) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => LatticeMetricUltraproduct.val hC (A n)) atTop (𝓝 (LatticeMetricUltraproduct.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := LatticeMetricUltraproduct.exists_monotone hA
  obtain rfl : A = fun n => LatticeMetricUltraproduct.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, hv⟩ := exists_upper ha (fun n => LatticeMetricUltraproduct.tendsto_val hC (a n)) (le_ciSup hb)
  have hle : ∀ n, LatticeMetricUltraproduct.mk 𝒰 (a n) ≤ LatticeMetricUltraproduct.mk 𝒰 b := fun n => LatticeMetricUltraproduct.mk_le_of_eventually (hab n)
  refine ⟨LatticeMetricUltraproduct.mk 𝒰 b, hle, ?_⟩
  suffices h : LatticeMetricUltraproduct.val hC (LatticeMetricUltraproduct.mk 𝒰 b) = ⨆ n, LatticeMetricUltraproduct.val hC (LatticeMetricUltraproduct.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciSup ((LatticeMetricUltraproduct.strict hC).monotone.comp hA) hb
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ciSup_le fun n => (LatticeMetricUltraproduct.strict hC).monotone (hle n))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (le_of_tendsto (LatticeMetricUltraproduct.tendsto_val hC b) (hv k)).trans (add_le_add_right hk.le _)

theorem LatticeMetricUltraproduct.down (A : ℕ → LatticeMetricUltraproduct 𝒰 L) (hA : Antitone A) (hb : BddBelow (Set.range fun n => LatticeMetricUltraproduct.val hC (A n))) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => LatticeMetricUltraproduct.val hC (A n)) atTop (𝓝 (LatticeMetricUltraproduct.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := LatticeMetricUltraproduct.exists_antitone hA
  obtain rfl : A = fun n => LatticeMetricUltraproduct.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, hv⟩ := exists_lower ha (fun n => LatticeMetricUltraproduct.tendsto_val hC (a n)) (ciInf_le hb)
  have hle : ∀ n, LatticeMetricUltraproduct.mk 𝒰 b ≤ LatticeMetricUltraproduct.mk 𝒰 (a n) := fun n => LatticeMetricUltraproduct.mk_le_of_eventually (hab n)
  refine ⟨LatticeMetricUltraproduct.mk 𝒰 b, hle, ?_⟩
  suffices h : LatticeMetricUltraproduct.val hC (LatticeMetricUltraproduct.mk 𝒰 b) = ⨅ n, LatticeMetricUltraproduct.val hC (LatticeMetricUltraproduct.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciInf ((LatticeMetricUltraproduct.strict hC).monotone.comp_antitone hA) hb
  refine le_antisymm (le_ciInf fun n => (LatticeMetricUltraproduct.strict hC).monotone (hle n)) (le_of_forall_sub_le fun ε hε => ?_)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (sub_le_sub_left hk.le _).trans (ge_of_tendsto (LatticeMetricUltraproduct.tendsto_val hC b) (hv k))

@[reducible] def LatticeMetricUltraproduct.valLat : ValLat (LatticeMetricUltraproduct 𝒰 L) where
  val := LatticeMetricUltraproduct.val hC
  modular := LatticeMetricUltraproduct.modular hC
  strict := LatticeMetricUltraproduct.strict hC
  up := LatticeMetricUltraproduct.up hC
  down := LatticeMetricUltraproduct.down hC

theorem LatticeMetricUltraproduct.val_bot : LatticeMetricUltraproduct.val hC ⊥ = 0 :=
  ultralimit_eq_of_tendsto₂ (tendsto_const_nhds.congr fun _ => RkLat.val_bot.symm)

@[reducible] def LatticeMetricUltraproduct.rkLat : RkLat (LatticeMetricUltraproduct 𝒰 L) := @RkLat.ofValLat _ _ _ (LatticeMetricUltraproduct.valLat hC) (LatticeMetricUltraproduct.val_bot hC)

end AbcFoundations.LatticeUltraproduct
