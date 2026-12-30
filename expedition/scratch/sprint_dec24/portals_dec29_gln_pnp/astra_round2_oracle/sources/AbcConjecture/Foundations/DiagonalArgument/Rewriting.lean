module

public import AbcConjecture.Foundations.DiagonalArgument.ExpansionStep
import AbcConjecture.Foundations.DiagonalArgument.Rewriting.TransferMatrices
import AbcConjecture.Foundations.DiagonalArgument.Rewriting.Flags

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open Fintype (card)
noncomputable section
open W (F)

def Frame.ρ (Fr : Frame) (h i : ℕ) : ℝ := 2 * (2 * (Fr.D * h) + 1) ^ i

section
variable {Z T Xl Xr : Type} [Fintype Z] [Fintype T]
structure Cx (D i c : ℕ) (n : ℝ) (L : Xl → Xr → Z → T → T → WeightRing) : Prop where
  ep : ∀ xl xr z tl tr, VariablesInRange 0 i (L xl xr z tl tr)
  norm : ∀ xl xr, ∑ z, ∑ tl, ∑ tr, nrm D (L xl xr z tl tr) ≤ 2 ^ c
  left : FactorsThroughWidthLe n fun (p : Xl × T) (q : Xr × Z × T) => L p.1 q.1 q.2.1 p.2 q.2.2
  right : FactorsThroughWidthLe n fun (p : Xl × Z × T) (q : Xr × T) => L p.1 q.1 p.2.1 p.2.2 q.2
def plug (L : Xl → Xr → Z → T → T → WeightRing) (Φ : Z → T → T → WeightRing) (xl : Xl) (xr : Xr) : WeightRing :=
  ∑ z, ∑ tl, ∑ tr, L xl xr z tl tr * Φ z tl tr
end

def Near {Xl Xr : Type} [Fintype Xr] (s h k : ℕ) (r : ℝ) (A B : Xl → Xr → ℚ) : Prop :=
  ∃ Dm : Matrix Xl Xr ℚ, (Dm.rank : ℝ) ≤ r ∧ (∀ x y, |Dm x y| ≤ k * 2 ^ (h + 1)) ∧
    ∀ x y, Cong (2 * k / 2 ^ s) (A x y) (B x y + Dm x y)

namespace Near
variable {Xl Xr : Type} [Fintype Xr] {s h k k' : ℕ} {r r' : ℝ} {A B C : Xl → Xr → ℚ}
lemma mono (H : Near s h k r A B) (e : r ≤ r') : Near s h k r' A B := H.imp fun _ a => ⟨a.1.trans e, a.2⟩
lemma of_cong (hr : 0 ≤ r) (H : ∀ x y, Cong (2 * k / 2 ^ s) (A x y) (B x y)) : Near s h k r A B :=
  ⟨0, by simpa using hr, fun x y => by simp only [Matrix.zero_apply, abs_zero]; positivity,
    fun x y => by simpa using H x y⟩
lemma of_eq (hr : 0 ≤ r) (H : ∀ x y, A x y = B x y) : Near s h k r A B :=
  of_cong hr fun x y => H x y ▸ Cong.refl (by positivity) _
lemma congr {A' B' : Xl → Xr → ℚ} (H : Near s h k r A B) (e : ∀ x y, A' x y = A x y) (e' : ∀ x y, B' x y = B x y) :
    Near s h k r A' B' := by
  rwa [show A' = A from funext₂ e, show B' = B from funext₂ e']
lemma trans (H : Near s h k r A B) (H' : Near s h k' r' B C) : Near s h (k + k') (r + r') A C := by
  obtain ⟨M, r1, a1, c1⟩ := H
  obtain ⟨M', r2, a2, c2⟩ := H'
  refine ⟨M' + M, ?_, fun x y => ?_, fun x y => ?_⟩
  · have : ((M' + M).rank : ℝ) ≤ M'.rank + M.rank := by exact_mod_cast matrix_rank_add_le M' M
    linarith
  · have := abs_add_le (M' x y) (M x y)
    rw [Matrix.add_apply, Nat.cast_add, add_mul]
    linarith [a1 x y, a2 x y]
  · rw [Matrix.add_apply, ← add_assoc]
    refine ((c1 x y).trans ((c2 x y).add_right _)).mono (le_of_eq ?_)
    push_cast
    ring
end Near

lemma Frame.ρ_nonneg (Fr : Frame) (h i : ℕ) : 0 ≤ Fr.ρ h i := by
  unfold Frame.ρ
  positivity
lemma Frame.ρ_mono (Fr : Frame) (h : ℕ) {i j : ℕ} (e : i ≤ j) : Fr.ρ h i ≤ Fr.ρ h j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) e) zero_le_two

section
variable {Z T Xl Xr : Type} [Fintype Z] [Fintype T] {D i i' c c' m : ℕ} {n : ℝ} {L : Xl → Xr → Z → T → T → WeightRing}
  {Φ : Z → T → T → WeightRing}
lemma Cx.mono (H : Cx D i c n L) (e : i ≤ i') (e' : c ≤ c') : Cx D i' c' n L :=
  ⟨fun xl xr z a b => (H.ep xl xr z a b).mono le_rfl e,
    fun xl xr => (H.norm xl xr).trans (pow_le_pow_right₀ one_le_two e'), H.left, H.right⟩
lemma Cx.nonneg (H : Cx D i c n L) : 0 ≤ n := H.left.nonneg
private lemma Cx.bound_nonneg (H : Cx D i c n L) (Fr : Frame) (h j k : ℕ) :
    0 ≤ k * Fr.ρ h j * n * card T / 2 ^ Fr.Δ := by
  have := H.nonneg
  have := Fr.ρ_nonneg h j
  positivity
lemma Cx.epochs_plug (H : Cx D i c n L) (e : i ≤ i') (he : ∀ z a b, VariablesInRange 0 i' (Φ z a b)) (xl xr) :
    VariablesInRange 0 i' (plug L Φ xl xr) :=
  VariablesInRange.sum fun z _ => VariablesInRange.sum fun a _ => VariablesInRange.sum fun b _ => ((H.ep xl xr z a b).mono le_rfl e).mul (he z a b)
private lemma plug_eq (xl xr) : plug L Φ xl xr = ∑ q : Z × T × T, L xl xr q.1 q.2.1 q.2.2 * Φ q.1 q.2.1 q.2.2 := by
  simp only [plug, Fintype.sum_prod_type]
private lemma Cx.norm' (H : Cx D i c n L) (xl xr) : ∑ q : Z × T × T, nrm D (L xl xr q.1 q.2.1 q.2.2) ≤ 2 ^ c := by
  simpa only [Fintype.sum_prod_type] using H.norm xl xr
lemma Cx.nrm_plug (H : Cx D i c n L) (hn : ∀ z a b, nrm D (Φ z a b) ≤ 2 ^ m) (xl xr) :
    nrm D (plug L Φ xl xr) ≤ 2 ^ (c + m) := by
  rw [plug_eq]
  refine (nrm_sum_le _ _).trans ?_
  simpa using sum_nrm_mul_le (M := fun q (_ : Unit) => Φ q.1 q.2.1 q.2.2) (H.norm' xl xr) fun q => by
    simpa using hn _ _ _
private lemma plug_sum {Y : Type} [Fintype Y] (M G : Z → T → T → Y → WeightRing) (xl xr) :
    plug L (fun z a b => ∑ y, M z a b y * G z a b y) xl xr = ∑ q : (Z × T × T) × Y,
      L xl xr q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2 * G q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  simp only [plug, Fintype.sum_prod_type, mul_sum, mul_assoc]
private lemma Cx.norm_mul {Y : Type} [Fintype Y] (H : Cx D i c n L) {M : Z → T → T → Y → WeightRing}
    (hn : ∀ z a b, ∑ y, nrm D (M z a b y) ≤ 2 ^ m) (xl xr) : ∑ q : (Z × T × T) × Y,
      nrm D (L xl xr q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2) ≤ 2 ^ (c + m) := by
  rw [Fintype.sum_prod_type]
  exact sum_nrm_mul_le (L := fun q : Z × T × T => L xl xr q.1 q.2.1 q.2.2)
    (M := fun q y => M q.1 q.2.1 q.2.2 y) (H.norm' xl xr) fun q => hn q.1 q.2.1 q.2.2
private lemma Cx.width_plug_left {n' : ℝ} (H : Cx D i c n L) (hl : FactorsThroughWidthLe n' fun a (q : Z × T) => Φ q.1 a q.2) :
    FactorsThroughWidthLe (n * n') (plug L Φ) :=
  (H.left.mul (hl.comp Prod.snd Prod.snd)).sum.congr fun xl xr => by
    simp only [plug, Fintype.sum_prod_type]
    exact sum_comm
private lemma Cx.width_plug_right {n' : ℝ} (H : Cx D i c n L) (hr : FactorsThroughWidthLe n' fun (q : Z × T) b => Φ q.1 q.2 b) :
    FactorsThroughWidthLe (n * n') (plug L Φ) :=
  (H.right.mul (hr.comp Prod.snd Prod.snd)).sum.congr fun xl xr => by simp only [plug, Fintype.sum_prod_type]
private lemma Cx.dead [Fintype Xl] [Fintype Xr] {H : ℕ → ℕ} {h : ℕ} {n' : ℝ} (hL : Cx D i c n L) (hD : 0 < D)
    (hi : 1 ≤ i) (he : ∀ z a b, VariablesInRange 0 i (Φ z a b)) (hn : ∀ z a b, nrm D (Φ z a b) ≤ 2 ^ m) (hc : c + m ≤ h)
    (hw : FactorsThroughWidthLe n' (plug L Φ)) :
    ((Matrix.of fun x y => kept H i (plug L Φ x y)).rank : ℝ) ≤ (2 * (D * h) + 1) ^ i * n' ∧
      ∀ x y, |kept H i (plug L Φ x y)| ≤ 2 ^ h := by
  have hn' x y : nrm D (plug L Φ x y) ≤ 2 ^ h := (hL.nrm_plug hn x y).trans (pow_le_pow_right₀ one_le_two hc)
  refine ⟨?_, fun x y => ?_⟩
  · simpa only [Nat.cast_mul, kept] using
      rank_kept (d := D * h) (InTruncationWindow H i) _ hw (hL.epochs_plug le_rfl he) fun x y e => len_le hD (hn' x y)
  · exact_mod_cast (abs_kept_le (H := H) hi (hL.epochs_plug le_rfl he x y)).trans (hn' x y)
end

section
variable {Z Z' T T' A Xl Xr : Type} [Fintype Z] [Fintype Z'] [Fintype T] [Fintype T'] [Fintype A] {D i c m : ℕ}
  {n : ℝ} {L : Xl → Xr → Z' → T' × T → T' × T → WeightRing} {M : Z' → T' → T' → A → WeightRing}
private def underContext (L : Xl → Xr → Z' → T' × T → T' × T → WeightRing) (M : Z' → T' → T' → A → WeightRing)
    (r : Z' → T' → T' → A → Z) (xl : Xl) (xr : Xr) (z : Z) (a b : T) : WeightRing :=
  pushWt (fun q : (Z' × T' × T') × A => L xl xr q.1.1 (q.1.2.1, a) (q.1.2.2, b) * M q.1.1 q.1.2.1 q.1.2.2 q.2)
    (fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) z

private lemma plug_underContext (r : Z' → T' → T' → A → Z) (Φ : Z → T → T → WeightRing) (xl xr) :
    plug L (fun z a b => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2) xl xr = plug (underContext L M r) Φ xl xr := by
  rw [plug_sum, sum_faces, plug]
  refine Eq.symm ((sum_rotate _).trans ?_)
  simp only [underContext, sum_push_mul]

private lemma Cx.under (H : Cx D i c n L) (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, VariablesInRange 0 i (M z a b y))
    (hn : ∀ z a b, ∑ y, nrm D (M z a b y) ≤ 2 ^ m) : Cx D i (c + m) (card T' * n) (underContext L M r) where
  ep xl xr z a b := epochs_pushWt (fun _ => (H.ep _ _ _ _ _).mul (he _ _ _ _)) _ _
  norm xl xr := by
    have := H.norm_mul (M := fun z a b y => M z a.1 b.1 y) (fun z a b => hn z a.1 b.1) xl xr
    rw [sum_faces] at this
    rw [sum_rotate]
    exact (sum_le_sum fun a _ => sum_le_sum fun b _ => sum_nrm_push _ _).trans this
  left := (FactorsThroughWidthLe.terms fun a' : T' => FactorsThroughWidthLe.sum_right (Y' := Z' × T' × A)
      ((H.left.comp (fun p => (p.1, a', p.2)) fun q => (q.1.1, q.2.1, q.2.2.1, q.1.2.2)).mul_right fun q =>
        M q.2.1 a' q.2.2.1 q.2.2.2 * ind (q.1.2.1 = r q.2.1 a' q.2.2.1 q.2.2.2))).congr fun p q => by
    simp only [underContext, pushWt, Fintype.sum_prod_type, mul_comm (ind _), mul_assoc]
    exact sum_comm
  right := (FactorsThroughWidthLe.terms fun b' : T' => FactorsThroughWidthLe.sum_right (Y' := Z' × T' × A)
      ((H.right.swap.comp (fun q => (q.1, b', q.2)) fun p => (p.1.1, p.2.1, p.2.2.1, p.1.2.2)).mul_right fun p =>
        M p.2.1 p.2.2.1 b' p.2.2.2 * ind (p.1.2.1 = r p.2.1 p.2.2.1 b' p.2.2.2))).swap.congr fun p q => by
    simp only [underContext, pushWt, Fintype.sum_prod_type, mul_comm (ind _), mul_assoc]
    exact (sum_rotate _).symm
end

def RewritesAtCenter (Fr : Frame) (h i k c : ℕ) {Z T : Type} [Fintype Z] [Fintype T] (Φ Φ' : Z → T → T → WeightRing) : Prop :=
  ∀ (Xl Xr : Type) [Fintype Xl] [Fintype Xr] (n : ℝ) (L : Xl → Xr → Z → T → T → WeightRing), Cx Fr.D i c n L →
    Near Fr.s h k (k * Fr.ρ h (i + k) * n * card T / 2 ^ Fr.Δ)
      (fun xl xr => kept Fr.H i (plug L Φ xl xr)) fun xl xr => kept Fr.H (i + k) (plug L Φ' xl xr)

namespace RewritesAtCenter
variable {Fr : Frame} {h i k k' c c' : ℕ} {Z Z' T T' : Type} [Fintype Z] [Fintype Z'] [Fintype T] [Fintype T']
  {Φ Φ' Φ'' : Z → T → T → WeightRing}
lemma refl (Φ : Z → T → T → WeightRing) : RewritesAtCenter Fr h i 0 c Φ Φ :=
  fun _ _ _ _ _ _ hL => .of_eq (hL.bound_nonneg ..) fun _ _ => rfl
lemma mono (H : RewritesAtCenter Fr h i k c Φ Φ') (e : c' ≤ c) : RewritesAtCenter Fr h i k c' Φ Φ' :=
  fun _ _ _ _ n L hL => H _ _ n L (hL.mono le_rfl e)
lemma congr {Ψ Ψ'} (H : RewritesAtCenter Fr h i k c Φ Φ') (e : ∀ z a b, Ψ z a b = Φ z a b) (e' : ∀ z a b, Ψ' z a b = Φ' z a b) :
    RewritesAtCenter Fr h i k c Ψ Ψ' := by
  rwa [show Ψ = Φ from funext₃ e, show Ψ' = Φ' from funext₃ e']
lemma trans (H : RewritesAtCenter Fr h i k c Φ Φ') (H' : RewritesAtCenter Fr h (i + k) k' c Φ' Φ'') : RewritesAtCenter Fr h i (k + k') c Φ Φ'' := by
  intro Xl Xr _ _ n L hL
  rw [← add_assoc]
  refine ((H _ _ n L hL).trans (H' _ _ n L (hL.mono (Nat.le_add_right ..) le_rfl))).mono ?_
  have := hL.nonneg
  rw [Nat.cast_add, add_mul, add_mul, add_mul, add_div]
  gcongr
  exact Fr.ρ_mono h (Nat.le_add_right ..)
lemma idle {h'} (hF : Fr.Flat i (i + k) h') (he : ∀ z a b, VariablesInRange 0 i (Φ z a b)) : RewritesAtCenter Fr h i k c Φ Φ :=
  fun _ _ _ _ _ _ hL => .of_eq (hL.bound_nonneg ..) fun xl xr => (kept_add_of_flat hF (hL.epochs_plug le_rfl he xl xr)).symm
lemma digit_step_eval_truncate {m h'} (hF : Fr.Flat i (i + 1) h') (hE : ∀ z a b, EvaluatesAtHalf i (Φ' z a b) (Φ z a b))
    (he : ∀ z a b, VariablesInRange 0 (i + 1) (Φ' z a b)) (hn : ∀ z a b, nrm Fr.D (Φ' z a b) ≤ 2 ^ m) (hc : c + m + Fr.s ≤ h') :
    RewritesAtCenter Fr h i 1 c Φ Φ' := by
  refine fun _ _ _ _ n L hL => .of_cong (hL.bound_nonneg ..) fun xl xr => ?_
  have e : kept Fr.H i (plug L Φ xl xr) = kept Fr.H i (plug L Φ' xl xr) := by
    have := (EvaluatesAtHalf.sum (s := univ) fun z _ => EvaluatesAtHalf.sum (s := univ) fun a _ => EvaluatesAtHalf.sum (s := univ) fun b _ =>
      (EvaluatesAtHalf.refl (L xl xr z a b)).mul (hE z a b)).kept (H := Fr.H) 1
    simpa only [one_mul, plug] using this.symm
  rw [e]
  refine (trunc (s := Fr.s) (hL.epochs_plug i.le_succ he xl xr) (hL.nrm_plug hn xl xr) ?_).mono ?_
  · exact hc.trans (hF.window le_rfl i.lt_succ_self).2.2
  · gcongr
    norm_num
lemma expand {Y U : Type} [Fintype Y] [Fintype U] {m u σ h' : ℕ} {p : UseSizes} (hF : Fr.Flat i (i + 1) h')
    (L : Z → T → T → Y → WeightRing) (I : Z → T → T → Y → U → Prop) (g : Z → T → T → Y → U → UseState → WeightRing)
    (hL : ∀ z a b y, VariablesInRange 0 i (L z a b y)) (hn : ∀ z a b, ∑ y, nrm Fr.D (L z a b y) ≤ 2 ^ m)
    (hg : ∀ z a b y u, Tri Fr.D i p (I z a b y u) (g z a b y u)) (hU : card U ≤ u)
    (hc : c + m + u * (p.m + 2) + Fr.s ≤ h') (hp : p.Fits h' u σ) :
    RewritesAtCenter Fr h i 1 c (fun z a b => ∑ y, L z a b y * ∏ u, ind (I z a b y u))
      fun z a b => ∑ y, L z a b y * ∑ st : U → UseState, ind (Bud σ st) * ∏ u, g z a b y u (st u) := by
  refine fun _ _ _ _ n L' hL' => .of_cong (hL'.bound_nonneg ..) fun xl xr => ?_
  obtain ⟨h1, h2, h3⟩ := hF.window le_rfl i.lt_succ_self
  rw [plug_sum, plug_sum, Nat.cast_one, mul_one]
  exact expansion_truncation_step _ (fun q : (Z × T × T) × Y => I q.1.1 q.1.2.1 q.1.2.2 q.2) (fun q => g q.1.1 q.1.2.1 q.1.2.2 q.2)
    h1 h2 h3 (fun q => (hL'.ep _ _ _ _ _).mul (hL _ _ _ _)) (hL'.norm_mul hn xl xr) (fun q u => hg ..) hU hc hp
lemma drop {m : ℕ} {Dl Dr : Z → T → T → WeightRing} (hF : Fr.Flat i (i + 1) h)
    (e : ∀ z a b, Φ z a b = Φ' z a b + Dl z a b + Dr z a b)
    (he : ∀ z a b, VariablesInRange 0 i (Φ' z a b) ∧ VariablesInRange 0 i (Dl z a b) ∧ VariablesInRange 0 i (Dr z a b))
    (hn : ∀ z a b, nrm Fr.D (Dl z a b) ≤ 2 ^ m ∧ nrm Fr.D (Dr z a b) ≤ 2 ^ m) (hc : c + m ≤ h)
    (hl : FactorsThroughWidthLe (card T / 2 ^ Fr.Δ) fun a (q : Z × T) => Dl q.1 a q.2)
    (hr : FactorsThroughWidthLe (card T / 2 ^ Fr.Δ) fun (q : Z × T) b => Dr q.1 q.2 b) : RewritesAtCenter Fr h i 1 c Φ Φ' := by
  intro Xl Xr _ _ n L hL
  obtain ⟨r1, a1⟩ := hL.dead (H := Fr.H) Fr.D_pos hF.1 (fun z a b => (he z a b).2.1) (fun z a b => (hn z a b).1) hc
    (hL.width_plug_left hl)
  obtain ⟨r2, a2⟩ := hL.dead (H := Fr.H) Fr.D_pos hF.1 (fun z a b => (he z a b).2.2) (fun z a b => (hn z a b).2) hc
    (hL.width_plug_right hr)
  refine ⟨(.of fun x y => kept Fr.H i (plug L Dl x y)) + .of fun x y => kept Fr.H i (plug L Dr x y), ?_,
    fun x y => ?_, fun x y => ?_⟩
  · refine (Nat.cast_le.2 (matrix_rank_add_le _ _)).trans ?_
    have := hL.nonneg
    calc _ ≤ Fr.ρ h i * n * card T / 2 ^ Fr.Δ := by
          rw [Nat.cast_add, Frame.ρ]
          refine (add_le_add r1 r2).trans (le_of_eq ?_)
          ring
      _ ≤ _ := by
          rw [Nat.cast_one, one_mul]
          gcongr
          exact Fr.ρ_mono h i.le_succ
  · refine (abs_add_le _ _).trans ((add_le_add (a1 x y) (a2 x y)).trans (le_of_eq ?_))
    push_cast
    ring
  · have split : plug L Φ x y = plug L Φ' x y + (plug L Dl x y + plug L Dr x y) := by
      simp only [plug, e, mul_add, sum_add_distrib, add_assoc]
    simp only [Matrix.add_apply, Matrix.of_apply]
    rw [kept_add_of_flat hF (hL.epochs_plug le_rfl (fun z a b => (he z a b).1) x y), split, kept, keptValueOn_add, keptValueOn_add]
    exact Cong.refl (by positivity) _
lemma under {A : Type} [Fintype A] {m : ℕ} (H : RewritesAtCenter Fr h i k (c + m) Φ Φ') (M : Z' → T' → T' → A → WeightRing)
    (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, VariablesInRange 0 i (M z a b y))
    (hn : ∀ z a b, ∑ y, nrm Fr.D (M z a b y) ≤ 2 ^ m) :
    RewritesAtCenter Fr h i k c (fun z (a b : T' × T) => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2)
      fun z a b => ∑ y, M z a.1 b.1 y * Φ' (r z a.1 b.1 y) a.2 b.2 := by
  intro Xl Xr _ _ n L hL
  refine ((H _ _ _ _ (hL.under r he hn)).congr (fun xl xr => ?_) fun xl xr => ?_).mono (le_of_eq ?_)
  · rw [plug_underContext]
  · rw [plug_underContext]
  · rw [Fintype.card_prod, Nat.cast_mul]
    ring
lemma faces (H : RewritesAtCenter Fr h i k c Φ Φ') (e : T' ≃ T) :
    RewritesAtCenter Fr h i k c (fun z a b => Φ z (e a) (e b)) fun z a b => Φ' z (e a) (e b) := by
  intro Xl Xr _ _ n L hL
  have hp (Ψ : Z → T → T → WeightRing) xl xr : plug L (fun z a b => Ψ z (e a) (e b)) xl xr =
      plug (fun xl xr z a b => L xl xr z (e.symm a) (e.symm b)) Ψ xl xr := by
    simp only [plug, ← e.sum_comp, e.symm_apply_apply]
  have hL' : Cx Fr.D i c n fun xl xr z a b => L xl xr z (e.symm a) (e.symm b) :=
    ⟨fun _ _ _ _ _ => hL.ep _ _ _ _ _, fun xl xr => by
      simpa only [← e.sum_comp, e.symm_apply_apply] using hL.norm xl xr,
    hL.left.comp (fun p : Xl × T => (p.1, e.symm p.2)) fun q : Xr × Z × T => (q.1, q.2.1, e.symm q.2.2),
    hL.right.comp (fun p : Xl × Z × T => (p.1, p.2.1, e.symm p.2.2)) fun q : Xr × T => (q.1, e.symm q.2)⟩
  rw [Fintype.card_congr e]
  exact (H _ _ n _ hL').congr (fun xl xr => by rw [hp]) fun xl xr => by rw [hp]
end RewritesAtCenter

def line {Γ Sg O T Xl Xr : Type} [Fintype Γ] [Fintype Sg] {B : ℕ} (e : Fin B → (Sg ≃ O × T))
    (Ll : Γ → Xl → Sg → WeightRing) (Lr : Γ → Xr → Sg → WeightRing) (Ce : Fin B → Γ × O × O → T → T → WeightRing) (xl : Xl) (xr : Xr) : WeightRing :=
  ∑ γ, ∑ sg : Fin (B + 1) → Sg, Ll γ xl (sg 0) * Lr γ xr (sg (.last B)) *
    ∏ c, Ce c (γ, (e c (sg c.castSucc)).1, (e c (sg c.succ)).1) (e c (sg c.castSucc)).2 (e c (sg c.succ)).2

section
variable {Γ Sg O T Xl Xr : Type} [Fintype Γ] [Fintype Sg] [Fintype O] [Fintype T]
private def cell (e : Sg ≃ O × T) (C : Γ × O × O → T → T → WeightRing) (γ : Γ) (s s' : Sg) : WeightRing :=
  C (γ, (e s).1, (e s').1) (e s).2 (e s').2
private def cellContext (e : Sg ≃ O × T) (Ll : Γ → Xl → Sg → WeightRing) (R : Γ → Xr → Sg → WeightRing) (xl : Xl) (xr : Xr)
    (z : Γ × O × O) (a b : T) : WeightRing := Ll z.1 xl (e.symm (z.2.1, a)) * R z.1 xr (e.symm (z.2.2, b))

private lemma sum_halves {K : Type} [AddCommMonoid K] (e : Sg ≃ O × T) (G : Γ → Sg → Sg → K) :
    ∑ z : Γ × O × O, ∑ a, ∑ b, G z.1 (e.symm (z.2.1, a)) (e.symm (z.2.2, b)) = ∑ γ, ∑ s, ∑ s', G γ s s' := by
  simp only [← e.symm.sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun γ _ => sum_congr rfl fun o _ => sum_comm

private lemma plug_cellContext (e : Sg ≃ O × T) (Ll : Γ → Xl → Sg → WeightRing) (R : Γ → Xr → Sg → WeightRing)
    (C : Γ × O × O → T → T → WeightRing) (xl xr) :
    plug (cellContext e Ll R) C xl xr = ∑ γ, ∑ s', (∑ s, Ll γ xl s * cell e C γ s s') * R γ xr s' := by
  simp only [sum_mul]
  rw [sum_congr rfl fun γ _ => sum_comm, ← sum_halves e]
  simp only [plug, cellContext, cell, e.apply_symm_apply, mul_right_comm]

private lemma cellContext_cuts {D i g a b : ℕ} (e : Sg ≃ O × T) {Ll : Γ → Xl → Sg → WeightRing} {R : Γ → Xr → Sg → WeightRing}
    (e1 : ∀ γ x s, VariablesInRange 0 i (Ll γ x s)) (e2 : ∀ γ x s, VariablesInRange 0 i (R γ x s)) (n1 : ∀ γ x s, nrm D (Ll γ x s) ≤ 2 ^ a)
    (n2 : ∀ γ x s, nrm D (R γ x s) ≤ 2 ^ b) (hΓ : card Γ ≤ 2 ^ g) (hS : card Sg ≤ 2 ^ g) :
    Cx D i (g + g + g + (a + b)) (card (Γ × O)) (cellContext e Ll R) where
  ep _ _ _ _ _ := (e1 _ _ _).mul (e2 _ _ _)
  norm xl xr := by
    refine (sum_halves e fun γ s s' => nrm D (Ll γ xl s * R γ xr s')).le.trans ?_
    simp only [← Fintype.sum_prod_type']
    refine sum_nrm_le_card ?_ fun q => nrm_mul_le_pow (n1 _ _ _) (n2 _ _ _)
    simp only [Fintype.card_prod, pow_add, ← mul_assoc]
    gcongr
  left := FactorsThroughWidthLe.index (fun (j : Γ × O) (p : Xl × T) => Ll j.1 p.1 (e.symm (j.2, p.2)))
    (fun q : Xr × (Γ × O × O) × T => R q.2.1.1 q.1 (e.symm (q.2.1.2.2, q.2.2))) fun q => (q.2.1.1, q.2.1.2.1)
  right := (FactorsThroughWidthLe.index (fun (j : Γ × O) (q : Xr × T) => R j.1 q.1 (e.symm (j.2, q.2)))
    (fun p : Xl × (Γ × O × O) × T => Ll p.2.1.1 p.1 (e.symm (p.2.1.2.1, p.2.2)))
    fun p => (p.2.1.1, p.2.1.2.2)).swap.congr fun _ _ => mul_comm _ _

private lemma chain_near {Fr : Frame} [Fintype Xl] [Fintype Xr] {B h i k c l m g : ℕ} (e : Fin B → (Sg ≃ O × T))
    (Ll : Γ → Xl → Sg → WeightRing) (Lr : Γ → Xr → Sg → WeightRing) (Ce Ce' : Fin B → Γ × O × O → T → T → WeightRing)
    (H : ∀ j, RewritesAtCenter Fr h (i + j.1 * k) k c (Ce j) (Ce' j))
    (e1 : ∀ γ x s, VariablesInRange 0 i (Ll γ x s)) (e2 : ∀ γ x s, VariablesInRange 0 i (Lr γ x s)) (e3 : ∀ j z a b, VariablesInRange 0 i (Ce j z a b))
    (e4 : ∀ j z a b, VariablesInRange 0 (i + (j.1 + 1) * k) (Ce' j z a b))
    (n1 : ∀ γ x s, nrm Fr.D (Ll γ x s) ≤ 2 ^ l) (n2 : ∀ γ x s, nrm Fr.D (Lr γ x s) ≤ 2 ^ m)
    (n3 : ∀ j z a b, nrm Fr.D (Ce j z a b) ≤ 2 ^ m) (n4 : ∀ j z a b, nrm Fr.D (Ce' j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card Sg ≤ 2 ^ g) (hc : l + 2 * g + B * (g + m) ≤ c) :
    Near Fr.s h (B * k) (B * k * Fr.ρ h (i + B * k) * card Γ * card Sg / 2 ^ Fr.Δ)
      (fun xl xr => kept Fr.H i (∑ γ, ∑ s, Ll γ xl s * chainWt (fun j => cell (e j) (Ce j) γ) (Lr γ xr) s))
      fun xl xr => kept Fr.H (i + B * k)
        (∑ γ, ∑ s, Ll γ xl s * chainWt (fun j => cell (e j) (Ce' j) γ) (Lr γ xr) s) := by
  induction B generalizing i l Ll with
  | zero => exact .of_eq (by simp) fun xl xr => by simp [chainWt]
  | succ B ih =>
    have first := H 0 _ _ _ _ ((cellContext_cuts (e 0)
      (R := fun γ xr => chainWt (fun j : Fin B => cell (e j.succ) (Ce j.succ) γ) (Lr γ xr)) e1
      (fun γ x s => epochs_chainWt (fun _ _ _ => e3 _ _ _ _) (e2 γ x) s) n1
      (fun γ x s => nrm_chain hS (fun _ _ _ => n3 _ _ _ _) (n2 γ x) s) hΓ hS).mono (Nat.le_add_right ..)
      (by rw [add_one_mul] at hc; omega))
    have hk : i ≤ i + k := Nat.le_add_right ..
    have rest := ih (i := i + k) (l := g + (l + m)) (fun j => e j.succ)
      (fun γ xl s' => ∑ s, Ll γ xl s * cell (e 0) (Ce' 0) γ s s') (fun j => Ce j.succ) (fun j => Ce' j.succ)
      (fun j => by convert H j.succ using 1; rw [Fin.val_succ]; ring)
      (fun γ x s' => VariablesInRange.sum fun s _ => ((e1 _ _ _).mono le_rfl hk).mul ((e4 0 _ _ _).mono le_rfl (by simp)))
      (fun γ x s => (e2 γ x s).mono le_rfl hk) (fun j z a b => (e3 _ z a b).mono le_rfl hk)
      (fun j z a b => (e4 j.succ z a b).mono le_rfl (by rw [Fin.val_succ]; exact le_of_eq (by ring)))
      (fun γ x s' => (nrm_sum_le _ _).trans
        (sum_nrm_le_card hS fun s => nrm_mul_le_pow (n1 _ _ _) (n4 0 _ _ _)))
      (fun j => n3 j.succ) (fun j => n4 j.succ) (by rw [add_one_mul] at hc; omega)
    simp only [plug_cellContext, Fin.val_zero, zero_mul, add_zero] at first
    simp only [sum_mul_chain_succ]
    rw [show (B + 1) * k = k + B * k by ring, ← add_assoc]
    refine (first.trans rest).mono ?_
    rw [Fintype.card_congr (e 0), Fintype.card_prod, Fintype.card_prod]
    have := Fr.ρ_mono h (Nat.le_add_right (i + k) (B * k))
    calc _ ≤ k * Fr.ρ h (i + k + B * k) * (card Γ * card O : ℕ) * card T / 2 ^ Fr.Δ + _ := by gcongr
      _ = _ := by
        push_cast
        ring
end

theorem line_near {Fr : Frame} {Γ Sg O T Xl Xr : Type} [Fintype Γ] [Fintype Sg] [Fintype O] [Fintype T] [Fintype Xl]
    [Fintype Xr] {B h i k c m g : ℕ} (e : Fin B → (Sg ≃ O × T)) (Ll : Γ → Xl → Sg → WeightRing) (Lr : Γ → Xr → Sg → WeightRing)
    (Ce Ce' : Fin B → Γ × O × O → T → T → WeightRing) (H : ∀ j, RewritesAtCenter Fr h (i + j.1 * k) k c (Ce j) (Ce' j))
    (e1 : ∀ γ x s, VariablesInRange 0 i (Ll γ x s)) (e2 : ∀ γ x s, VariablesInRange 0 i (Lr γ x s)) (e3 : ∀ j z a b, VariablesInRange 0 i (Ce j z a b))
    (e4 : ∀ j z a b, VariablesInRange 0 (i + (j.1 + 1) * k) (Ce' j z a b))
    (n1 : ∀ γ x s, nrm Fr.D (Ll γ x s) ≤ 2 ^ m) (n2 : ∀ γ x s, nrm Fr.D (Lr γ x s) ≤ 2 ^ m)
    (n3 : ∀ j z a b, nrm Fr.D (Ce j z a b) ≤ 2 ^ m) (n4 : ∀ j z a b, nrm Fr.D (Ce' j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card Sg ≤ 2 ^ g) (hc : (B + 2) * (g + m) ≤ c) :
    Near Fr.s h (B * k) (B * k * Fr.ρ h (i + B * k) * card Γ * card Sg / 2 ^ Fr.Δ)
      (fun xl xr => kept Fr.H i (line e Ll Lr Ce xl xr))
      fun xl xr => kept Fr.H (i + B * k) (line e Ll Lr Ce' xl xr) := by
  have hl (C : Fin B → Γ × O × O → T → T → WeightRing) xl xr : line e Ll Lr C xl xr =
      ∑ γ, ∑ s, Ll γ xl s * chainWt (fun j => cell (e j) (C j) γ) (Lr γ xr) s :=
    sum_congr rfl fun γ _ => sum_path (Ll γ xl) (fun j => cell (e j) (C j) γ) (Lr γ xr)
  simp only [hl]
  exact chain_near e Ll Lr Ce Ce' H e1 e2 e3 e4 n1 n2 n3 n4 hΓ hS (by rw [add_mul] at hc; omega)

def cnt {R : Type} [Fintype R] (lab : R → Option (ℕ × Bool)) (κ : R → F) (j : ℕ × Bool) : ℕ :=
  #{r | lab r = some j ∧ κ r = 1}

structure SplittingParameters where
  Fr : Frame
  h : ℕ
  i₀ : ℕ
  Q : ℕ
  c : ℕ
  σ : ℕ

def Ref (p : SplittingParameters) (k : ℕ) {X R : Type} [Fintype X] [Fintype R] (f : X → WeightRing) (lab : R → Option (ℕ × Bool))
    (V : (R → F) → X → WeightRing) : Prop :=
  (∀ r j, lab r = some j → p.i₀ ≤ j.1 ∧ j.1 < p.i₀ + k) ∧
  ∀ (Q : Type) [Fintype Q], card Q ≤ p.Q → ∀ L : (Q → X) → WeightRing, (∀ x, VariablesInRange 0 p.i₀ (L x)) →
    ∑ x, nrm p.Fr.D (L x) ≤ 2 ^ p.c →
    Cong (2 * k / 2 ^ p.Fr.s) (kept p.Fr.H p.i₀ (∑ x, L x * ∏ q, f (x q)))
      (kept p.Fr.H (p.i₀ + k) (∑ x, L x * ∑ κ : Q → R → F, ind (∀ j, ∑ q, cnt lab (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (x q)))

namespace Ref
variable {p : SplittingParameters} {k : ℕ} {X R R' : Type} [Fintype X] [Fintype R] [Fintype R'] {f : X → WeightRing}
  {lab : R → Option (ℕ × Bool)} {V : (R → F) → X → WeightRing}
lemma refl (f : X → WeightRing) : Ref p 0 (R := Empty) f nofun fun _ => f := by
  refine ⟨nofun, fun Q _ _ L _ _ => ?_⟩
  have e (x : Q → X) : ∑ κ : Q → Empty → F, ind (∀ j, ∑ q, cnt nofun (κ q) j ≤ p.σ) * ∏ q, f (x q) =
      ∏ q, f (x q) := by
    rw [Fintype.sum_eq_single (fun _ => nofun) fun _ h => absurd (Subsingleton.elim _ _) h, ind_pos (by simp [cnt]),
      one_mul]
  simp only [e]
  exact Cong.refl (by simp) _
lemma idle (H : Ref p k f lab V) (hF : p.Fr.Flat p.i₀ (p.i₀ + k + 1) p.h) (he : ∀ κ x, VariablesInRange 0 (p.i₀ + k) (V κ x)) :
    Ref p (k + 1) f lab V := by
  refine ⟨fun r j e => ⟨(H.1 r j e).1, (H.1 r j e).2.trans (by omega)⟩, fun Q _ hQ L hL hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF.window (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  rw [← add_assoc, kept_succ h1 (VariablesInRange.sum fun x _ => ((hL x).mono le_rfl (Nat.le_add_right ..)).mul
    (VariablesInRange.sum fun κ _ => (IsSignOrZero.ind _).ep.mul (VariablesInRange.prod fun q _ => he _ _))) (h2.trans h3)]
  refine (H.2 Q hQ L hL hn).mono ?_
  gcongr
  omega
private lemma cnt_step {U B : Type} [Fintype U] [Fintype B] (lab : R → Option (ℕ × Bool)) (n : ℕ)
    (ω : R ⊕ U × (Bool ⊕ B) → F) (j : ℕ × Bool) :
    cnt (Sum.elim lab fun r => r.2.elim (fun c => some (n, c)) fun _ => none) ω j =
      cnt lab (fun r => ω (.inl r)) j + if j.1 = n then #{u | ω (.inr (u, .inl j.2)) = 1} else 0 := by
  obtain ⟨a, c⟩ := j
  simp only [cnt, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_bool]
  congr 1
  by_cases h : a = n
  · cases c <;> simp [h]
  · simp [h, Ne.symm h]
private lemma bound_succ_epoch {Q U B : Type} [Fintype Q] [Fintype U] [Fintype B] {n σ : ℕ}
    (hl : ∀ r j, lab r = some j → j.1 < n) (ω : Q → R ⊕ U × (Bool ⊕ B) → F) :
    (∀ j, ∑ q, cnt (Sum.elim lab fun r => r.2.elim (fun c => some (n, c)) fun _ => none) (ω q) j ≤ σ) ↔
      (∀ j, ∑ q, cnt lab (fun r => ω q (.inl r)) j ≤ σ) ∧
        ∀ c, #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) = 1} ≤ σ := by
  have old q c : cnt lab (fun r => ω q (.inl r)) (n, c) = 0 :=
    card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ h => (hl r _ h.1).false)
  have new c : #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) = 1} = ∑ q, #{u | ω q (.inr (u, .inl c)) = 1} := by
    simp only [card_filter, Fintype.sum_prod_type]
  simp only [cnt_step, new]
  refine ⟨fun h => ⟨fun j => (sum_le_sum fun q _ => Nat.le_add_right ..).trans (h j), fun c => ?_⟩, fun h j => ?_⟩
  · simpa [old] using h (n, c)
  · obtain ⟨a, c⟩ := j
    by_cases e : a = n
    · simpa [e, old] using h.2 c
    · simpa [e] using h.1 (a, c)
theorem step (H : Ref p k f lab V) {A U B : Type} [Fintype A] [Fintype U] [Fintype B] {m u : ℕ} {t : UseSizes}
    (hF : p.Fr.Flat p.i₀ (p.i₀ + k + 1) p.h) (M : (R → F) → X → A → WeightRing) (I : (R → F) → X → A → U → Prop)
    (g : (R → F) → X → A → U → UseState → WeightRing) (g' : (R → F) → X → A → U → (Bool ⊕ B → F) → WeightRing)
    (hV : ∀ κ x, V κ x = ∑ a, M κ x a * ∏ u, ind (I κ x a u))
    (hM : ∀ κ x a, VariablesInRange 0 (p.i₀ + k) (M κ x a)) (hn : ∀ x, ∑ κ, ∑ a, nrm p.Fr.D (M κ x a) ≤ 2 ^ m)
    (hg : ∀ κ x a u, Tri p.Fr.D (p.i₀ + k) t (I κ x a u) (g κ x a u))
    (hg' : ∀ κ x a u s, g κ x a u s = ∑ b : Bool ⊕ B → F, ind (∀ c, b (.inl c) = ind (s = some c)) * g' κ x a u b)
    (hz : ∀ κ x a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ x a u b = 0)
    (hU : card U ≤ u) (hc : p.c + p.Q * m + p.Q * u * (t.m + 2) + p.Fr.s ≤ p.h) (ht : t.Fits p.h (p.Q * u) p.σ) :
    Ref p (k + 1) (R := R ⊕ U × (Bool ⊕ B)) f
      (Sum.elim lab fun r => r.2.elim (fun c => some (p.i₀ + k, c)) fun _ => none)
      fun ω x => ∑ a, M (fun r => ω (.inl r)) x a * ∏ u, g' (fun r => ω (.inl r)) x a u fun b => ω (.inr (u, b)) := by
  refine ⟨?_, fun Q _ hQ L hL hn' => ?_⟩
  · rintro (r | ⟨u, c | b⟩) j e
    · exact ⟨(H.1 r j e).1, (H.1 r j e).2.trans (by omega)⟩
    · obtain rfl := Option.some.inj e
      exact ⟨Nat.le_add_right .., Nat.lt_succ_self _⟩
    · cases e
  obtain ⟨h1, h2, h3⟩ := hF.window (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  let N (x : Q → X) (y : (Q → R → F) × (Q → A)) : WeightRing :=
    ind (∀ j, ∑ q, cnt lab (y.1 q) j ≤ p.σ) * ∏ q, M (y.1 q) (x q) (y.2 q)
  have hN x : ∑ y, nrm p.Fr.D (N x y) ≤ 2 ^ (p.Q * m) := by
    refine le_trans (sum_le_sum fun y _ => ?_) (sum_prod_nrm_le hQ fun q => hn (x q))
    exact nrm_mul_le.trans ((mul_le_of_le_one_left (nrm_nonneg _ _) (nrm_ind_le _)).trans (nrm_prod_le _ _))
  have epoch := expansion_truncation_step (H := p.Fr.H) (c := p.c + p.Q * m) (u := p.Q * u)
    (fun y : (Q → X) × (Q → R → F) × (Q → A) => L y.1 * N y.1 y.2)
    (fun y (v : Q × U) => I (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2)
    (fun y v => g (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2) h1 h2 h3
    (fun y => ((hL _).mono le_rfl (Nat.le_add_right ..)).mul ((IsSignOrZero.ind _).ep.mul (VariablesInRange.prod fun q _ => hM _ _ _)))
    (by rw [Fintype.sum_prod_type]; exact sum_nrm_mul_le (L := L) (M := N) hn' hN) (fun y v => hg _ _ _ _)
    (by rw [Fintype.card_prod]; exact Nat.mul_le_mul hQ hU) hc ht
  refine (Cong.trans (H.2 Q hQ L hL hn') ?_).mono (ε := _ + 2 / 2 ^ p.Fr.s) (le_of_eq (by push_cast; ring))
  rw [← add_assoc]
  convert epoch using 2
  · simp only [hV, N, ← sum_pi_prod, prod_mul_distrib, Fintype.sum_prod_type, Fintype.prod_prod_type, mul_sum,
      mul_assoc]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only [mul_assoc, ← mul_sum]
    congr 1
    have flags (y : (Q → R → F) × (Q → A)) := sum_states_eq_flags p.σ
      (fun v : Q × U => g (y.1 v.1) (x v.1) (y.2 v.1) v.2) (fun v => g' (y.1 v.1) (x v.1) (y.2 v.1) v.2)
      (fun v => hg' _ _ _ _) fun v => hz _ _ _ _
    simp only [flags, bound_succ_epoch fun r j e => (H.1 r j e).2]
    refine (sum_index_bits_split fun (κ : Q → R → F) (β : Q × U → Bool ⊕ B → F) =>
      ind ((∀ j, ∑ q, cnt lab (κ q) j ≤ p.σ) ∧ ∀ c, #{v | β v (.inl c) = 1} ≤ p.σ) *
        ∏ q, ∑ a, M (κ q) (x q) a * ∏ u, g' (κ q) (x q) a u (β (q, u))).trans ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun κ _ => ?_
    simp only [N, ← sum_pi_prod, prod_mul_distrib, Fintype.prod_prod_type, mul_sum, ← ind_mul]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun β _ => by ring
theorem rw (H : Ref p k f lab V) {Z T Y Q : Type} [Fintype Z] [Fintype T] [Fintype Y] [Fintype Q] {h c m : ℕ}
    (hQ : card Q ≤ p.Q) (M : Z → T → T → Y → WeightRing) (r : Z → T → T → Y → Q → X)
    (he : ∀ z a b y, VariablesInRange 0 p.i₀ (M z a b y)) (hn : ∀ z a b, ∑ y, nrm p.Fr.D (M z a b y) ≤ 2 ^ m) (hc : c + m ≤ p.c) :
    RewritesAtCenter p.Fr h p.i₀ k c (fun z a b => ∑ y, M z a b y * ∏ q, f (r z a b y q))
      fun z a b => ∑ y, M z a b y * ∑ κ : Q → R → F, ind (∀ j, ∑ q, cnt lab (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (r z a b y q) := by
  refine fun _ _ _ _ n L hL => .of_cong (hL.bound_nonneg ..) fun xl xr => ?_
  have := H.2 Q hQ (pushWt (fun q : (Z × T × T) × Y => L xl xr q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2)
    fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) (epochs_pushWt (fun _ => (hL.ep _ _ _ _ _).mul (he _ _ _ _)) _)
    ((sum_nrm_push _ _).trans ((hL.norm_mul hn xl xr).trans (pow_le_pow_right₀ one_le_two hc)))
  rw [sum_push_mul, sum_push_mul] at this
  rwa [plug_sum, plug_sum]
end Ref

end
end AbcFoundations.Diagonal
