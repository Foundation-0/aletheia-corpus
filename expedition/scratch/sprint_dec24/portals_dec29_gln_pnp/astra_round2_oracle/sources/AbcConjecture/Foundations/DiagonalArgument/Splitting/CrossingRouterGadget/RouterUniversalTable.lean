module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.CrossingRouterGadget.RouterWords
public import AbcConjecture.Foundations.DiagonalArgument.Splitting.CrossingRouterGadget.RouterTables

@[expose] public section

namespace AbcFoundations.Diagonal.WordRouter
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

section
variable [V : Val] {H G Bl Nm N X : Type} [Fintype H] [Fintype G] [Fintype Bl] [Fintype Nm] [Fintype N]
  {κ σ R l β ld J z lo hi acc D j : ℕ} {T : Tabs H G Nm ((Bool × Fin β) × N) (Fin ld × N)}

lemma use (hV : V.IsBoundedValues D j (j + 1)) (hd : IsPlainNet 1 T.Td) (hv : ∀ v, IsPlainNet 1 (T.VertexTable₂ v))
    (hF : Fit H G Bl Nm ((Bool × Fin β) × N) (Fin ld × N) κ σ R) (ε : Bl × N ≃ Bits l) (v₀ : H) (i₀ : G)
    (e : BroadcastWordLayout κ H Bl Nm ((Bool × Fin β) × N) (Bits l)) {fl : G → Equiv.Perm H} (hc : Conn fl) (hβ : 0 < β)
    {B : Blk X J z} {I : X → Prop} (hB : B.Spec lo hi acc I) {toX : (H × (Bool × Fin β) × N → F) → X}
    (hT : ∀ s (x : Bl → _), T.net fl κ s x = B.word lo hi j κ I (fun b => toX (x b)) s) {π : H → H}
    (hI : ∀ y, I (toX y) ↔ ∀ v t i, y (v, (true, t), i) = y (π v, (false, t), i)) {p : UseSizes}
    (h1 : p.e + 2 * card Bl ≤ acc * κ) (h2 : lo * card Bl ≤ p.b) (h3 : p.ζ + lo * card Bl ≤ hi * κ)
    (h4 : 804 * unit (card Bl) R σ ≤ p.m) : ∃ A : Splitting.RouterTable (BitWord l) H G β ld, Splitting.RId D j p fl π A ∧
      ∀ s v, HasWordNet ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l + 400404 * unit (card Bl) R σ) (A s v) := by
  obtain ⟨A, hA, hS⟩ := router_on_words ε v₀ i₀ e hd hv hF hc hβ
  refine ⟨A, fun x => ?_, hS⟩
  have : Nonempty (H × (Bool × Fin β) × Bits l) := ⟨(v₀, (false, ⟨0, hβ⟩), 0)⟩
  have hn : ∀ s, nrm D (B.word lo hi j κ I (fun b => toX (lanes ε x b)) s) ≤ 2 ^ p.m := fun s => by
    have := (isPlainNet_router_net hd hv hF fl s (X := fun (a : H × (Bool × Fin β) × Bits l → F) => lanes ε fun u t k => a (u, t, k))
      fun _ _ => Lit.var _).nrm_le hV fun q => x q.1 q.2.1 q.2.2
    rw [← hT]
    exact this.trans (pow_le_pow_right₀ one_le_two (by omega))
  have key : (∀ v t, x v (true, t) = x (π v) (false, t)) ↔ ∀ b, I (toX (lanes ε x b)) := by
    simp only [hI, lanes, funext_iff, ε.surjective.forall, Prod.forall]
    exact ⟨fun h b v t i => h v t b i, fun h v t b i => h b v t i⟩
  rw [propext key]
  convert word_tri hB h1 h2 h3 (fun b => toX (lanes ε x b)) hn using 2 with s
  exact (hA x s).trans (hT s _)
end

lemma conn_of_span {k d : ℕ} {g : Fin d → Bits k} (h : Submodule.span F2 (Set.range g) = ⊤) :
    Conn fun i => Equiv.addRight (g i) := by
  intro Q hQ v v' hv
  have key : ∀ a ∈ Submodule.span F2 (Set.range g), ∀ v, Q (v + a) ↔ Q v := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem a ha => obtain ⟨i, rfl⟩ := ha; exact fun v => hQ v i
    | zero => simp
    | add a b _ _ ha hb => exact fun v => by rw [← add_assoc, hb, ha]
    | smul c a _ ha => rcases (by decide : ∀ c : F2, c = 0 ∨ c = 1) c with rfl | rfl <;> simp [ha]
  simpa [hv] using key (v' - v) (h ▸ Submodule.mem_top) v

@[reducible] def single (j : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val := ⟨a, Unit, fun _ => j, fun _ => φ⟩
lemma single_has (j : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : (single j φ).Has j φ :=
  ⟨(), .refl _, rfl, fun _ => rfl⟩

def cBits (h d β ld : ℕ) : ℕ := 7 + 2 * β * h + 2 * β + h * d * ld + h
def cK (h d β ld : ℕ) : ℕ := h * (h + 1) + 12 + 2 * β * h + 2 * β + 2 * d * ld + 24 * β * h +
  (2 * d * (2 * β * h + 1) + 2 * β + 1) + 400404 * (4 * (cBits h d β ld + 2))

lemma unit_le {m n l c : ℕ} (hn : 0 < n) (h : m * n = 2 ^ l) :
    unit m (c * n) (l + 1) ≤ 4 * (c + 2) * (2 ^ l * lg (2 ^ l)) := by
  rw [lg, Nat.log_pow one_lt_two, ← h, unit]
  have h1 : c * n + (l + 1) + 1 ≤ n * ((c + 2) * (l + 1)) := by
    have := Nat.le_mul_of_pos_left (2 * (l + 1)) hn
    nlinarith [Nat.zero_le (n * c * l)]
  calc _ ≤ m * (n * ((c + 2) * (l + 1))) * (2 * (l + 1)) ^ 2 := by gcongr; omega
    _ = _ := by ring

lemma two_mul_le {m c K : ℕ} (hc : 0 < c) (h1 : 3 * c ≤ K) (h2 : K ≤ m) : 2 * m ≤ K * (m / c) := by
  have h3 := Nat.lt_mul_div_succ m hc
  have h4 : 3 ≤ m / c := (Nat.le_div_iff_mul_le hc).2 (h1.trans h2)
  nlinarith [Nat.mul_le_mul_right (m / c) h1, Nat.mul_le_mul_left c h4]

lemma small_le {m n κ K C : ℕ} (hK : 0 < K) (hC : 1 ≤ C) (h1 : 2 * m ≤ K * κ) (h2 : 2 * K ≤ n) :
    C * (m * n) / K + 2 * m ≤ C * n * κ := by
  refine Nat.le_of_mul_le_mul_left ?_ hK
  have a := Nat.mul_div_le (C * (m * n)) K
  have b := Nat.mul_le_mul_left (C * n) h1
  have c := Nat.mul_le_mul (Nat.mul_le_mul_left m h2) hC
  nlinarith
lemma div_le {m n κ K C' E : ℕ} (hK : 0 < K) (hC : K * E ≤ C') (h1 : 2 * m ≤ K * κ) :
    C' * (m * n) / K + E * n * m ≤ C' * n * κ := by
  refine Nat.le_of_mul_le_mul_left ?_ hK
  have a := Nat.mul_div_le (C' * (m * n)) K
  have b := Nat.mul_le_mul_left (C' * n) h1
  have c := Nat.mul_le_mul_right (m * n) hC
  nlinarith

lemma layout_le {m n c : ℕ} (hn : 20 ≤ n) : m * (5 + n / 4) + 2 * (m / (4 * c)) * (c * n) ≤ m * n := by
  have a := Nat.mul_le_mul_right n (Nat.mul_div_le m (4 * c))
  have b := Nat.mul_le_mul_left m (show 2 * (5 + n / 4) ≤ n by omega)
  nlinarith

lemma exists_state_count_le_two_pow (b : ℕ) : ∃ n₀, ∀ S n, 1 ≤ S → n₀ * S ^ 3 ≤ n → (S + b) * n + (3 * (b * n + 1) + 1) ≤ 2 ^ (n / 4) := by
  obtain ⟨b₀, h⟩ := @eventually_linear_pow_le_two_pow Val.nil 5 3
  refine ⟨4 * b₀ + 4 * b + 4, fun S n hS hn => le_trans ?_ (h _ ?_)⟩
  all_goals
    have h1 : S ≤ n := (Nat.le_self_pow (by omega) S).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hn)
    have h2 : 4 * b₀ + 4 * b + 4 ≤ n := (Nat.le_mul_of_pos_right _ (by positivity)).trans hn
  · have h3 : n ≤ 5 * (n / 4) + 2 := by omega
    calc _ ≤ n * n * 2 := by nlinarith [Nat.mul_le_mul_right n h1, Nat.mul_le_mul_right n h2]
      _ ≤ (5 * (n / 4) + 2) * (5 * (n / 4) + 2) * (5 * (n / 4) + 2) := by gcongr; omega
      _ = _ := by ring
  · omega

lemma tables {Q H G Nm L Y X : Type} [Fintype Q] [Fintype H] [Fintype G] [Fintype Nm] [Fintype L] [Fintype Y]
    [Nonempty Q] {J z lo hi acc D a : ℕ} (v₀ : H) {fl : G → Equiv.Perm H} {B : Q → Blk X J z} {I : Q → X → Prop}
    (hB : ∀ q, (B q).Spec lo hi acc (I q)) {toX : (H × L → F) → X} (hW : ∀ q j, BitWireImage Y fl toX ((B q).t j))
    (nm : BlockWordState J z ↪ (Nm → F)) (h1 : lo ≤ D) (h2 : hi + z ≤ D)
    (ha : card Q * (card H + 1) + (2 * (5 + card Nm) + (card H + 1) * card L + 2 * card G * card Y) ≤ a) :
    ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, |(φ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.Has j φ → ∀ q,
      ∃ T : Tabs H G Nm L Y, IsPlainNet 1 T.Td ∧ (∀ v, IsPlainNet 1 (T.VertexTable₂ v)) ∧ ∀ (Bl : Type) [Fintype Bl] (κ : ℕ) s (x : Bl → _),
        T.net fl κ s x = (B q).word lo hi j κ (I q) (fun b => toX (x b)) s := by
  choose A hA using hW
  obtain ⟨φ, φ1, φ2⟩ := menu (T := Q × Option H) (A := ((BlockStateFlag ⊕ Nm) ⊕ H × L) ⊕ (BlockStateFlag ⊕ Nm) ⊕ L ⊕ (Bool × G) × Y) (a := a)
    (fun t u => t.2.elim (digitTable lo hi (B t.1) (I t.1) toX nm fun i => u (.inl i))
      fun v => vertexTable (B t.1) nm v₀ (A t.1) v fun i => u (.inr i)) (by simp; linarith)
  refine ⟨φ, fun v => ?_, fun V j hV q => ⟨tabs lo hi (B q) (I q) toX nm v₀ (A q) j,
    plainNet_congr ((φ2 V j hV (q, none)).comp (g := fun u => Sum.elim u 0) ?_) fun u => ?_,
    fun v => plainNet_congr ((φ2 V j hV (q, some v)).comp (g := fun u => Sum.elim 0 u) ?_) fun u => ?_,
    fun Bl _ κ s x => net_word lo hi (B q) (I q) toX nm v₀ (A q) fl (hA q) j s x⟩⟩
  · obtain ⟨⟨q, _ | w⟩, u, e⟩ := φ1 v <;> simp only [e, Option.elim]
    · exact digitTable_le lo hi (B q) (I q) toX nm h1 h2 _
    · refine vertexTable_le (B q) nm v₀ (A q) (fun j => ?_) w _
      have := (hB q).1 j
      rw [abs_le]; omega
  · rintro (i | i); exacts [Lit.var _, Lit.const _]
  · simp only [tabs, Option.elim, Sum.elim_inl]
  · rintro (i | i); exacts [Lit.const _, Lit.var _]
  · simp only [tabs, Option.elim, Sum.elim_inr]

lemma exists_router_use_of_size [V : Val] {H G X : Type} [Fintype H] [Fintype G] {l β ld J b K C C' n D j : ℕ}
    (hV : V.IsBoundedValues D j (j + 1)) {T : Tabs H G (Fin (n / 4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)}
    (hd : IsPlainNet 1 T.Td) (hv : ∀ v, IsPlainNet 1 (T.VertexTable₂ v)) (v₀ : H) (i₀ : G) {fl : G → Equiv.Perm H} (hc : Conn fl) (hβ : 0 < β)
    {B : Blk X J (b * n)} {I : X → Prop} (hB : B.Spec ((C + b) * n) (C' * n) (C * n) I)
    {toX : (H × (Bool × Fin β) × Fin n → F) → X} (hT : ∀ (Bl : Type) [Fintype Bl] (κ : ℕ) s (x : Bl → _),
      T.net fl κ s x = B.word ((C + b) * n) (C' * n) j κ I (fun b => toX (x b)) s) {π : H → H}
    (hI : ∀ y, I (toX y) ↔ ∀ v t i, y (v, (true, t), i) = y (π v, (false, t), i))
    (hK : cK (card H) (card G) β ld ≤ K) (hC : 1 ≤ C) (hC' : K * (C + b) ≤ C') (hn : 2 * K ≤ n) (hm : n ∣ 2 ^ l)
    (hl : K * n ≤ 2 ^ l) : ∃ A : Diagonal.Splitting.RouterTable (BitWord l) H G β ld,
      Diagonal.Splitting.RId D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * lg (2 ^ l)⟩ fl π A ∧
        ∀ s v, HasWordNet (K * 2 ^ l * lg (2 ^ l)) (A s v) := by
  unfold cK at hK
  obtain ⟨m, hm⟩ := hm
  have hn0 : 0 < n := by omega
  have hK0 : 0 < K := by omega
  have hH : 0 < card H := Fintype.card_pos_iff.2 ⟨v₀⟩
  replace hm : m * n = 2 ^ l := by rw [hm, mul_comm]
  have hKm : K ≤ m := Nat.le_of_mul_le_mul_right (hm ▸ hl) hn0
  have hc' : 0 < 4 * (card H * (2 * β)) := by positivity
  have hκ := two_mul_le hc' (K := K) (by rw [show 3 * (4 * (card H * (2 * β))) = 24 * β * card H by ring]; omega) hKm
  have hu := unit_le (c := cBits (card H) (card G) β ld) hn0 hm
  have hlg : 2 ^ l ≤ 2 ^ l * lg (2 ^ l) := Nat.le_mul_of_pos_right _ (by unfold lg; positivity)
  let ε : Fin m × Fin n ≃ Bits l := Fintype.equivOfCardEq (by simpa using hm)
  obtain ⟨e⟩ : Nonempty (BroadcastWordLayout (m / (4 * (card H * (2 * β)))) H (Fin m) (Fin (n / 4)) ((Bool × Fin β) × Fin n)
      (Bits l)) := Function.Embedding.nonempty_of_card_le (by
    simpa [hm, mul_assoc] using layout_le (m := m) (n := n) (c := card H * (2 * β)) (by omega))
  have fit : Fit H G (Fin m) (Fin (n / 4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)
      (m / (4 * (card H * (2 * β)))) (l + 1) (cBits (card H) (card G) β ld * n) := by
    refine ⟨by simp; omega, ?_, ?_, ?_⟩
    · rw [Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.mul_div_le m _)
    · rw [Fintype.card_fin, pow_succ', ← hm]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hn0)
    · have := Nat.le_mul_of_pos_right (card H) hn0
      have := Nat.div_le_self n 4
      simp [cBits]
      nlinarith
  have hs := Nat.mul_le_mul_right (2 ^ l * lg (2 ^ l)) ((Nat.add_le_add_right (Nat.le_add_left _ _) _).trans hK)
  have hs' := Nat.mul_le_mul_left (2 * card G * (2 * β * card H + 1) + 2 * β + 1) hlg
  rw [add_mul, mul_assoc 400404, ← mul_assoc K] at hs
  obtain ⟨R, r1, r2⟩ := use hV hd hv fit ε v₀ i₀ e hc hβ hB (hT _ _) hI
    (p := ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * lg (2 ^ l)⟩)
    (by simpa [← hm] using small_le hK0 hC hκ hn) (le_of_eq (by simp only [← hm, Fintype.card_fin]; ring))
    (by simpa [← hm] using div_le (n := n) hK0 hC' hκ) (by simp only [Fintype.card_fin]; omega)
  exact ⟨R, r1, fun s v => isPlainNet_mono (r2 s v) (by rw [Fintype.card_fin]; omega)⟩

theorem exists_universal_router_table {k d β ld b K C C' n J : ℕ} {g : Fin d → Bits k} (hd : 0 < d) (hβ : 0 < β)
    (hg : Submodule.span F2 (Set.range g) = ⊤) {dec : ∀ (π : Equiv.Perm (Bits k)), DecidablePred
      fun x : Bits k → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) => ∀ v, (x v).2 = (x (π v)).1}
    {i2 : DecidableEq (Bits k)} {i3 : Fintype (Bits k × Fin d)} {i4 : DecidableEq (Bits k × Fin d)}
    (h : ∀ π : Equiv.Perm (Bits k), NormalForm (fun x => @ite _ (∀ v, (x v).2 = (x (π v)).1) (dec π x) 1 0)
      (@IsSignTensorNetworkContractionWire _ (Bits k × Fin d) Pi.instFintype i2 i3 i4 _ (fun p c => cond c (p.1 + g p.2) p.1) fun _ => ld * n)
      J ((C + b) * n) (C' * n) (C * n) (b * n))
    (hK : cK (2 ^ k) d β ld ≤ K) (hC : 1 ≤ C) (hC' : K * (C + b) ≤ C') (hn : 2 * K ≤ n)
    (hJ : J + (3 * (b * n + 1) + 1) ≤ 2 ^ (n / 4)) :
    ∃ φ : (Fin (K * n) → F) → SignType × ℤ, (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧
      ∀ (V : Val) (D j l : ℕ), V.Has j φ → (C + C' + b) * n ≤ D → n ∣ 2 ^ l → K * n ≤ 2 ^ l → ∀ q : Bits k,
        ∃ A : Diagonal.Splitting.RouterTable (BitWord l) (Bits k) (Fin d) β ld,
          Diagonal.Splitting.RId D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * lg (2 ^ l)⟩
            (fun i => Equiv.addRight (g i)) (· + q) A ∧ ∀ s v, HasWordNet (K * 2 ^ l * lg (2 ^ l)) (A s v) ∧
          ∀ a, VariablesInRange j (j + 1) (A s v a) ∧ nrm D (A s v a) ≤ 2 ^ (2 * (K * 2 ^ l * lg (2 ^ l))) := by
  rw [show (Pi.instFintype : Fintype (Bits k)) = piF from Subsingleton.elim _ _] at h
  choose B hG hB using fun q : Bits k => blk_of (h (.addRight q)) (le_of_eq (add_mul ..))
  let eβ : (Fin β × Fin n → F) ≃ Fin (2 ^ (β * n)) := Fintype.equivFinOfCardEq (by simp)
  obtain ⟨toV, hI⟩ : ∃ toV : ((Bool × Fin β) × Fin n → F) → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)),
      ∀ y y', (toV y).2 = (toV y').1 ↔ ∀ t i, y ((true, t), i) = y' ((false, t), i) :=
    ⟨fun y => (eβ fun p => y ((false, p.1), p.2), eβ fun p => y ((true, p.1), p.2)), fun y y' => by
      simp only [eβ.apply_eq_iff_eq, funext_iff, Prod.forall]⟩
  obtain ⟨nm⟩ : Nonempty (BlockWordState J (b * n) ↪ (Fin (n / 4) → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [add_assoc] using hJ)
  obtain ⟨φ, φ1, φ2⟩ := tables (D := (C + C' + b) * n) (a := K * n) 0 hB
    (fun q j => bitWireImage_of (Y := Fin ld × Fin n) (fl := fun i => Equiv.addRight (g i)) (hG q j) (by simp) toV) nm
    (by gcongr; omega) (by rw [← add_mul]; gcongr; omega) (by
      unfold cK at hK
      have hn0 : 0 < n := by omega
      have h1 := Nat.mul_le_mul_right n
        (show 2 ^ k * (2 ^ k + 1) + 12 + 2 * β * 2 ^ k + 2 * β + 2 * d * ld ≤ K by omega)
      have h2 := Nat.le_mul_of_pos_right (2 ^ k * (2 ^ k + 1)) hn0
      have h3 := Nat.div_le_self n 4
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fun, ZMod.card]
      linarith)
  refine ⟨φ, φ1, fun V D j l hV hD hm hl q => ?_⟩
  have ok : (single j φ).IsBoundedValues D j (j + 1) := fun _ =>
    ⟨le_rfl, j.lt_succ_self, fun v => (φ1 v).trans (by exact_mod_cast hD)⟩
  obtain ⟨T, t1, t2, t3⟩ := φ2 _ j (single_has j φ) q
  obtain ⟨R, r1, r2⟩ := exists_router_use_of_size (V := single j φ) ok t1 t2 0 ⟨0, hd⟩ (conn_of_span hg) hβ (hB q)
    (toX := fun y v => toV fun l => y (v, l)) t3 (π := (· + q))
    (fun y => forall_congr' fun v => hI _ _) (by simpa using hK) hC hC' hn hm hl
  exact ⟨R, r1, fun s v => ⟨IsPlainNet.lift' (V := single j φ) (fun _ => hV) (r2 s v), fun a =>
    ⟨IsPlainNet.ep (V := single j φ) (r2 s v) ok fun p => a p.1 p.2,
      IsPlainNet.nrm_le (V := single j φ) (r2 s v) ok fun p => a p.1 p.2⟩⟩⟩

end
end AbcFoundations.Diagonal.WordRouter
