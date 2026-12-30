module

public import Mathlib

@[expose] public section

noncomputable section
namespace AbcFoundations.Tiling.AdditiveLaws

variable {A ι : Type*} [AddCommGroup A]

def IsSubadditiveFun (p : A → ℝ) : Prop := ∀ a b, p (a + b) ≤ p a + p b

theorem IsSubadditiveFun.zero_nonneg {p : A → ℝ} (hp : IsSubadditiveFun p) : 0 ≤ p 0 := by
  have := hp 0 0
  rw [add_zero] at this
  linarith

theorem IsSubadditiveFun.neg_le {p : A → ℝ} (hp : IsSubadditiveFun p) (a : A) : -p (-a) ≤ p a := by
  have := hp a (-a)
  rw [add_neg_cancel] at this
  linarith [hp.zero_nonneg]

theorem IsSubadditiveFun.succ_nsmul_le {p : A → ℝ} (hp : IsSubadditiveFun p) (n : ℕ) (a : A) : p ((n + 1) • a) ≤ (n + 1) * p a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    have := hp ((n + 1) • a) a
    push_cast
    linarith

theorem exists_lower {p : A → ℝ} (hp : IsSubadditiveFun p) (e : ι → A) (c : ι → ℝ)
    (hc : ∀ s : Multiset ι, (s.map c).sum ≤ p (s.map e).sum) :
    ∃ p' : A → ℝ, IsSubadditiveFun p' ∧ p' ≤ p ∧ ∀ i, p' (-e i) ≤ p 0 - c i := by
  let g : A → Multiset ι → ℝ := fun a s => p (a + (s.map e).sum) - (s.map c).sum
  have hb : ∀ a, BddBelow (Set.range (g a)) := fun a => ⟨-p (-a), by
    rintro _ ⟨s, rfl⟩
    have h := hp (-a) (a + (s.map e).sum)
    rw [neg_add_cancel_left] at h
    have := hc s
    simp only [g]
    linarith⟩
  refine ⟨fun a => ⨅ s, g a s, fun a b => ?_, fun a => ?_, fun i => ?_⟩
  · refine le_ciInf_add_ciInf fun s t => (ciInf_le (hb _) (s + t)).trans ?_
    have h := hp (a + (s.map e).sum) (b + (t.map e).sum)
    simp only [g, Multiset.map_add, Multiset.sum_add]
    rw [add_add_add_comm a b]
    linarith
  · simpa [g] using ciInf_le (hb a) 0
  · simpa [g] using ciInf_le (hb (-e i)) {i}

theorem exists_homog {p : A → ℝ} (hp : IsSubadditiveFun p) :
    ∃ p' : A → ℝ, IsSubadditiveFun p' ∧ ∀ (n : ℕ) a, (n + 1) * p' a ≤ p ((n + 1) • a) := by
  let g : A → ℕ → ℝ := fun a n => p ((n + 1) • a) / (n + 1)
  have hb : ∀ a, BddBelow (Set.range (g a)) := fun a => ⟨-p (-a), by
    rintro _ ⟨n, rfl⟩
    have h := hp.neg_le ((n + 1) • a)
    rw [← smul_neg] at h
    have := hp.succ_nsmul_le n (-a)
    simp only [g]
    rw [le_div_iff₀ (by positivity)]
    linarith⟩
  refine ⟨fun a => ⨅ n, g a n, fun a b => ?_, fun n a => ?_⟩
  · refine le_ciInf_add_ciInf fun n m => (ciInf_le (hb _) (n * m + n + m)).trans ?_
    have h := hp ((m + 1) • (n + 1) • a) ((n + 1) • (m + 1) • b)
    have h₁ := hp.succ_nsmul_le m ((n + 1) • a)
    have h₂ := hp.succ_nsmul_le n ((m + 1) • b)
    have e₁ : (n * m + n + m + 1) • (a + b) = (m + 1) • (n + 1) • a + (n + 1) • (m + 1) • b := by
      rw [smul_add, smul_smul, smul_smul]
      congr 2 <;> ring
    have e₂ : ((n * m + n + m : ℕ) : ℝ) + 1 = (n + 1) * (m + 1) := by push_cast; ring
    simp only [g]
    rw [e₁, e₂, div_add_div _ _ (by positivity) (by positivity)]
    gcongr
    linarith
  · have := ciInf_le (hb a) n
    simp only [g] at this
    rwa [le_div_iff₀ (by positivity), mul_comm] at this

theorem exists_minimal {p : A → ℝ} (hp : IsSubadditiveFun p) : ∃ f, f ≤ p ∧ Minimal IsSubadditiveFun f := by
  have key := zorn_le_nonempty_Ici₀ (α := {f : A → ℝ // IsSubadditiveFun f}ᵒᵈ) (OrderDual.toDual ⟨p, hp⟩) ?_ _ le_rfl
  · obtain ⟨⟨f, hf⟩, hfp, hm⟩ := key
    exact ⟨f, hfp, hf, fun g hg hgf => hm (b := OrderDual.toDual ⟨g, hg⟩) hgf⟩
  intro C hC hch y hy
  have : Nonempty C := ⟨⟨y, hy⟩⟩
  let g : C → A → ℝ := fun f => (OrderDual.ofDual f.1).1
  have hg : ∀ f, IsSubadditiveFun (g f) := fun f => (OrderDual.ofDual f.1).2
  have hb : ∀ a, BddBelow (Set.range fun f => g f a) := fun a => ⟨-p (-a), by
    rintro _ ⟨f, rfl⟩
    have : g f (-a) ≤ p (-a) := hC f.2 (-a)
    linarith [(hg f).neg_le a]⟩
  refine ⟨OrderDual.toDual ⟨fun a => ⨅ f, g f a, fun a b => ?_⟩, fun z hz a => ciInf_le (hb a) ⟨z, hz⟩⟩
  refine le_ciInf_add_ciInf fun f f' => ?_
  rcases hch.total f.2 f'.2 with h | h
  · have : g f' a ≤ g f a := h a
    linarith [ciInf_le (hb (a + b)) f', hg f' a b]
  · have : g f b ≤ g f' b := h b
    linarith [ciInf_le (hb (a + b)) f, hg f a b]

theorem minimal_neg {f : A → ℝ} (hf : Minimal IsSubadditiveFun f) (h0 : f 0 ≤ 0) (a : A) : f (-a) = -f a := by
  obtain ⟨g, hg, hgf⟩ := exists_homog hf.1
  have hle : g ≤ f := fun x => by simpa using hgf 0 x
  rw [hf.eq_of_le hg hle] at hgf
  obtain ⟨f', hf', hle', h⟩ := exists_lower hf.1 (fun _ : Unit => a) (fun _ => f a) fun s => by
    rw [Multiset.map_const', Multiset.map_const', Multiset.sum_replicate, Multiset.sum_replicate]
    rcases s.card with _ | n
    · simpa using hf.1.zero_nonneg
    · simpa using hgf n a
  rw [hf.eq_of_le hf' hle'] at h
  linarith [h (), hf.1.neg_le a]

theorem exists_addHom {p : A → ℝ} (hp : IsSubadditiveFun p) (h0 : p 0 ≤ 0) (e : ι → A) (c : ι → ℝ)
    (hc : ∀ s : Multiset ι, (s.map c).sum ≤ p (s.map e).sum) :
    ∃ f : A →+ ℝ, (∀ a, f a ≤ p a) ∧ ∀ i, c i ≤ f (e i) := by
  obtain ⟨p', hp', hle, he⟩ := exists_lower hp e c hc
  obtain ⟨f, hfp, hf⟩ := exists_minimal hp'
  have hneg := minimal_neg hf ((hfp 0).trans ((hle 0).trans h0))
  refine ⟨AddMonoidHom.mk' f fun a b => ?_, fun a => (hfp a).trans (hle a), fun i => ?_⟩
  · have h := hf.1 (-a) (-b)
    rw [← neg_add, hneg, hneg, hneg] at h
    linarith [hf.1 a b]
  · have h := (hfp (-e i)).trans (he i)
    rw [hneg] at h
    change c i ≤ f (e i)
    linarith

end AbcFoundations.Tiling.AdditiveLaws
