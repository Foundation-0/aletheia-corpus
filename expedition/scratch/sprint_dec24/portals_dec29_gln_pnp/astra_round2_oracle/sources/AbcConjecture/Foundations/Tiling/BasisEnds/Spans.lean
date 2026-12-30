module

public import AbcConjecture.Foundations.Tiling.PencilLaws.Link

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.End
variable {A B ι : Type} {P : A → Type} {P' : B → Type} [∀ ω, Fintype (P ω)] [∀ ω, Fintype (P' ω)]

def Spans (e : End A) (n : ∀ ω, P ω → ∀ l, e.X l) (c : ∀ ω, P ω → ℚ) : Prop :=
  ∀ ω x, e.T ω x = ∑ p, chi (x = n ω p) * c ω p

theorem Spans.self (e : End A) : e.Spans (fun _ y => y) e.T := fun ω x => (sum_chi_mul' x (e.T ω)).symm

def join (e : End A) (f : End B) (x : ∀ l, e.X l) (y : ∀ l, f.X l) : ∀ l, (e.mul f).X l := Sum.rec x y

theorem tot_join (e : End A) (f : End B) (x y) : (e.mul f).tot (join e f x y) = e.tot x + f.tot y := tot_mul ..

theorem Spans.mul {e : End A} {f : End B} {n c n' c'} (h : e.Spans (P := P) n c) (h' : f.Spans (P := P') n' c') :
    (e.mul f).Spans (P := fun ω => P ω.1 × P' ω.2) (fun ω p => join e f (n ω.1 p.1) (n' ω.2 p.2))
      fun ω p => c ω.1 p.1 * c' ω.2 p.2 := fun ω x => by
  refine (congrArg₂ (· * ·) (h _ _) (h' _ _)).trans ((sum_mul_sum ..).trans ?_)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => sum_congr rfl fun p' _ => (mul_mul_mul_comm ..).trans (congrArg (· * _) ?_)
  refine (chi_and _ _).symm.trans (congrArg chi (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (l | l)
    exacts [congrFun H.1 l, congrFun H.2 l]
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem Spans.blk [Fintype ι] {a : ι → End A} {P : ι → A → Type} [∀ i ω, Fintype (P i ω)]
    {n : ∀ i ω, P i ω → ∀ l, (a i).X l} {c : ∀ i ω, P i ω → ℚ}
    (h : ∀ i, (a i).Spans (P := P i) (n i) (c i)) :
    (blk a).Spans (P := fun ω => P ω.1 ω.2) (fun ω p => emb a ω.1 (n ω.1 ω.2 p)) fun ω => c ω.1 ω.2 := fun ω x => by
  simp only [blk_T, h ω.1 ω.2, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [mul_left_comm (chi (x = emb a ω.1 _)), sum_chi_mul]

theorem Spans.loc {e e' : End A} {m n c} (h : e.Spans (P := P) m c) (h' : e'.Spans n c)
    (hdet : ∀ l ω p ω' p', (∀ l', e'.d l' = e.d l → n ω p l' = n ω' p' l') → m ω p l = m ω' p' l)
    (hw : ∀ ω p, e.tot (m ω p) ≤ e'.tot (n ω p)) : e.Loc e' := by
  let R (l : e.L) (x : ∀ l, e.X l) (x' : ∀ l, e'.X l) : Prop :=
    ∃ ω p, (∀ l', e'.d l' = e.d l → x' l' = n ω p l') ∧ x l = m ω p l
  have hR (x ω p) : (∀ l, R l x (n ω p)) ↔ x = m ω p :=
    ⟨fun H => funext fun l => let ⟨ω', p', h₁, h₂⟩ := H l; h₂.trans (hdet l ω p ω' p' h₁).symm,
      fun H l => ⟨ω, p, fun _ _ => rfl, congrFun H l⟩⟩
  refine Loc.of_basis n c h' (indicator_mem_localKernelSubmonoid e.d R (fun l x₁ x₂ x₁' x₂' h₁ h₂ => propext ?_) fun _ _ => Iff.rfl)
    (fun ω x => by simp only [hR, h ω x]) fun ω x p _ hx => ?_
  · refine exists₂_congr fun ω p => and_congr (forall₂_congr fun l' hl' => ?_) ?_
    · rw [h₂ l' hl']
    · rw [h₁ l rfl]
  · obtain rfl := (hR _ _ _).1 (chi_ne_zero.1 hx)
    exact hw ω p

end AbcFoundations.Tiling.End
