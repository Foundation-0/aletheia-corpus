import UniversalDet.GroundBounds

/-!
# Replacement in a set-generic extension of a transitive ZF model

For each possible input name from a bound and condition, collect the
minimum ranks of names determining outputs. No individual output name
is chosen uniformly in the ground.
-/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet Iteration

def Output {α : Type} (φ : Form (Two α)) : Binary (Three α) :=
  fun M v z r => ∃ u ∈ v none, ∃ q ∈ v (some none), z = pair u q ∧
    forces M (v (some none)) (v (some (some none))) q φ
      (bindVar r (bindVar u (fun i => v (some (some (some i))))))

theorem output_code {α : Type} (φ : Form (Two α)) : Definable (Output φ) := by
  intro β f x y
  unfold Output
  apply Expressible.bounded
  apply Expressible.bounded
  apply Expressible.conj
  · apply Expressible.ordered
  let u := fun i => some (some (f (some (some (some i)))))
  have h := forces_code φ (some (some (f (some none)))) (some (some (f (some (some none)))))
    none (put (some (some y)) (put (some none) u))
  simp only [compose_put] at h
  exact h

variable {M P R L g : Z} {α : Type}

theorem uniform_names (b : Base M P R) (hL : L ∈ M)
    [Fintype α] (φ : Form (Two α)) (v : Env α) (hv : InModel M v) :
    ∃ B ∈ M, ∀ u ∈ L, ∀ q ∈ P,
      (∃ y ∈ M, forces M P R q φ (bindVar y (bindVar u v))) →
        ∃ y ∈ B, forces M P R q φ (bindVar y (bindVar u v)) := by
  have hw := ((hv.cons b.order.order).cons b.order.conditions).cons hL
  obtain ⟨B,hb,k⟩ := collection b.model (b.model.product hL b.order.conditions) (output_code φ) hw
  refine ⟨B,hb,?_⟩
  rintro u hu q hq ⟨y,hy,f⟩
  obtain ⟨z,hz,a,_,p,_,e,w⟩ :=
    k _ (pair_mem_prod.mpr ⟨hu,hq⟩) ⟨y,hy,u,hu,q,hq,rfl,f⟩
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact ⟨z,hz,w⟩

theorem val_bind (g u : Z) (v : Env α) :
    val g ∘ bindVar u v = bindVar (val g u) (val g ∘ v) := by
  funext i; cases i <;> rfl

theorem Base.replacement (b : Base M P R) (gen : Generic M P R g) :
    Replaces (extension M g) := by
  intro n φ v hv X hx uniq
  let W := extension M g
  choose w hw e using fun i => (eval_extension _ _ _).mp (hv i)
  have he : val g ∘ w = v := funext e
  obtain ⟨t,ht,et⟩ := (eval_extension _ _ _).mp hx
  have hL := coords_mem b.model ht
  obtain ⟨B,hb,bd⟩ := uniform_names b hL φ w hw
  let Y := W.sep (fun y => ∃ x ∈ X, Holds W φ (bindVar y (bindVar x v)))
  have bound : ∀ y ∈ Y, ∃ r ∈ B, val g r = y := by
    intro y hy
    obtain ⟨k,x,hxm,rel⟩ := mem_sep.mp hy
    obtain ⟨u,hu,eu⟩ := value_bound et x hxm
    obtain ⟨s,hs,es⟩ := (eval_extension _ _ _).mp k
    have huw := (show InModel M w from hw).cons (b.model.trans _ hL hu)
    have tr := b.truth gen φ _ (huw.cons hs)
    rw [val_bind,val_bind,he,es,eu] at tr
    obtain ⟨q,hq,f⟩ := tr.mp rel
    obtain ⟨r,hr,h⟩ := bd u hu q (gen.cond _ hq) ⟨s,hs,f⟩
    have rM := b.model.trans _ hb hr
    have tr' := b.sound gen hq φ _ (huw.cons rM) h
    rw [val_bind,val_bind,he,eu] at tr'
    exact ⟨r,hr,(uniq _ hxm).unique ⟨(eval_extension _ _ _).mpr ⟨r,rM,rfl⟩,tr'⟩ ⟨k,rel⟩⟩
  have code : Expressible (fun U (z : Two (Fin n) → Z) =>
      ∃ x ∈ z (some none), Holds U φ
        (bindVar (z none) (bindVar x (fun i => z (some (some i)))))) := by
    apply Expressible.bounded
    exact Limit.Down.code_two φ (some ∘ some ∘ some) none (some none)
  obtain ⟨r,hr,_,eq⟩ := b.collect gen hb code _ (hv.cons hx) bound
    (fun y hy => mem_sep.trans (and_iff_right hy))
  exact ⟨Y,(eval_extension _ _ _).mpr ⟨r,hr,eq⟩,fun _ => mem_sep⟩

end
end UniversalDet.Forcing
