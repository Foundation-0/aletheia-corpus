module

public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthBasic

@[expose] public section

open Filter Topology
noncomputable section
namespace AbcFoundations.DefinableEnd
universe u
open PP PP.Sub FiniteLengthSystem

section Elements
variable {R : Type} [CommRing R] {M : PP.{u} R} {ι : Type} [Fintype ι]

theorem mapEnd_mono (f : M.defEnd) {A B : M.Sub ι} (h : A ≤ B) : A.mapEnd f ≤ B.mapEnd f :=
  (gc_mapEnd f).monotone_l h

theorem mapEnd_neg (f : M.defEnd) (A : M.Sub ι) : A.mapEnd (-f) = A.mapEnd f := by
  have le : ∀ g : M.defEnd, A.mapEnd (-g) ≤ A.mapEnd g := by
    rintro g _ ⟨x, hx, rfl⟩
    exact (A.mapEnd g).1.neg_mem ⟨x, hx, rfl⟩
  exact le_antisymm (le f) (by simpa using le (-f))

theorem mapEnd_mul_top_le (f g : M.defEnd) : (⊤ : M.Sub ι).mapEnd (f * g) ≤ (⊤ : M.Sub ι).mapEnd f := by
  rw [mapEnd_mul]
  exact mapEnd_mono f le_top

theorem mapEnd_top_eq_bot {f : M.defEnd} : (⊤ : M.Sub Unit).mapEnd f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ mapEnd_zero ⊤⟩
  exact congrFun (mem_bot.1 (h.le ⟨fun _ => w, trivial, rfl⟩)) ()

theorem mapEnd_top_eq_pow (f : M.defEnd) : (⊤ : M.Sub ι).mapEnd f = ((⊤ : M.Sub Unit).mapEnd f).pow ι := by
  rw [← mapEnd_pow, pow_top]

theorem apply_of_mem_image {e : M.defEnd} (he : e * e = e) {x : ι → M.W} (hx : x ∈ ((⊤ : M.Sub ι).mapEnd e).1)
    (i : ι) : e.1 (x i) = x i := by
  obtain ⟨y, -, rfl⟩ := hx
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem apply_eq_zero_of_mem_image {e e' : M.defEnd} (h : e * e' = 0) {x : ι → M.W}
    (hx : x ∈ ((⊤ : M.Sub ι).mapEnd e').1) (i : ι) : e.1 (x i) = 0 := by
  obtain ⟨y, -, rfl⟩ := hx
  exact LinearMap.congr_fun (congrArg Subtype.val h) (y i)

theorem mapEnd_add_of_orth {e e' : M.defEnd} (he : e * e = e) (he' : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : (⊤ : M.Sub ι).mapEnd (e + e') = (⊤ : M.Sub ι).mapEnd e ⊔ (⊤ : M.Sub ι).mapEnd e' ∧
      (⊤ : M.Sub ι).mapEnd e ⊓ (⊤ : M.Sub ι).mapEnd e' = ⊥ := by
  refine ⟨le_antisymm (mapEnd_add_le e e' ⊤) (sup_le ?_ ?_), bot_unique fun x hx => mem_bot.2 (funext fun i => ?_)⟩
  · simpa only [add_mul, he, h', add_zero] using mapEnd_mul_top_le (ι := ι) (e + e') e
  · simpa only [add_mul, he', h, zero_add] using mapEnd_mul_top_le (ι := ι) (e + e') e'
  · exact (apply_of_mem_image he hx.1 i).symm.trans (apply_eq_zero_of_mem_image h hx.2 i)

theorem inf_ker_eq_bot {f : M.defEnd} (hf : Function.Injective f.1) (A : M.Sub ι) :
    A ⊓ comapEnd f ⊥ = ⊥ :=
  bot_unique fun _ hx => mem_bot.2 <| funext fun i =>
    hf ((congrFun (mem_bot.1 (mem_comapEnd.1 hx.2)) i).trans (map_zero f.1).symm)

theorem exists_end_of_total (Γ : M.Sub (Unit ⊕ Unit)) (total : ∀ w, ∃ x ∈ Γ.1, x (.inl ()) = w)
    (single : ∀ x ∈ Γ.1, x (.inl ()) = 0 → x (.inr ()) = 0) :
    ∃ f : M.defEnd, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  choose p mem fst using total
  have value : ∀ x ∈ Γ.1, x (.inr ()) = p (x (.inl ())) (.inr ()) := fun x hx =>
    sub_eq_zero.1 (single _ (Γ.1.sub_mem hx (mem _)) (sub_eq_zero.2 (fst _).symm))
  let f : M.W →ₗ[R] M.W :=
    { toFun w := p w (.inr ())
      map_add' v w := by
        have := value _ (Γ.1.add_mem (mem v) (mem w))
        rw [Pi.add_apply, Pi.add_apply, fst, fst] at this
        exact this.symm
      map_smul' c w := by
        have := value _ (Γ.1.smul_mem c (mem w))
        rw [Pi.smul_apply, Pi.smul_apply, fst] at this
        exact this.symm }
  have graph : ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ())) := fun x => ⟨value x, fun h => by
    have same : x = p (x (.inl ())) := funext fun
      | .inl () => (fst _).symm
      | .inr () => h
    exact same ▸ mem _⟩
  exact ⟨⟨f, Γ.1, Γ.2, graph⟩, graph⟩

theorem map_graph (f : M.defEnd) : (graph f).map (sel R Sum.inl) = (⊤ : M.Sub Unit) :=
  top_unique fun y _ => mem_map_selection_iff.2 ⟨Sum.elim y fun _ => f.1 (y ()), mem_graph.2 rfl, rfl⟩

theorem map_graph_inf (f g : M.defEnd) :
    (graph f ⊓ graph g).map (sel R Sum.inl) = (⊥ : M.Sub Unit).comapEnd (f - g) := by
  refine Sub.ext fun y => mem_map_selection_iff.trans ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_bot.2 (funext fun _ => sub_eq_zero.2 ((mem_graph.1 hx.1).symm.trans (mem_graph.1 hx.2)))
  · exact ⟨Sum.elim y fun _ => f.1 (y ()), ⟨mem_graph.2 rfl, mem_graph.2
      (sub_eq_zero.1 (congrFun (mem_bot.1 (mem_comapEnd.1 hy)) ()))⟩, rfl⟩
end Elements

section Lengths
variable {R : Type} [CommRing R] {M : FiniteLengthSystem.{u} R} {ι : Type} [Fintype ι]

theorem length_sup_le₄ (A B : M.Sub ι) : lg (A ⊔ B) ≤ lg A + lg B := by
  linarith [length_modular₂ A B, length_nonneg₃ (A ⊓ B)]

theorem length_mapEnd_le₂ (f : M.toPP.defEnd) (S : M.Sub ι) : lg (M := M) (S.mapEnd f) ≤ lg S := by
  linarith [length_eq_mapEnd_add_inf_ker f S, length_nonneg₃ (M := M) (S ⊓ comapEnd f ⊥)]

theorem length_mapEnd_of_injective {f : M.toPP.defEnd} (hf : Function.Injective f.1) (S : M.Sub ι) :
    lg (M := M) (S.mapEnd f) = lg S := by
  rw [length_eq_mapEnd_add_inf_ker f S, inf_ker_eq_bot hf, length_bot₂, add_zero]

theorem exists_end (Γ : M.Sub (Unit ⊕ Unit)) (h₁ : lg (Γ.map (sel R Sum.inl) : M.Sub Unit) = M.mass)
    (h₂ : lg Γ = M.mass) : ∃ f : M.toPP.defEnd, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have onto : (Γ.map (sel R Sum.inl) : M.Sub Unit) = ⊤ := RkLat.eq_top_of_val (L := M.Sub Unit) h₁.ge
  have split := length_eq_map_add_ker (sel R (Sum.inl : Unit → Unit ⊕ Unit)) Γ
  have ker : Γ ⊓ Sub.comap (sel R Sum.inl) (⊥ : M.Sub Unit) = ⊥ :=
    RkLat.eq_bot_of_val (L := M.Sub (Unit ⊕ Unit)) (by rw [val_eq_length]; linarith)
  refine exists_end_of_total Γ (fun w => ?_) fun x hx h => ?_
  · obtain ⟨x, hx, e⟩ := mem_map_selection_iff.1 (onto.ge (mem_top fun _ => w))
    exact ⟨x, hx, congrFun e ()⟩
  · exact congrFun (mem_bot.1 (ker.le ⟨hx, mem_comap_selection_iff.2 (mem_bot.2 (funext fun _ => h))⟩)) _

theorem length_map_of_le_graph {f : M.toPP.defEnd} {G : M.Sub (Unit ⊕ Unit)} (h : G ≤ graph f) :
    lg (G.map (sel R Sum.inl) : M.Sub Unit) = lg G := by
  have ker : G ⊓ Sub.comap (sel R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := bot_unique fun x hx => by
    have fst : x (.inl ()) = 0 := congrFun (mem_bot.1 (mem_comap_selection_iff.1 hx.2)) ()
    refine mem_bot.2 (funext fun
      | .inl () => fst
      | .inr () => by rw [mem_graph.1 (h hx.1), fst, map_zero]; rfl)
  rw [length_eq_map_add_ker (sel R (Sum.inl : Unit → Unit ⊕ Unit)) G, ker, length_bot₂, add_zero]

theorem length_graph₂ (f : M.toPP.defEnd) : lg (M := M) (graph f) = M.mass := by
  rw [← length_map_of_le_graph le_rfl, map_graph, FiniteLengthSystem.mass]

theorem d1_graph (f g : M.toPP.defEnd) : ValLat.d1 (L := M.Sub (Unit ⊕ Unit)) (graph f) (graph g) =
    2 * lg ((⊤ : M.Sub Unit).mapEnd (f - g) : M.Sub Unit) := by
  have meet := length_map_of_le_graph (M := M) (inf_le_left : graph f ⊓ graph g ≤ graph f)
  have modular := length_modular₂ (M := M) (graph f) (graph g)
  have rank := length_eq_mapEnd_add_inf_ker (f - g) (⊤ : M.Sub Unit)
  rw [map_graph_inf] at meet
  rw [length_graph₂, length_graph₂, FiniteLengthSystem.mass] at modular
  rw [top_inf_eq] at rank
  rw [ValLat.d1, val_eq_length, val_eq_length]
  linarith

theorem rel_mapEnd_le (f g : M.toPP.defEnd) (S : M.Sub ι) : ValLat.rel (S.mapEnd f : M.Sub ι) (S.mapEnd g) ≤
    Fintype.card ι * lg ((⊤ : M.Sub Unit).mapEnd (f - g) : M.Sub Unit) := by
  have le : S.mapEnd f ≤ S.mapEnd g ⊔ (⊤ : M.Sub ι).mapEnd (f - g) := by
    have := mapEnd_add_le g (f - g) S
    rw [add_sub_cancel] at this
    exact this.trans (sup_le_sup_left (mapEnd_mono _ le_top) _)
  have := (length_mono₂ (M := M) (sup_le le le_sup_left)).trans (length_sup_le₄ _ _)
  rw [mapEnd_top_eq_pow, length_pow₃] at this
  rw [ValLat.rel_eq_sup, val_eq_length, val_eq_length]
  linarith

theorem exists_lim (f : ℕ → M.toPP.defEnd)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, lg (Sub.mapEnd (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toPP.defEnd, Tendsto (fun n => lg (Sub.mapEnd (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) := by
  obtain ⟨Γ, lim⟩ := ValLat.exists_lim (L := M.Sub (Unit ⊕ Unit)) (fun n => graph (f n)) fun ε hε =>
    (h _ (half_pos hε)).imp fun N hN m hm n hn => by linarith [d1_graph (f m) (f n), hN m hm n hn]
  have length : lg Γ = M.mass := by
    refine (abs_sub_nonpos.1 (ge_of_tendsto' lim fun n => ?_)).symm
    simpa only [val_eq_length, length_graph₂] using ValLat.abs_val_sub_le (L := M.Sub _) (graph (f n)) Γ
  have onto : lg (Γ.map (sel R Sum.inl) : M.Sub Unit) = M.mass := by
    refine (abs_sub_nonpos.1 (ge_of_tendsto' lim fun n => le_trans ?_ (d1_map (sel R Sum.inl) _ Γ))).symm
    rw [map_graph]
    exact ValLat.abs_val_sub_le (L := M.Sub Unit) ⊤ (Γ.map (sel R Sum.inl))
  obtain ⟨g, hg⟩ := exists_end Γ onto length
  obtain rfl : Γ = graph g := Sub.ext fun x => (hg x).trans mem_graph.symm
  simp only [d1_graph] at lim
  exact ⟨g, by simpa using lim.const_mul 2⁻¹⟩
end Lengths

end AbcFoundations.DefinableEnd
