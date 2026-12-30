import GaussianModel.Foundations.Existence.RationalFamilies.Families

noncomputable section
namespace GaussianFoundations.Existence
open Filter Galois Lin.Sub Matrix
variable {N N' X X' ι κ μ : Type} [Hermitian N] [Hermitian N'] {𝓕 : Set (X → ℂ)} {𝓕' : Set (X' → ℂ)} {L L' : Lin} [Sited L] [Sited L']

theorem Rational.exists_fEmb (F : ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι) (mono : ∀ {ι : Type} [Finite ι] {A B : L.Sub ι}, A ≤ B → F A ≤ F B)
    (map : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) A, F (.map f A) = (F A).map f)
    (rank : ∀ {ι : Type} [Finite ι] (A : L.Sub ι), rk (F A) = rk A) (move : ∀ {ι : Type} [Finite ι] (g) (A : L.Sub ι), F (perm g A) = perm g (F A)) :
    ∃ σ : SitedFieldEmbedding L L', ∀ {ι : Type} [Finite ι] (A : L.Sub ι), σ A = F A := by
  have top {ι : Type} [Finite ι] : F (⊤ : L.Sub ι) = ⊤ := rk_eq_card.1 (by simp [rank])
  let φ : Lax L L' := ⟨F, top, rk_eq_zero.1 (by rw [rank, rk_bot]), fun h => by rw [← map_le_iff] at h ⊢; exact (map ..).ge.trans (mono h)⟩
  have sup {ι : Type} [Finite ι] (A B : L.Sub ι) : F (A ⊔ B) = F A ⊔ F B := by
    simp only [Lin.Sub.sup_eq_map, map]; exact congrArg _ (φ.map_prod A B)
  exact ⟨⟨⟨⟨φ, map, fun f A => eq_of_le_of_rk_le (φ.comap_le A f) (by simp only [φ, rank, rk_comap, exc, ← top, ← map, ← sup, le_rfl])⟩, rank⟩, move⟩,
    fun _ => rfl⟩

namespace Embeds
variable (j : Embeds N N') [Fintype ι] [Fintype κ]

theorem matrix_mul {ι : Type} (f : Matrix ι κ N) (g : Matrix κ μ N) : (f * g).map j = f.map j * g.map j := by ext; simp [mul_apply]

theorem mrank_map (f : Matrix ι κ N) : mrank (f.map j) = mrank f := by
  classical
  have H {N : Type} [Hermitian N] (f : Matrix ι κ N) : mrank f = rank (CStarMatrix.ofMatrix (f * fᴴ)) := by
    rw [← mrank_eq_rank, ← mrank_mul_matrixRangeProjection, mul_matrixRangeProjection]
  rw [H, H, ← conjTranspose_map j (map_star j.toStarAlgHom), ← matrix_mul]
  exact rank_map (N := CStarMatrix ι ι N) (N' := CStarMatrix ι ι N') (f := CStarMatrix.mapₙₐ (n := ι) j.toStarAlgHom.toNonUnitalStarAlgHom)
    (fun x => (mτ_apply (ι := ι) (N := N') _).trans ((Finset.sum_congr rfl fun i _ => j.τ_map (x i i)).trans (mτ_apply (ι := ι) (N := N) x).symm)) (.ofMatrix (f * fᴴ))

variable [Constants N] [Constants N']

private theorem proj_image_map (A : (k N).Sub ι) : proj (image ((proj A).map j)) = (proj A).map j :=
  (proj_image _).trans (matrixRangeProjection_proj ⟨by simp [IsIdempotentElem, ← matrix_mul], IsHermitian.map (star_proj A) _ (map_star j.toStarAlgHom)⟩)

private theorem image_map (f : Matrix ι κ N) : image ((proj (image f)).map j) = image (f.map j) :=
  (eq_of_le_of_rk_le (by rw [image_le, proj_image_map, ← matrix_mul, proj_image_mul]) (by simp [mrank_map])).symm

theorem exists_emb : ∃ σ : SitedFieldEmbedding (k N) (k N'), ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (f : Matrix ι κ N), σ (image f) = image (f.map j) := by
  refine (Rational.exists_fEmb (fun {ι} _ A => let _ := Fintype.ofFinite ι; image ((proj A).map j)) ?_ ?_ ?_ ?_).imp
    fun σ e ι κ _ _ f => by rw [e]; convert image_map j f
  all_goals intro ι
  · intro _ A B l; let _ := Fintype.ofFinite ι
    dsimp only; rw [image_le, proj_image_map, ← matrix_mul, le_iff_proj.1 l]
  · intro κ _ _ f A; let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
    dsimp only; rw [map_image, map_eq_push, push, image_map, matrix_mul]; congr 2; ext; simp [Mat.over]
  · intro _ A; let _ := Fintype.ofFinite ι; simp [mrank_map]
  · intro _ g A; let _ := Fintype.ofFinite ι
    dsimp only; rw [perm_image, Constants.proj_perm]; congr 1; ext; simp

def emb : SitedFieldEmbedding (k N) (k N') := j.exists_emb.choose

theorem emb_image (f : Matrix ι κ N) : j.emb (image f) = image (f.map j) := j.exists_emb.choose_spec f
theorem proj_emb (A : (k N).Sub ι) : proj (j.emb A) = (proj A).map j := by rw [← proj_image_map, ← emb_image, image_proj]
@[simp] theorem projection_emb (A : Sp N) : pr (j.emb A) = j (pr A) := congrFun₂ (j.proj_emb A) () ()
theorem emb_im (x : N) : j.emb (im x) = im (j x) := by simpa [image_unit] using j.emb_image (of fun _ _ : Unit => x)
theorem emb_smul (x : N) (A : Sp N) : j.emb (x • A) = j x • j.emb A := by simp [smul_def, emb_im]

end Embeds

variable [Constants N] [Constants N']

theorem IsRational.emb [Fintype ι] {A : X → (k N).Sub ι} (h : IsRational 𝓕 A) (j : Embeds N N') : IsRational 𝓕 fun x => j.emb (A x) :=
  h.lipschitz (fun _ A => j.emb A) (by simp) fun μ _ f h => by
    simp only [j.emb_image]; exact (hasCoeffs_matrix.2 fun a b => (hasCoeffs_matrix.1 h a b).map j.toStarAlgHom).isRational

theorem Rational.tendsto_cocountable {p : X' → X} (c : ∀ x, (p ⁻¹' {x}).Countable) : Tendsto p cocountable cocountable := fun _ h =>
  mem_cocountable.2 (by simpa only [Set.biUnion_preimage_singleton] using! (mem_cocountable.1 h).biUnion fun x _ => c x)

theorem IsRational.comp [Fintype ι] {A : X → (k N).Sub ι} (r : IsRational 𝓕 A) {p : X' → X} (c : ∀ x, (p ⁻¹' {x}).Countable)
    (h : ∀ φ ∈ 𝓕, φ ∘ p ∈ 𝓕') : IsRational 𝓕' fun x => A (p x) := fun ε q =>
  let ⟨m, n, _, a, k, d⟩ := r ε q; ⟨m, n, _, a, fun j => h _ (k j), (Rational.tendsto_cocountable c).eventually d⟩

namespace FunctionField
variable (K : FunctionField N 𝓕)

theorem exists_fEmb (a : ∀ {ι : Type} [Finite ι], L.Sub ι → X → (k N).Sub ι) (rat : ∀ {ι : Type} [Fintype ι] (A : L.Sub ι), IsRational 𝓕 (a A))
    (mono : ∀ {ι : Type} [Finite ι] {A B : L.Sub ι}, A ≤ B → ∀ᵍ x, a A x ≤ a B x)
    (map : ∀ {ι κ : Type} [Finite ι] [Finite κ] (A) (f : Mat ι κ), ∀ᵍ x, a (.map f A) x = (a A x).map f)
    (rank : ∀ {ι : Type} [Finite ι] (A : L.Sub ι), ∀ᵍ x, rk (a A x) = rk A)
    (move : ∀ {ι : Type} [Finite ι] (g) (A : L.Sub ι), ∀ᵍ x, a (perm g A) x = perm g (a A x)) :
    ∃ σ : SitedFieldEmbedding L K, ∀ {ι : Type} [Finite ι] (A : L.Sub ι), K.HasVal (σ A) (a A) := by
  have := K.neBot
  have H {ι : Type} [Finite ι] (A : L.Sub ι) := let _ := Fintype.ofFinite ι; K.val_ofVal (K.exists_val (rat A))
  obtain ⟨σ, e⟩ := Rational.exists_fEmb (L := L) (L' := K) (fun A => K.ofVal (a A)) (fun l => ((H _).le_iff (H _)).2 (mono l)) (fun f A => ((H _).eq_iff ((H A).map f)).2 (map A f))
    (fun A => (H A).rk_of_frequently (p := (· = rk A)) (rank A).frequently) fun g A => ((H _).eq_iff ((H A).perm g)).2 (move g A)
  exact ⟨σ, fun A => (e A).symm ▸ H A⟩

theorem exists_extend (K' : FunctionField N' 𝓕) (j : Embeds N N') :
    ∃ σ : SitedFieldEmbedding K K', ∀ {ι : Type} [Finite ι] (A : K.Sub ι), K'.HasVal (σ A) fun x => j.emb (K.val A x) :=
  K'.exists_fEmb (fun A x => j.emb (K.val A x)) (fun A => (K.rational A).emb j) (fun l => by simpa using K.val_mono l)
    (fun A f => (K.val_map A f).mono (by simp +contextual)) (fun A => by simpa using K.rk_val A) fun g A => (K.val_perm g A).mono (by simp +contextual)

def extend (K' : FunctionField N' 𝓕) (j : Embeds N N') : SitedFieldEmbedding K K' := (K.exists_extend K' j).choose

theorem val_extend [Finite ι] (K' : FunctionField N' 𝓕) (j : Embeds N N') (A : K.Sub ι) :
    K'.HasVal (K.extend K' j A) fun x => j.emb (K.val A x) := (K.exists_extend K' j).choose_spec A

theorem exists_along (K' : FunctionField N 𝓕') (p : X' → X) (c : ∀ x, (p ⁻¹' {x}).Countable) (h : ∀ φ ∈ 𝓕, φ ∘ p ∈ 𝓕') :
    ∃ σ : SitedFieldEmbedding K K', ∀ {ι : Type} [Finite ι] (A : K.Sub ι), K'.HasVal (σ A) fun x => K.val A (p x) :=
  have t := Rational.tendsto_cocountable c
  K'.exists_fEmb (fun A x => K.val A (p x)) (fun A => (K.rational A).comp c h) (fun l => t.eventually (K.val_mono l))
    (fun A f => t.eventually (K.val_map A f)) (fun A => t.eventually (K.rk_val A)) fun g A => t.eventually (K.val_perm g A)

def along (K' : FunctionField N 𝓕') (p : X' → X) (c : ∀ x, (p ⁻¹' {x}).Countable) (h : ∀ φ ∈ 𝓕, φ ∘ p ∈ 𝓕') : SitedFieldEmbedding K K' :=
  (K.exists_along K' p c h).choose

theorem val_along [Finite ι] (K' : FunctionField N 𝓕') (p c h) (A : K.Sub ι) : K'.HasVal (K.along K' p c h A) fun x => K.val A (p x) :=
  (K.exists_along K' p c h).choose_spec A

variable [Functions 𝓕]

theorem exists_const : ∃ σ : SitedFieldEmbedding (k N) K, ∀ {ι : Type} [Finite ι] (A : (k N).Sub ι), K.HasVal (σ A) fun _ => A :=
  K.exists_fEmb (fun A _ => A) .const (fun l => .of_forall fun _ => l) (by simp) (by simp) (by simp)

def const : SitedFieldEmbedding (k N) K := K.exists_const.choose

theorem val_const [Finite ι] (A : (k N).Sub ι) : K.HasVal (K.const A) fun _ => A := K.exists_const.choose_spec A

@[simp] theorem extend_const [Finite ι] (K' : FunctionField N' 𝓕) (j : Embeds N N') (A : (k N).Sub ι) :
    K.extend K' j (K.const A) = K'.const (j.emb A) :=
  ((K.val_extend ..).eq_iff (K'.val_const _)).2 (Eventually.mono (K.val_const A) fun _ e => by rw [e])

@[simp] theorem along_const [Functions 𝓕'] [Finite ι] (K' : FunctionField N 𝓕') (p c h) (A : (k N).Sub ι) :
    K.along K' p c h (K.const A) = K'.const A :=
  ((K.val_along ..).eq_iff (K'.val_const _)).2 ((Rational.tendsto_cocountable c).eventually (K.val_const A))

theorem along_graph [Functions 𝓕'] (K' : FunctionField N 𝓕') (p c h) {φ} (m : φ ∈ 𝓕) : K.along K' p c h (K.graph φ) = K'.graph (φ ∘ p) :=
  ((K.val_along ..).eq_iff (K'.val_graph (h φ m))).2 ((Rational.tendsto_cocountable c).eventually (K.val_graph m))

end FunctionField
end GaussianFoundations.Existence
