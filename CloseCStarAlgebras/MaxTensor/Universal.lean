module

public import CloseCStarAlgebras.Basic.Algebras

/-! # Maximal tensor products

The maximal tensor product `S ⊗ₘ C` as the closed span of elementary tensors in the direct sum over
all commuting pairs of unital representations on `ℓ²(PairIndex S C)`, an index large enough to
carry every cyclic representation of the algebraic tensor product. Its universal property for
commuting representations on every Hilbert space, functoriality, and the canonical map onto the
spatial tensor product.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

variable {ι κ μ ν : Type}

open scoped ENNReal CStarAlgebra Pointwise

private theorem op_ext {α : Type*} {T U : B α}
    (h : ∀ i j, T (delta i) j = U (delta i) j) : T = U := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  intro i
  ext1
  exact lp.ext (funext (h i))

private theorem bounded_range {α β : Type*} {U : α → B β} (h : UniformBound U) :
    BddAbove (Set.range fun i => ‖U i‖) := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, fun _ ⟨i, hi⟩ => hi ▸ hM i⟩

private def boundedFamily {α β : Type*} (U : α → B β) (h : UniformBound U) :
    lp (fun _ : α => B β) ∞ :=
  ⟨U, memℓp_infty (bounded_range h)⟩

local instance {β : Type*} [Nonempty β] : Nontrivial (L2 β) := by
  classical
  let i : β := Classical.choice inferInstance
  refine ⟨⟨delta i, 0, fun h => ?_⟩⟩
  have hi := congrArg (fun x : L2 β => x i) h
  simp [delta] at hi

private def diagonal {α β : Type*} [Nonempty β] :
    lp (fun _ : α => B β) ∞ →⋆ₐ[ℂ] B (α × β) := by
  classical
  let h (U : lp (fun _ : α => B β) ∞) : UniformBound (fun i => U i) :=
    ⟨‖U‖, lp.norm_apply_le_norm ENNReal.top_ne_zero U⟩
  let D (U : lp (fun _ : α => B β) ∞) := blockDiag (fun i => U i) (h U)
  have coeff (U : lp (fun _ : α => B β) ∞) (i j : α) (k l : β) :
      D U (delta (i,k)) (j,l) = if i = j then U i (delta k) l else 0 :=
    (exists_blockDiag (fun i => U i) (h U)).choose_spec i k j l
  have one_coeff (i j : α) (k l : β) :
      delta (i,k) (j,l) = if i = j then delta k l else 0 := by
    by_cases hij : i = j
    · subst j
      by_cases hkl : k = l
      · subst l
        simp [delta]
      · simp [delta, Ne.symm hkl, Prod.mk.injEq]
    · simp [delta, hij, Ne.symm hij, Prod.mk.injEq]
  refine { toFun := D
           map_one' := ?_
           map_mul' := ?_
           map_zero' := ?_
           map_add' := ?_
           commutes' := ?_
           map_star' := ?_ }
  · apply op_ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    change D 1 (delta (i,k)) (j,l) = delta (i,k) (j,l)
    rw [coeff]
    exact (one_coeff i j k l).symm
  · intro U V
    exact (blockDiag_mul _ _ (h U) (h V) (h (U * V))).symm
  · apply op_ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    rw [coeff]
    split <;> rfl
  · intro U V
    apply op_ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    change D (U + V) (delta (i,k)) (j,l) = D U (delta (i,k)) (j,l) + D V (delta (i,k)) (j,l)
    rw [coeff, coeff, coeff]
    split <;> simp
  · intro z
    apply op_ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    rw [coeff, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change (if i = j then z * delta k l else 0) = z * delta (i,k) (j,l)
    rw [one_coeff]
    split <;> simp
  · intro U
    exact (blockDiag_star _ (h U) (h (star U))).symm

private theorem diagonal_norm {α β : Type*} [Nonempty β] (U : lp (fun _ : α => B β) ∞) :
    ‖diagonal U‖ = ‖U‖ :=
  norm_blockDiag (fun i => U i) ⟨‖U‖, lp.norm_apply_le_norm ENNReal.top_ne_zero U⟩

private theorem diagonal_isometry {α β : Type*} [Nonempty β] :
    Isometry (diagonal (α := α) (β := β)) :=
  AddMonoidHomClass.isometry_of_norm (diagonal (α := α) (β := β))
    diagonal_norm

private def diagonalEval {α β : Type*} [Nonempty β] (i : α) : lp (fun _ : α => B β) ∞ →⋆ₐ[ℂ] B β where
  toFun U := U i
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

private theorem cstarGen_le {α : Type*} {X : Set (B α)} {A : StarSubalgebra ℂ (B α)}
    (hA : IsClosed (A : Set (B α))) (hX : X ⊆ A) : (cstarGen X).alg ≤ A :=
  StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le hX) hA

private theorem cstarGen_mem {α : Type*} {X : Set (B α)} {x : B α} (hx : x ∈ X) :
    x ∈ (cstarGen X).set :=
  subset_closure (StarAlgebra.subset_adjoin ℂ X hx)

private def genInclusion {α : Type*} (X : Set (B α)) :
    StarAlgebra.adjoin ℂ X →⋆ₐ[ℂ] (cstarGen X).Elem :=
  StarSubalgebra.inclusion (fun _ hx => subset_closure hx)

private theorem genInclusion_dense {α : Type*} (X : Set (B α)) :
    DenseRange (genInclusion X) := by
  intro x
  rw [closure_subtype]
  change x.val ∈ closure (Subtype.val '' Set.range (genInclusion X))
  convert (show x.val ∈ closure (StarAlgebra.adjoin ℂ X : Set (B α)) from x.property) using 2
  exact Set.ext fun z => ⟨by rintro ⟨y, ⟨a, rfl⟩, rfl⟩; exact a.property,
    fun hz => ⟨genInclusion X ⟨z,hz⟩, ⟨_, rfl⟩, rfl⟩⟩

private theorem cstarGen_relative {α : Type*} {X : Set (B α)}
    (D : StarSubalgebra ℂ (cstarGen X).Elem) (hD : IsClosed (D : Set (cstarGen X).Elem))
    (h : ∀ x (hx : x ∈ X), (⟨x,cstarGen_mem hx⟩ : (cstarGen X).Elem) ∈ D) :
    ∀ x, x ∈ D := by
  have hle : StarAlgebra.adjoin ℂ X ≤ D.map ((cstarGen X).alg.subtype) :=
    StarAlgebra.adjoin_le (fun x hx => ⟨_, h x hx, rfl⟩)
  intro x
  refine (genInclusion_dense X).induction_on x hD ?_
  intro y
  obtain ⟨z,hz,he⟩ := hle y.property
  exact (show z = genInclusion X y from Subtype.ext he) ▸ hz

private theorem cstarGen_hom_ext {α : Type*} {A : Type*} [CStarAlgebra A]
    {X : Set (B α)} {f g : (cstarGen X).Elem →⋆ₐ[ℂ] A}
    (h : ∀ x (hx : x ∈ X), f ⟨x,cstarGen_mem hx⟩ = g ⟨x,cstarGen_mem hx⟩) : f = g :=
  DFunLike.ext f g (cstarGen_relative (f.equalizer g)
    (isClosed_eq (map_continuous f) (map_continuous g)) h)

/-- The index of the Hilbert space of each commuting pair: `ℕ` times dense subsets of the two
factors, countable when the factors are separable. Every cyclic representation of the algebraic
tensor product embeds in `ℓ²(PairIndex S C)`. -/
def PairIndex (S : Alg ι) (C : Alg κ) : Type :=
  ℕ × (↥(denseSet S.Elem) × ↥(denseSet C.Elem))
where
  denseSet (A : Type) [TopologicalSpace A] : Set A := by
    classical
    exact if h : TopologicalSpace.SeparableSpace A then
      (TopologicalSpace.exists_countable_dense A).choose else Set.univ

private theorem pairIndex_dense (A : Type) [TopologicalSpace A] :
    Dense (PairIndex.denseSet A) := by
  classical
  by_cases h : TopologicalSpace.SeparableSpace A
  · simpa only [PairIndex.denseSet, dif_pos h] using
      (TopologicalSpace.exists_countable_dense A).choose_spec.2
  · simp [PairIndex.denseSet, h, dense_univ]

private theorem pairIndex_countable (A : Type) [TopologicalSpace A]
    [TopologicalSpace.SeparableSpace A] : Countable (PairIndex.denseSet A) := by
  classical
  simpa only [PairIndex.denseSet, dif_pos (inferInstance : TopologicalSpace.SeparableSpace A)] using
    (TopologicalSpace.exists_countable_dense A).choose_spec.1.to_subtype

instance (S : Alg ι) (C : Alg κ) : Nonempty (PairIndex S C) := by
  letI : Nonempty S.Elem := ⟨1⟩
  letI : Nonempty C.Elem := ⟨1⟩
  obtain ⟨a, ha⟩ := (pairIndex_dense S.Elem).nonempty
  obtain ⟨b, hb⟩ := (pairIndex_dense C.Elem).nonempty
  exact ⟨(0, ⟨a, ha⟩, ⟨b, hb⟩)⟩

instance (S : Alg ι) (C : Alg κ) [TopologicalSpace.SeparableSpace S.Elem]
    [TopologicalSpace.SeparableSpace C.Elem] : Countable (PairIndex S C) := by
  letI := pairIndex_countable S.Elem
  letI := pairIndex_countable C.Elem
  unfold PairIndex
  infer_instance

private instance (S : Alg ι) (C : Alg κ) : Infinite (PairIndex S C) := by
  obtain ⟨j⟩ : Nonempty (PairIndex S C) := inferInstance
  exact Infinite.of_injective (fun n : ℕ => ((n, j.2) : PairIndex S C))
    (fun _ _ h => congrArg Prod.fst h)

structure Pairs (S : Alg ι) (C : Alg κ) where
  first : S.Elem →⋆ₐ[ℂ] B (PairIndex S C)
  second : C.Elem →⋆ₐ[ℂ] B (PairIndex S C)
  commute : ∀ a b, Commute (first a) (second b)
abbrev MaxIndex (S : Alg ι) (C : Alg κ) := Pairs S C × PairIndex S C
theorem pair_bounded {S : Alg ι} {C : Alg κ} (a : S.Elem) (b : C.Elem) :
    UniformBound (fun p : Pairs S C => p.first a * p.second b) := by
  refine ⟨‖a‖ * ‖b‖, fun p => (norm_mul_le _ _).trans ?_⟩
  exact mul_le_mul (NonUnitalStarAlgHom.norm_apply_le p.first a)
    (NonUnitalStarAlgHom.norm_apply_le p.second b) (norm_nonneg _) (norm_nonneg _)
def maxOp {S : Alg ι} {C : Alg κ} (a : S.Elem) (b : C.Elem) :
    B (MaxIndex S C) := blockDiag _ (pair_bounded a b)
def maxTensor (S : Alg ι) (C : Alg κ) := cstarGen {x | ∃ a b, x = maxOp (S := S) (C := C) a b}
scoped infixr:70 " ⊗ₘ " => maxTensor
theorem maxOp_mem {S : Alg ι} {C : Alg κ} (a : S.Elem) (b : C.Elem) :
    maxOp a b ∈ (S ⊗ₘ C).set :=
  cstarGen_mem ⟨a, b, rfl⟩
def maxElem {S : Alg ι} {C : Alg κ} (a : S.Elem) (b : C.Elem) : (S ⊗ₘ C).Elem :=
  ⟨maxOp a b, maxOp_mem a b⟩
private def maxGenerators (S : Alg ι) (C : Alg κ) : Set (B (MaxIndex S C)) :=
  {x | ∃ a b, x = maxOp (S := S) (C := C) a b}

set_option maxHeartbeats 1600000 in
private theorem exists_universalFamily (S : Alg ι) (C : Alg κ) :
    ∃ F : (S ⊗ₘ C).Elem →⋆ₐ[ℂ] lp (fun _ : Pairs S C => B (PairIndex S C)) ∞,
      ∀ x, diagonal (F x) = x.val := by
  classical
  let d : lp (fun _ : Pairs S C => B (PairIndex S C)) ∞ →⋆ₐ[ℂ] B (MaxIndex S C) :=
    diagonal (α := Pairs S C) (β := PairIndex S C)
  have hi : Isometry d := diagonal_isometry
  let R : StarSubalgebra ℂ (B (MaxIndex S C)) :=
    StarAlgHom.range (A := lp (fun _ : Pairs S C => B (PairIndex S C)) ∞) d
  have hc : IsClosed (R : Set (B (MaxIndex S C))) := by
    change IsClosed (Set.range d)
    exact hi.isClosedEmbedding.isClosed_range
  have hl : (S ⊗ₘ C).alg ≤ R := cstarGen_le (X := maxGenerators S C) (A := R) hc (by
    intro x hx
    rcases hx with ⟨a,b,rfl⟩
    change ∃ U, d U = maxOp a b
    exact ⟨boundedFamily _ (pair_bounded a b), rfl⟩)
  have hex (x : (S ⊗ₘ C).Elem) : ∃ U, d U = x.val := hl x.property
  let F (x : (S ⊗ₘ C).Elem) := (hex x).choose
  have hF (x : (S ⊗ₘ C).Elem) : d (F x) = x.val := (hex x).choose_spec
  refine ⟨{ toFun := F
            map_one' := hi.injective (by rw [hF, map_one]; rfl)
            map_zero' := hi.injective (by rw [hF, map_zero]; rfl)
            map_mul' := fun x y => hi.injective (by rw [hF, map_mul, hF, hF]; rfl)
            map_add' := fun x y => hi.injective (by rw [hF, map_add, hF, hF]; rfl)
            map_star' := fun x => hi.injective (by rw [hF, map_star, hF]; rfl)
            commutes' := fun z => hi.injective (by
              rw [hF]
              exact (d.commutes z).symm) }, hF⟩

private def universalFamily (S : Alg ι) (C : Alg κ) :=
  (exists_universalFamily S C).choose

private theorem universalFamily_generator {S : Alg ι} {C : Alg κ} (a : S.Elem) (b : C.Elem) :
    universalFamily S C (maxElem a b) =
      boundedFamily (fun p : Pairs S C => p.first a * p.second b) (pair_bounded a b) := by
  have hi : Isometry (diagonal (α := Pairs S C) (β := PairIndex S C)) := diagonal_isometry
  apply hi.injective
  exact (exists_universalFamily S C).choose_spec (maxElem a b)

private def constantFamily {α β : Type*} [Nonempty β] :
    B β →⋆ₐ[ℂ] lp (fun _ : α => B β) ∞ where
  toFun T := boundedFamily (fun _ => T) ⟨‖T‖, fun _ => le_rfl⟩
  map_zero' := lp.ext rfl
  map_one' := lp.ext rfl
  map_add' _ _ := lp.ext rfl
  map_mul' _ _ := lp.ext rfl
  commutes' _ := lp.ext rfl
  map_star' _ := lp.ext rfl

private theorem max_hom_ext {S : Alg ι} {C : Alg κ} {A : Type*} [CStarAlgebra A]
    {f g : (S ⊗ₘ C).Elem →⋆ₐ[ℂ] A}
    (h : ∀ a b, f (maxElem a b) = g (maxElem a b)) : f = g :=
  cstarGen_hom_ext (X := maxGenerators S C) (by
    intro x hx; rcases hx with ⟨a,b,he⟩; subst x; exact h a b)

private theorem B_subsingleton {α : Type*} [IsEmpty α] : Subsingleton (B α) := by
  letI : Subsingleton (L2 α) := ⟨fun x y => lp.ext (funext fun i => isEmptyElim i)⟩
  infer_instance

private theorem max_universal_of_embedding {S : Alg ι} {C : Alg κ}
    (embedding : μ ↪ PairIndex S C)
    (π : S.Elem →⋆ₐ[ℂ] B μ) (σ : C.Elem →⋆ₐ[ℂ] B μ)
    (h : ∀ a b, Commute (π a) (σ b)) :
    ∃! f : (S ⊗ₘ C).Elem →⋆ₐ[ℂ] B μ, ∀ a b, f (maxElem a b) = π a * σ b := by
  classical
  suffices hex : ∃ f : (S ⊗ₘ C).Elem →⋆ₐ[ℂ] B μ,
      ∀ a b, f (maxElem a b) = π a * σ b by
    obtain ⟨f,hf⟩ := hex
    exact ⟨f,hf,fun g hg => max_hom_ext fun a b => (hg a b).trans (hf a b).symm⟩
  cases isEmpty_or_nonempty μ with
  | inl hm =>
    letI := hm
    letI := B_subsingleton (α := μ)
    refine ⟨{ toFun := fun _ => 0
              map_one' := Subsingleton.elim _ _
              map_mul' := fun _ _ => Subsingleton.elim _ _
              map_zero' := rfl
              map_add' := fun _ _ => Subsingleton.elim _ _
              commutes' := fun _ => Subsingleton.elim _ _
              map_star' := fun _ => Subsingleton.elim _ _ }, fun _ _ => Subsingleton.elim _ _⟩
  | inr hm =>
    letI := hm
    let I := PairIndex S C
    have hI : Cardinal.mk I * Cardinal.mk μ = Cardinal.mk I :=
      (Cardinal.mul_eq_max_of_aleph0_le_left (Cardinal.aleph0_le_mk I)
        (Cardinal.mk_ne_zero μ)).trans
        (max_eq_left (Cardinal.mk_le_of_injective embedding.injective))
    have hcard : Cardinal.mk (I × μ) = Cardinal.mk I := by
      simpa only [Cardinal.mk_prod, Cardinal.lift_id] using hI
    let e : I × μ ≃ I := (Cardinal.eq.mp hcard).some
    let i₀ : I := Classical.choice inferInstance
    let A : B μ →⋆ₐ[ℂ] B I :=
      (conjEquiv e).toStarAlgHom.comp ((diagonal (α := I) (β := μ)).comp constantFamily)
    have hA : Function.Injective A :=
      (conjEquiv e).injective.comp (diagonal_isometry.injective.comp
        (fun X Y h => congrArg (fun u : lp (fun _ : I => B μ) ∞ => u i₀) h))
    let p : Pairs S C := ⟨A.comp π, A.comp σ, fun a b => (h a b).map A⟩
    let f := (diagonalEval (β := I) p).comp (universalFamily S C)
    have hf (a : S.Elem) (b : C.Elem) : f (maxElem a b) = A (π a * σ b) := by
      change universalFamily S C (maxElem a b) p = _
      rw [universalFamily_generator]
      exact (map_mul A _ _).symm
    have hr : ∀ x, f x ∈ A.range := by
      have hc : IsClosed (A.range : Set (B I)) :=
        (NonUnitalStarAlgHom.isometry A hA).isClosedEmbedding.isClosed_range
      exact cstarGen_relative (A.range.comap f) (hc.preimage (map_continuous f))
        (by rintro _ ⟨a,b,rfl⟩; exact ⟨_, hf a b |>.symm⟩)
    refine ⟨(StarAlgEquiv.ofInjective A hA).symm.toStarAlgHom.comp
      (f.codRestrict A.range hr), fun a b => ?_⟩
    let E := StarAlgEquiv.ofInjective A hA
    apply E.injective
    change E (E.symm ⟨f (maxElem a b), hr _⟩) = E (π a * σ b)
    rw [E.apply_symm_apply]
    exact Subtype.ext (hf a b)

private theorem mapsTo_closedSpan {X : Set (L2 μ)} (T : B μ)
    (h : Set.MapsTo T X X) :
    Set.MapsTo T (Submodule.span ℂ X).topologicalClosure
      (Submodule.span ℂ X).topologicalClosure := by
  apply Set.MapsTo.closure _ T.continuous
  change Submodule.span ℂ X ≤ (Submodule.span ℂ X).comap T.toLinearMap
  exact Submodule.span_le.mpr fun x hx => Submodule.subset_span (h hx)

private def restrictRepresentation {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
    (H : Submodule ℂ (L2 μ)) [CompleteSpace H] (ρ : A →⋆ₐ[ℂ] B μ)
    (hρ : ∀ a, Set.MapsTo (ρ a) H H) : A →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun a := (ρ a).restrict (hρ a)
  map_one' := by
    ext1 x
    apply Subtype.ext
    change ρ 1 (x : L2 μ) = x
    rw [map_one]
    rfl
  map_mul' a b := by
    ext1 x
    apply Subtype.ext
    change ρ (a * b) (x : L2 μ) = ρ a (ρ b (x : L2 μ))
    rw [map_mul]
    rfl
  map_zero' := by
    ext1 x
    apply Subtype.ext
    change ρ 0 (x : L2 μ) = 0
    rw [map_zero]
    rfl
  map_add' a b := by
    ext1 x
    apply Subtype.ext
    change ρ (a + b) (x : L2 μ) = ρ a x + ρ b x
    rw [map_add]
    rfl
  commutes' z := by
    ext1 x
    apply Subtype.ext
    change ρ (algebraMap ℂ A z) (x : L2 μ) = z • (x : L2 μ)
    have he : ρ (algebraMap ℂ A z) = algebraMap ℂ (B μ) z := ρ.commutes z
    rw [he, Algebra.algebraMap_eq_smul_one]
    rfl
  map_star' a := by
    ext1 x
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (y : L2 μ) (ρ (star a) x) = inner ℂ (ρ a y) (x : L2 μ)
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- The closed orbit span of a vector supports a tensor representation indexed by `PairIndex S C`. -/
private theorem exists_cyclicRepresentation {S : Alg ι} {C : Alg κ}
    (π : S.Elem →⋆ₐ[ℂ] B μ) (σ : C.Elem →⋆ₐ[ℂ] B μ)
    (h : ∀ a b, Commute (π a) (σ b)) (v : L2 μ) :
    ∃ (J : Type) (e : L2 J →ₗᵢ[ℂ] L2 μ) (u : L2 J)
      (f : (S ⊗ₘ C).Elem →⋆ₐ[ℂ] B J), e u = v ∧
        ∀ a b x, e (f (maxElem a b) x) = (π a * σ b) (e x) := by
  classical
  let orbit (p : S.Elem × C.Elem) := (π p.1 * σ p.2) v
  let X := Set.range orbit
  let H := (Submodule.span ℂ X).topologicalClosure
  have hv : v ∈ H := Submodule.le_topologicalClosure _ (Submodule.subset_span (s := X)
    ⟨(1, 1), by simp [orbit]⟩)
  have hπ (a : S.Elem) : Set.MapsTo (π a) H H := by
    apply mapsTo_closedSpan
    rintro _ ⟨⟨a', b⟩, rfl⟩
    exact ⟨(a * a', b), by simp only [orbit, map_mul]; rfl⟩
  have hσ (b : C.Elem) : Set.MapsTo (σ b) H H := by
    apply mapsTo_closedSpan
    rintro _ ⟨⟨a, b'⟩, rfl⟩
    refine ⟨(a, b * b'), ?_⟩
    change (π a * σ (b * b')) v = (σ b * (π a * σ b')) v
    rw [map_mul, ← mul_assoc, ← mul_assoc, (h a b).eq]
  let : CompleteSpace H := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨J, basis, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  have hπc : Continuous π := map_continuous π
  have hσc : Continuous σ := map_continuous σ
  have horbit : Continuous orbit :=
    ((hπc.comp continuous_fst).mul (hσc.comp continuous_snd)).clm_apply
      continuous_const
  let A := ↥(PairIndex.denseSet S.Elem) × ↥(PairIndex.denseSet C.Elem)
  let incl : A → S.Elem × C.Elem := Prod.map Subtype.val Subtype.val
  have hd : DenseRange incl := (pairIndex_dense S.Elem).denseRange_val.prodMap
    (pairIndex_dense C.Elem).denseRange_val
  let coords (p : A) : L2 J :=
    basis.repr ⟨orbit (incl p), Submodule.le_topologicalClosure _
      (Submodule.subset_span (Set.mem_range_self (incl p)))⟩
  have hits (j : J) : ∃ p, coords p j ≠ 0 := by
    by_contra! hj
    let L : L2 μ →L[ℂ] ℂ := innerSL ℂ (basis j : L2 μ)
    have hzero (p : S.Elem × C.Elem) : L (orbit p) = 0 :=
      hd.induction_on p (isClosed_eq (L.continuous.comp horbit) continuous_const)
        (fun q => (basis.repr_apply_apply _ _).symm.trans (hj q))
    have hle : H ≤ L.ker :=
      Submodule.topologicalClosure_minimal _
        (Submodule.span_le.mpr (by rintro _ ⟨p, rfl⟩; exact hzero p)) L.isClosed_ker
    have hz : basis.repr (basis j) j = 0 :=
      (basis.repr_apply_apply _ _).trans (hle (basis j).property)
    simpa [basis.repr_self] using hz
  let F (p : A) := {j : J // coords p j ≠ 0}
  have hs (p : A) : Countable (F p) := by
    have hsum := (coords p).property.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    have hsupport : Function.support (fun j => ‖coords p j‖ ^ (2 : ℝ≥0∞).toReal) =
        Function.support (fun j => coords p j) := by
      ext j
      simp [Real.rpow_eq_zero_iff_of_nonneg, norm_nonneg]
    exact (hsupport ▸ hsum.countable_support).to_subtype
  let encode (p : A) : F p ↪ ℕ :=
    letI := hs p
    ⟨(exists_injective_nat (F p)).choose, (exists_injective_nat (F p)).choose_spec⟩
  let pick : J ↪ (Σ p, F p) :=
    ⟨fun j => ⟨(hits j).choose, j, (hits j).choose_spec⟩,
      fun _ _ he => congrArg (fun t : Σ p, F p => t.2.val) he⟩
  let pack : (Σ p, F p) ↪ (Σ _ : A, ℕ) :=
    (Function.Embedding.refl A).sigmaMap encode
  let reindex := (Equiv.sigmaEquivProd A ℕ).trans (Equiv.prodComm A ℕ)
  let embedding : J ↪ PairIndex S C := (pick.trans pack).trans reindex.toEmbedding
  let p := restrictRepresentation H π hπ
  let q := restrictRepresentation H σ hσ
  have hpq (a : S.Elem) (b : C.Elem) : Commute (p a) (q b) := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun T : B μ => T (x : L2 μ)) (h a b).eq
  let E := basis.repr.conjStarAlgEquiv.toStarAlgHom
  obtain ⟨f, hf, _⟩ := max_universal_of_embedding embedding (E.comp p) (E.comp q)
      (fun a b => (hpq a b).map E)
  let e := H.subtypeₗᵢ.comp basis.repr.symm.toLinearIsometry
  refine ⟨J, e, basis.repr ⟨v, hv⟩, f, ?_, fun a b x => ?_⟩
  · change (basis.repr.symm (basis.repr ⟨v, hv⟩) : H).val = v
    rw [basis.repr.symm_apply_apply]
  · rw [hf]
    change (basis.repr.symm ((E (p a) * E (q b)) x) : H).val = _
    rw [← map_mul E]
    change (basis.repr.symm (basis.repr ((p a * q b) (basis.repr.symm x))) : H).val = _
    rw [basis.repr.symm_apply_apply]
    rfl


private theorem blockDiag_congr_family {P I : Type} {U V : P → B I}
    (hU : UniformBound U) (hV : UniformBound V) (h : U = V) :
    blockDiag U hU = blockDiag V hV := by
  subst V
  rfl

private theorem maxElem_mul_maxElem {S : Alg ι} {C : Alg κ}
    (a a' : S.Elem) (b b' : C.Elem) :
    maxElem a b * maxElem a' b' = maxElem (a * a') (b * b') := by
  let U (p : Pairs S C) := p.first a * p.second b
  let V (p : Pairs S C) := p.first a' * p.second b'
  have he : (fun p => U p * V p) =
      fun p => p.first (a * a') * p.second (b * b') := by
    funext p
    simp only [U, V, map_mul]
    exact (p.commute a' b).symm.mul_mul_mul_comm _ _
  have hb : UniformBound (fun p => U p * V p) := he ▸ pair_bounded (a * a') (b * b')
  apply Subtype.ext
  change blockDiag U (pair_bounded a b) * blockDiag V (pair_bounded a' b') = _
  rw [blockDiag_mul _ _ _ _ hb]
  exact blockDiag_congr_family hb (pair_bounded (a * a') (b * b')) he

private theorem maxElem_one_one (S : Alg ι) (C : Alg κ) :
    maxElem (1 : S.Elem) (1 : C.Elem) = 1 := by
  let T := maxOp (1 : S.Elem) (1 : C.Elem)
  let U (p : Pairs S C) : unitary (B (PairIndex S C)) := ⟨p.first 1 * p.second 1, by
    rw [map_one, map_one, mul_one]
    exact (1 : unitary (B (PairIndex S C))).property⟩
  have hU : T ∈ unitary (B (MaxIndex S C)) :=
    blockDiag_unitary U (pair_bounded (1 : S.Elem) (1 : C.Elem))
  have hmul : T * T = T := by
    exact congrArg Subtype.val (by
      simpa only [one_mul] using
        maxElem_mul_maxElem (1 : S.Elem) (1 : S.Elem) (1 : C.Elem) (1 : C.Elem))
  apply Subtype.ext
  change T = 1
  calc
    T = (star T * T) * T := by rw [hU.1, one_mul]
    _ = 1 := by rw [mul_assoc, hmul, hU.1]

private theorem star_maxElem {S : Alg ι} {C : Alg κ} (a : S.Elem) (b : C.Elem) :
    star (maxElem a b) = maxElem (star a) (star b) := by
  let U (p : Pairs S C) := p.first a * p.second b
  have he : (fun p => star (U p)) =
      fun p => p.first (star a) * p.second (star b) := by
    funext p
    simp only [U, star_mul, map_star]
    simpa only [map_star] using (p.commute (star a) (star b)).symm.eq
  have hb : UniformBound (fun p => star (U p)) := he ▸ pair_bounded (star a) (star b)
  apply Subtype.ext
  change star (blockDiag U (pair_bounded a b)) = _
  rw [blockDiag_star _ _ hb]
  exact blockDiag_congr_family hb (pair_bounded (star a) (star b)) he

private theorem all_mem_of_closed_contains_maxElem {S : Alg ι} {C : Alg κ}
    (D : StarSubalgebra ℂ (S ⊗ₘ C).Elem) (hD : IsClosed (D : Set (S ⊗ₘ C).Elem))
    (h : ∀ a b, maxElem a b ∈ D) : ∀ x, x ∈ D := by
  let E := D.map (S ⊗ₘ C).alg.subtype
  have hE : IsClosed (E : Set (B (MaxIndex S C))) :=
    (S ⊗ₘ C).closed.isClosedMap_subtype_val _ hD
  have hle : (S ⊗ₘ C).alg ≤ E := StarSubalgebra.topologicalClosure_minimal
    (StarAlgebra.adjoin_le (by rintro _ ⟨a, b, rfl⟩; exact ⟨maxElem a b, h a b, rfl⟩)) hE
  intro x
  obtain ⟨y, hy, he⟩ := hle x.property
  exact (Subtype.ext he : y = x) ▸ hy

private def representationGenerators {S : Alg ι} {C : Alg κ}
    (π : S.Elem →⋆ₐ[ℂ] B μ) (σ : C.Elem →⋆ₐ[ℂ] B μ) :
    Set ((S ⊗ₘ C).Elem × B μ) :=
  {x | ∃ a b, x = (maxElem a b, π a * σ b)}

/-- The algebraic graph consists of the linear span of the elementary pairs. -/
private theorem adjoin_representationGenerators {S : Alg ι} {C : Alg κ}
    (π : S.Elem →⋆ₐ[ℂ] B μ) (σ : C.Elem →⋆ₐ[ℂ] B μ)
    (h : ∀ a b, Commute (π a) (σ b)) :
    (StarAlgebra.adjoin ℂ (representationGenerators π σ)).toSubalgebra.toSubmodule =
      Submodule.span ℂ (representationGenerators π σ) := by
  let X := representationGenerators π σ
  let M : Submonoid ((S ⊗ₘ C).Elem × B μ) :=
    { carrier := X
      one_mem' := ⟨1, 1, by
        change (1, 1) = (maxElem (1 : S.Elem) (1 : C.Elem), π 1 * σ 1)
        rw [maxElem_one_one, map_one, map_one, mul_one]⟩
      mul_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩
        refine ⟨a * a', b * b', Prod.ext (maxElem_mul_maxElem a a' b b') ?_⟩
        change (π a * σ b) * (π a' * σ b') = π (a * a') * σ (b * b')
        simp only [map_mul]
        exact (h a' b).symm.mul_mul_mul_comm _ _ }
  have hM : Submonoid.closure (X ∪ star X) = M := by
    apply le_antisymm
    · apply Submonoid.closure_le.mpr
      intro x hx
      change x ∈ X
      rcases hx with hx | hx
      · exact hx
      · rw [← Set.image_star] at hx
        rcases hx with ⟨_, ⟨a, b, rfl⟩, rfl⟩
        refine ⟨star a, star b, Prod.ext (star_maxElem a b) ?_⟩
        change star (π a * σ b) = π (star a) * σ (star b)
        simp only [star_mul, map_star]
        simpa only [map_star] using (h (star a) (star b)).symm.eq
    · intro x hx
      exact Submonoid.subset_closure (Or.inl (show x ∈ X from hx))
  rw [StarAlgebra.adjoin_eq_span, hM]
  rfl

private theorem norm_snd_le_fst {S : Alg ι} {C : Alg κ}
    (π : S.Elem →⋆ₐ[ℂ] B μ) (σ : C.Elem →⋆ₐ[ℂ] B μ)
    (h : ∀ a b, Commute (π a) (σ b))
    {x : (S ⊗ₘ C).Elem × B μ} (hx : x ∈ Submodule.span ℂ (representationGenerators π σ)) :
    ‖x.2‖ ≤ ‖x.1‖ := by
  apply x.2.opNorm_le_bound (norm_nonneg _)
  intro v
  obtain ⟨J, e, u, f, hu, hgen⟩ := exists_cyclicRepresentation π σ h v
  have hintertwine : e (f x.1 u) = x.2 (e u) := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, b, rfl⟩ := hy
      exact hgen a b u
    | zero => simp
    | add y z _ _ hy hz =>
      change e (f (y.1 + z.1) u) = (y.2 + z.2) (e u)
      simp only [map_add, add_apply, hy, hz]
    | smul c y _ hy =>
      change e (f (c • y.1) u) = (c • y.2) (e u)
      simp only [map_smul, smul_apply, hy]
  rw [← hu, ← hintertwine, e.norm_map, e.norm_map]
  exact ((f x.1).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le f _) (norm_nonneg _))

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The universal property of the maximal tensor product: commuting unital representations of `S`
and `C` on any `ℓ²(μ)` extend uniquely to `S ⊗ₘ C`. -/
theorem max_universal {S : Alg ι} {C : Alg κ}
    {μ : Type} (π : S.Elem →⋆ₐ[ℂ] B μ) (σ : C.Elem →⋆ₐ[ℂ] B μ)
    (h : ∀ a b, Commute (π a) (σ b)) :
    ∃! f : (S ⊗ₘ C).Elem →⋆ₐ[ℂ] B μ, ∀ a b, f (maxElem a b) = π a * σ b := by
  let X := representationGenerators π σ
  let G₀ := StarAlgebra.adjoin ℂ X
  -- The first projection of the closed graph is an isometry onto the maximal product.
  let G := G₀.topologicalClosure
  let : CompleteSpace G := G₀.isClosed_topologicalClosure.completeSpace_coe
  have hbound : ∀ x : G, ‖x.val.2‖ ≤ ‖x.val.1‖ := by
    intro x
    have hc : IsClosed {y : (S ⊗ₘ C).Elem × B μ | ‖y.2‖ ≤ ‖y.1‖} :=
      isClosed_le (continuous_norm.comp continuous_snd) (continuous_norm.comp continuous_fst)
    exact hc.closure_subset_iff.mpr (by
      intro y hy
      apply norm_snd_le_fst π σ h
      rw [← adjoin_representationGenerators π σ h]
      exact hy) x.property

  let left := (StarAlgHom.fst ℂ (S ⊗ₘ C).Elem (B μ)).comp G.subtype
  let right := (StarAlgHom.snd ℂ (S ⊗ₘ C).Elem (B μ)).comp G.subtype
  have hleft : Isometry left := AddMonoidHomClass.isometry_of_norm left fun x => by
    change ‖x.val.1‖ = ‖x.val‖
    rw [Prod.norm_def, max_eq_left (hbound x)]
  have hgen (a : S.Elem) (b : C.Elem) : (maxElem a b, π a * σ b) ∈ G :=
    G₀.le_topologicalClosure (StarAlgebra.subset_adjoin ℂ X ⟨a, b, rfl⟩)
  have hsurj : Function.Surjective left :=
    all_mem_of_closed_contains_maxElem left.range hleft.isClosedEmbedding.isClosed_range
      (fun a b => ⟨⟨_, hgen a b⟩, rfl⟩)
  let equiv : G ≃⋆ₐ[ℂ] (S ⊗ₘ C).Elem :=
    StarAlgEquiv.ofBijective (R := ℂ) (A := ↥G) (B := (S ⊗ₘ C).Elem)
      left ⟨hleft.injective, hsurj⟩
  let f := right.comp equiv.symm.toStarAlgHom
  refine ⟨f, ?_, fun g hg => ?_⟩
  · intro a b
    let y : G := ⟨_, hgen a b⟩
    have hey : equiv y = maxElem a b := by
      change left y = maxElem a b
      rfl
    change right (equiv.symm (maxElem a b)) = _
    rw [← hey, equiv.symm_apply_apply]
    rfl
  · let gLeft := g.comp (StarAlgHom.fst ℂ (S ⊗ₘ C).Elem (B μ))
    let projRight := StarAlgHom.snd ℂ (S ⊗ₘ C).Elem (B μ)
    let D := gLeft.equalizer projRight
    have hD : IsClosed (D : Set ((S ⊗ₘ C).Elem × B μ)) :=
      isClosed_eq (map_continuous gLeft) (map_continuous projRight)
    have hspan : Submodule.span ℂ X ≤ D.toSubalgebra.toSubmodule :=
      Submodule.span_le.mpr (by rintro _ ⟨a, b, rfl⟩; exact hg a b)
    have hG₀ : G₀ ≤ D := by
      intro x hx
      apply hspan
      rw [← adjoin_representationGenerators π σ h]
      exact hx
    have hG : G ≤ D := StarSubalgebra.topologicalClosure_minimal hG₀ hD
    apply DFunLike.ext
    intro x
    let y := equiv.symm x
    have hy : g (left y) = right y := hG y.property
    have hl : left y = x := equiv.apply_symm_apply x
    rw [hl] at hy
    exact hy

private def familyLeg {α A : Type*} {ι κ : Type} {S : Alg ι} {C : Alg κ}
    [CStarAlgebra A] (π : α → A →⋆ₐ[ℂ] B (PairIndex S C)) :
    A →⋆ₐ[ℂ] lp (fun _ : α => B (PairIndex S C)) ∞ where
  toFun a := boundedFamily (fun p => π p a)
    ⟨‖a‖, fun p => NonUnitalStarAlgHom.norm_apply_le (π p) a⟩
  map_one' := lp.ext (funext fun p => map_one (π p))
  map_zero' := lp.ext (funext fun p => map_zero (π p))
  map_add' a b := lp.ext (funext fun p => map_add (π p) a b)
  map_mul' a b := lp.ext (funext fun p => map_mul (π p) a b)
  map_star' a := lp.ext (funext fun p => map_star (π p) a)
  commutes' z := lp.ext (funext fun p => (π p).commutes z)

private theorem maxOp_eq_legs (S : Alg ι) (C : Alg κ) (a : S.Elem) (b : C.Elem) :
    maxOp a b =
      diagonal (familyLeg (fun p : Pairs S C => p.first) a) *
      diagonal (familyLeg (fun p : Pairs S C => p.second) b) := by
  rw [← map_mul]
  rfl

theorem max_functor {S : Alg ι} {C : Alg κ} {S' : Alg μ} {C' : Alg ν}
    (f : S.Elem →⋆ₐ[ℂ] S'.Elem) (g : C.Elem →⋆ₐ[ℂ] C'.Elem) :
    ∃! h : (S ⊗ₘ C).Elem →⋆ₐ[ℂ] (S' ⊗ₘ C').Elem, ∀ a b,
      h (maxElem a b) = maxElem (f a) (g b) := by
  let π := (diagonal.comp (familyLeg (fun q : Pairs S' C' => q.first))).comp f
  let σ := (diagonal.comp (familyLeg (fun q : Pairs S' C' => q.second))).comp g
  have hc (a : S.Elem) (b : C.Elem) : Commute (π a) (σ b) := by
    apply Commute.map _ diagonal
    apply lp.ext
    funext q
    exact q.commute (f a) (g b)
  obtain ⟨F, hgen, _⟩ := max_universal π σ hc
  have hF (a : S.Elem) (b : C.Elem) : F (maxElem a b) = maxOp (f a) (g b) :=
    (hgen a b).trans (maxOp_eq_legs S' C' (f a) (g b)).symm
  have hr : ∀ x, F x ∈ (S' ⊗ₘ C').set :=
    cstarGen_relative ((S' ⊗ₘ C').alg.comap F)
      ((S' ⊗ₘ C').closed.preimage (map_continuous F))
      (by rintro _ ⟨a,b,rfl⟩; change F (maxElem a b) ∈ (S' ⊗ₘ C').set; rw [hF]; exact maxOp_mem _ _)
  let H := F.codRestrict (S' ⊗ₘ C').alg hr
  have hH (a : S.Elem) (b : C.Elem) : H (maxElem a b) = maxElem (f a) (g b) :=
    Subtype.ext (hF a b)
  exact ⟨H,hH,fun F' hF' => max_hom_ext fun a b => (hF' a b).trans (hH a b).symm⟩
theorem spatial_generator {S : Alg ι} {C : Alg κ} (a : S.Elem) (b : C.Elem) :
    a.val ⊗ₒ b.val ∈ (S ⊗ₛ C).set :=
  cstarGen_mem ⟨a.val, a.property, b.val, b.property, rfl⟩
def spElem {S : Alg ι} {C : Alg κ} (a : S.Elem) (b : C.Elem) : (S ⊗ₛ C).Elem :=
  ⟨_, spatial_generator a b⟩
private theorem tensor_one {α β : Type*} : (1 : B α) ⊗ₒ (1 : B β) = 1 := by
  classical
  apply op_ext
  rintro ⟨i,k⟩ ⟨j,l⟩
  rw [tensor_coeff]
  change delta i j * delta k l = delta (i,k) (j,l)
  by_cases hij : j = i <;> by_cases hkl : l = k <;>
    simp [delta, lp.single_apply, Prod.mk.injEq, hij, hkl]

private def spatialLegLeft (S : Alg ι) (κ : Type) : S.Elem →⋆ₐ[ℂ] B (ι × κ) where
  toFun a := a.val ⊗ₒ 1
  map_one' := tensor_one
  map_mul' a b := by change ((a.val * b.val) ⊗ₒ 1) = _; rw [tensor_mul, mul_one]
  map_zero' := by
    apply op_ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    rw [tensor_coeff]
    change (0 : ℂ) * delta k l = 0
    exact zero_mul _
  map_add' a b := by
    apply op_ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    change (((a.val + b.val) ⊗ₒ 1) (delta (i,k))) (j,l) =
      ((a.val ⊗ₒ 1) (delta (i,k))) (j,l) + ((b.val ⊗ₒ 1) (delta (i,k))) (j,l)
    simp only [tensor_coeff, add_apply, lp.coeFn_add, Pi.add_apply, add_mul]
  map_star' a := by change (star a.val ⊗ₒ 1) = _; rw [tensor_star, star_one]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← tensor_one (α := ι) (β := κ)]
    apply op_ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    change (((z • (1 : B ι)) ⊗ₒ 1) (delta (i,k))) (j,l) =
      z * ((1 : B ι) ⊗ₒ (1 : B κ)) (delta (i,k)) (j,l)
    rw [tensor_coeff, tensor_coeff]
    change (z * delta i j) * delta k l = z * (delta i j * delta k l)
    exact mul_assoc _ _ _

private def spatialLegRight (ι : Type) (C : Alg κ) : C.Elem →⋆ₐ[ℂ] B (ι × κ) where
  toFun b := 1 ⊗ₒ b.val
  map_one' := tensor_one
  map_mul' a b := by change (1 ⊗ₒ (a.val * b.val)) = _; rw [tensor_mul, mul_one]
  map_zero' := by
    apply op_ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    rw [tensor_coeff]
    change delta i j * (0 : ℂ) = 0
    exact mul_zero _
  map_add' a b := by
    apply op_ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    change ((1 ⊗ₒ (a.val + b.val)) (delta (i,k))) (j,l) =
      ((1 ⊗ₒ a.val) (delta (i,k))) (j,l) + ((1 ⊗ₒ b.val) (delta (i,k))) (j,l)
    simp only [tensor_coeff, add_apply, lp.coeFn_add, Pi.add_apply, mul_add]
  map_star' a := by change (1 ⊗ₒ star a.val) = _; rw [tensor_star, star_one]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← tensor_one (α := ι) (β := κ)]
    apply op_ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    change ((1 ⊗ₒ (z • (1 : B κ))) (delta (i,k))) (j,l) =
      z * ((1 : B ι) ⊗ₒ (1 : B κ)) (delta (i,k)) (j,l)
    rw [tensor_coeff, tensor_coeff]
    change delta i j * (z * delta k l) = z * (delta i j * delta k l)
    ring

private theorem spatialLeg_mul (S : Alg ι) (C : Alg κ) (a : S.Elem) (b : C.Elem) :
    spatialLegLeft S κ a * spatialLegRight ι C b = a.val ⊗ₒ b.val := by
  change (a.val ⊗ₒ (1 : B κ)) * ((1 : B ι) ⊗ₒ b.val) = _
  rw [tensor_mul, mul_one, one_mul]

private theorem spatialLeg_commute (S : Alg ι) (C : Alg κ) (a : S.Elem) (b : C.Elem) :
    Commute (spatialLegLeft S κ a) (spatialLegRight ι C b) := by
  change (a.val ⊗ₒ (1 : B κ)) * ((1 : B ι) ⊗ₒ b.val) =
    ((1 : B ι) ⊗ₒ b.val) * (a.val ⊗ₒ (1 : B κ))
  rw [tensor_mul, tensor_mul, mul_one, one_mul, one_mul, mul_one]

private theorem selfAdjoint_bounded_lift {A D : Type*} [CStarAlgebra A] [CStarAlgebra D]
    [Nontrivial D] (f : A →⋆ₐ[ℂ] D) (x : A) (hx : IsSelfAdjoint x) :
    ∃ y, f y = f x ∧ ‖y‖ ≤ ‖f x‖ := by
  let r := ‖f x‖
  let clip (t : ℝ) := min r (max (-r) t)
  have hr : 0 ≤ r := norm_nonneg _
  have hc : Continuous clip := continuous_const.min (continuous_const.max continuous_id)
  refine ⟨cfc clip x, ?_, norm_cfc_le hr (fun t _ => ?_)⟩
  · rw [f.map_cfc clip x hc.continuousOn (map_continuous f) hx (hx.map f)]
    calc
      cfc clip (f x) = cfc (id : ℝ → ℝ) (f x) := by
        apply cfc_congr
        intro t ht
        have ht' := spectrum.norm_le_norm_of_mem ht
        rw [Real.norm_eq_abs, abs_le] at ht'
        change min r (max (-r) t) = t
        rw [max_eq_right ht'.1, min_eq_right ht'.2]
      _ = f x := cfc_id ℝ (f x) (hx.map f)
  · rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_min (neg_le_self hr) (le_max_left _ _), min_le_left _ _⟩

private theorem starHom_closed_range {A D : Type*} [CStarAlgebra A] [CStarAlgebra D]
    (f : A →⋆ₐ[ℂ] D) : IsClosed (Set.range f) := by
  cases subsingleton_or_nontrivial D with
  | inl h =>
    have hr : Set.range f = Set.univ := Set.eq_univ_of_forall fun y =>
      ⟨0, Subsingleton.elim _ _⟩
    rw [hr]
    exact isClosed_univ
  | inr h =>
    let F : A →L[ℂ] D := f.toAlgHom.toLinearMap.mkContinuous 1
      (fun x => by change ‖f x‖ ≤ 1 * ‖x‖; rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le f x)
    let K := F.ker
    letI : IsClosed (K : Set A) := F.isClosed_ker
    let G : A ⧸ K →L[ℂ] D := K.liftQL F le_rfl
    have hG (a : A) : G (Submodule.Quotient.mk a) = f a := rfl
    have he (x : A) : ∃ y, f y = f x ∧ ‖y‖ ≤ 2 * ‖f x‖ := by
      obtain ⟨u,hu,hun⟩ := selfAdjoint_bounded_lift f (realPart x) selfAdjoint.isSelfAdjoint
      obtain ⟨v,hv,hvn⟩ := selfAdjoint_bounded_lift f (imaginaryPart x) selfAdjoint.isSelfAdjoint
      refine ⟨u + Complex.I • v, ?_, ?_⟩
      · rw [map_add, map_smul, hu, hv, map_realPart, map_imaginaryPart,
          realPart_add_I_smul_imaginaryPart]
      · calc
          ‖u + Complex.I • v‖ ≤ ‖u‖ + ‖v‖ := by
            simpa [norm_smul, Complex.norm_I] using norm_add_le u (Complex.I • v)
          _ ≤ ‖f x‖ + ‖f x‖ := by
            refine add_le_add (hun.trans ?_) (hvn.trans ?_)
            · rw [map_realPart]
              change ‖realPart (f x)‖ ≤ ‖f x‖
              exact realPart.norm_le (f x)
            · rw [map_imaginaryPart]
              change ‖imaginaryPart (f x)‖ ≤ ‖f x‖
              exact imaginaryPart.norm_le (f x)
          _ = 2 * ‖f x‖ := by ring
    have hb : AntilipschitzWith 2 G := by
      apply AddMonoidHomClass.antilipschitz_of_bound
      intro q
      obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective K q
      obtain ⟨y,hy,hyn⟩ := he x
      have hm : (Submodule.Quotient.mk y : A ⧸ K) = Submodule.Quotient.mk x := by
        apply (Submodule.Quotient.eq K).mpr
        change f (y - x) = 0
        rw [map_sub]
        rw [hy, sub_self]
      rw [hG, ← hm]
      exact (Submodule.Quotient.norm_mk_le K y).trans hyn
    have hr : Set.range G = Set.range f := by
      ext y
      constructor
      · rintro ⟨q, rfl⟩
        obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective K q
        exact ⟨x,(hG x).symm⟩
      · rintro ⟨x,rfl⟩
        exact ⟨Submodule.Quotient.mk x,hG x⟩
    rw [← hr]
    exact hb.isClosed_range G.uniformContinuous

theorem exists_kappa (S : Alg ι) (C : Alg κ) :
    ∃ f : (S ⊗ₘ C).Elem →⋆ₐ[ℂ] (S ⊗ₛ C).Elem,
      Function.Surjective f ∧ ∀ a b, f (maxElem a b) = spElem a b := by
  let π := spatialLegLeft S κ
  let σ := spatialLegRight ι C
  obtain ⟨f,hf,_⟩ := max_universal π σ (spatialLeg_commute S C)
  have hg (a : S.Elem) (b : C.Elem) : f (maxElem a b) = a.val ⊗ₒ b.val :=
    (hf a b).trans (spatialLeg_mul S C a b)
  have hr : ∀ x, f x ∈ (S ⊗ₛ C).set :=
    cstarGen_relative ((S ⊗ₛ C).alg.comap f)
      ((S ⊗ₛ C).closed.preimage (map_continuous f))
      (by
        intro x hx
        rcases hx with ⟨a,b,rfl⟩
        change f (maxElem a b) ∈ (S ⊗ₛ C).set
        rw [hg]
        exact spatial_generator a b)
  let F := f.codRestrict (S ⊗ₛ C).alg hr
  have hF (a : S.Elem) (b : C.Elem) : F (maxElem a b) = spElem a b :=
    Subtype.ext (hg a b)
  refine ⟨F, fun y => ?_, hF⟩
  have hc : IsClosed (f.range : Set (B (ι × κ))) := starHom_closed_range f
  have hle : (S ⊗ₛ C).alg ≤ f.range := cstarGen_le hc (by
    rintro x ⟨a,ha,b,hb,rfl⟩
    exact ⟨maxElem ⟨a,ha⟩ ⟨b,hb⟩, hg ⟨a,ha⟩ ⟨b,hb⟩⟩)
  obtain ⟨x,hx⟩ := hle y.property
  exact ⟨x, Subtype.ext hx⟩
def kappa (S : Alg ι) (C : Alg κ) := (exists_kappa S C).choose
private theorem generated_span_separable {α : Type*} {X : Set (B α)}
    (hX : TopologicalSpace.IsSeparable X) :
    TopologicalSpace.SeparableSpace (cstarGen X).Elem := by
  obtain ⟨D,hDX,hDc,hD⟩ := hX.exists_countable_dense_subset
  have he : (cstarGen X).alg = (cstarGen D).alg := by
    refine le_antisymm (cstarGen_le (cstarGen D).closed ?_) (cstarGen_le (cstarGen X).closed ?_)
    · exact hD.trans (isClosed_closure.closure_subset_iff.mpr (fun x hx => cstarGen_mem hx))
    · exact fun x hx => cstarGen_mem (hDX hx)
  have hsD : TopologicalSpace.IsSeparable ((cstarGen D).set) := by
    change TopologicalSpace.IsSeparable
      (closure ((StarAlgebra.adjoin ℂ D).toSubalgebra.toSubmodule : Set (B α)))
    rw [StarAlgebra.adjoin_eq_span]
    apply TopologicalSpace.IsSeparable.closure
    apply TopologicalSpace.IsSeparable.span
    apply Set.Countable.isSeparable
    have hC : (D ∪ star D).Countable :=
      hDc.union (by simpa only [Set.image_star] using hDc.image star)
    letI : Countable (D ∪ star D : Set (B α)) := hC.to_subtype
    rw [Submonoid.closure_eq_mrange]
    exact Set.countable_range _
  have hs : TopologicalSpace.IsSeparable ((cstarGen X).set) := by
    rw [show (cstarGen X).set = (cstarGen D).set from congrArg SetLike.coe he]
    exact hsD
  exact hs.separableSpace

theorem max_separable (S : Alg ι) (C : Alg κ) [TopologicalSpace.SeparableSpace S.Elem]
    [TopologicalSpace.SeparableSpace C.Elem] : TopologicalSpace.SeparableSpace (S ⊗ₘ C).Elem := by
  apply generated_span_separable
  let f : S.Elem × C.Elem → B (MaxIndex S C) := fun p => maxOp p.1 p.2
  have hf : Continuous f := by
    simp only [f, maxOp_eq_legs]
    have h₁ := map_continuous (diagonal.comp (familyLeg (fun p : Pairs S C => p.first)))
    have h₂ := map_continuous (diagonal.comp (familyLeg (fun p : Pairs S C => p.second)))
    exact (h₁.comp continuous_fst).mul (h₂.comp continuous_snd)
  change TopologicalSpace.IsSeparable (maxGenerators S C)
  have he : maxGenerators S C = Set.range f := by
    ext x
    exact ⟨fun ⟨a,b,h⟩ => ⟨(a,b),h.symm⟩, fun ⟨⟨a,b⟩,h⟩ => ⟨a,b,h.symm⟩⟩
  rw [he]
  exact TopologicalSpace.isSeparable_range hf
theorem max_norm {S : Alg ι} {C : Alg κ} {n : ℕ} (a : Fin n → S.Elem) (b : Fin n → C.Elem) :
    ‖∑ i, maxOp (a i) (b i)‖ = ⨆ p : Pairs S C, ‖∑ i, p.first (a i) * p.second (b i)‖ := by
  let U (i : Fin n) := boundedFamily
    (fun p : Pairs S C => p.first (a i) * p.second (b i)) (pair_bounded (a i) (b i))
  have he : (∑ i, maxOp (a i) (b i)) = diagonal (∑ i, U i) := by
    rw [map_sum]
    rfl
  rw [he]
  rw [diagonal_norm]
  change (⨆ p, ‖(∑ i, U i) p‖) = _
  congr 1
  funext p
  congr 1
  exact map_sum (diagonalEval p) U Finset.univ

end CloseCStarAlgebras
