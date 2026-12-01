module

public import CloseCStarAlgebras.Basic.Algebras

/-! # Basic computations

Coefficient formulas for reindexing, conjugation and block diagonal operators, and density of
elementary tensors in spatial tensor products.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

variable {ι κ : Type*}
theorem reindex_apply (e : ι ≃ κ) (x : L2 ι) (i : ι) : reindex e x (e i) = x i :=
  (exists_reindex e).choose_spec x i
theorem conj_norm (e : ι ≃ κ) (T : B ι) : ‖conjEquiv e T‖ = ‖T‖ :=
  (NonUnitalStarAlgHom.isometry (conjEquiv e) (conjEquiv e).injective).norm_map_of_map_zero
    (map_zero _) T
open Classical in
theorem blockDiag_coeff (U : ι → B κ) (h : UniformBound U) (i j : ι) (k l : κ) :
    blockDiag U h (delta (i,k)) (j,l) = if i = j then U i (delta k) l else 0 :=
  (exists_blockDiag U h).choose_spec i k j l

private theorem tensorSet_mul {s : Set (B ι)} {t : Set (B κ)}
    (hs : ∀ ⦃a b⦄, a ∈ s → b ∈ s → a * b ∈ s)
    (ht : ∀ ⦃a b⦄, a ∈ t → b ∈ t → a * b ∈ t)
    {x y : B (ι × κ)} (hx : x ∈ tensors s t) (hy : y ∈ tensors s t) :
    x * y ∈ tensors s t := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  obtain ⟨c, hc, d, hd, rfl⟩ := hy
  exact ⟨a * c, hs ha hc, b * d, ht hb hd, tensor_mul a c b d⟩

private theorem tensorSet_star {s : Set (B ι)} {t : Set (B κ)}
    (hs : ∀ ⦃a⦄, a ∈ s → star a ∈ s) (ht : ∀ ⦃a⦄, a ∈ t → star a ∈ t)
    {x : B (ι × κ)} (hx : x ∈ tensors s t) : star x ∈ tensors s t := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  exact ⟨star a, hs ha, star b, ht hb, tensor_star a b⟩

private theorem tensor_one : (1 : B ι) ⊗ₒ (1 : B κ) = 1 := by
  classical
  let : DecidableEq (ι × κ) := Classical.decEq _
  apply lp.ext_continuousLinearMap (by norm_num)
  rintro ⟨i,k⟩
  ext1
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply]
  have hd : delta (i,k) = lp.single (E := fun _ : ι × κ => ℂ) 2 (i,k) 1 := by
    unfold delta
    rfl
  rw [← hd]
  change ((1 : B ι) ⊗ₒ (1 : B κ)) (delta (i,k)) = delta (i,k)
  apply lp.ext
  funext p
  obtain ⟨j,l⟩ := p
  rw [tensor_coeff]
  change delta i j * delta k l = delta (i,k) (j,l)
  by_cases hij : j = i <;> by_cases hkl : l = k <;>
    simp [delta, lp.single_apply, Prod.mk.injEq, hij, hkl]
theorem spatial_dense (A : Alg ι) (C : Alg κ) :
    (A ⊗ₛ C).set = closure ((Submodule.span ℂ (tensors A.set C.set)) : Set (B (ι × κ))) := by
  let s := tensors A.set C.set
  let M : Submonoid (B (ι × κ)) :=
    { carrier := s
      one_mem' := ⟨1, A.alg.one_mem, 1, C.alg.one_mem, tensor_one.symm⟩
      mul_mem' := tensorSet_mul (fun _ _ ha hb => A.alg.mul_mem ha hb) (fun _ _ ha hb => C.alg.mul_mem ha hb) }
  have hstar : s ∪ star s = s := by
    refine Set.union_eq_left.mpr fun x hx => ?_
    have hx' := tensorSet_star (fun _ ha => star_mem ha) (fun _ hb => star_mem hb) (Set.mem_star.mp hx)
    simpa only [star_star] using hx'
  change closure (↑(StarAlgebra.adjoin ℂ s).toSubalgebra.toSubmodule : Set (B (ι × κ))) = _
  have hmul : Submonoid.closure s = M := Submonoid.closure_eq M
  rw [StarAlgebra.adjoin_eq_span, hstar, hmul]
  rfl
theorem spatialIdeal_dense (A : Alg ι) (J : NAlg κ) :
    (spatialIdeal A.set J).set = closure ((Submodule.span ℂ (tensors A.set J.set)) : Set (B (ι × κ))) := by
  let s := tensors A.set J.set
  let M : Subsemigroup (B (ι × κ)) :=
    { carrier := s
      mul_mem' := tensorSet_mul (fun _ _ ha hb => A.alg.mul_mem ha hb) (fun _ _ ha hb => J.alg.mul_mem ha hb) }
  have hstar : s ∪ star s = s := by
    refine Set.union_eq_left.mpr fun x hx => ?_
    have hx' := tensorSet_star (fun _ ha => star_mem ha) (fun _ hb => star_mem hb) (Set.mem_star.mp hx)
    simpa only [star_star] using hx'
  change closure (↑(NonUnitalStarAlgebra.adjoin ℂ s).toSubmodule : Set (B (ι × κ))) = _
  have hmul : Subsemigroup.closure s = M := Subsemigroup.closure_eq M
  rw [NonUnitalStarAlgebra.adjoin_eq_span, hstar, hmul]
  rfl

end CloseCStarAlgebras
