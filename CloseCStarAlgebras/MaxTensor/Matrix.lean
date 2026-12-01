module

public import CloseCStarAlgebras.MaxTensor.Universal

/-! # Matrices over maximal tensor products

Matrix entries, the identification of a maximal tensor product of a matrix algebra with matrices
over the maximal tensor product, and countable norming families of pairs.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

variable {ι κ : Type}
theorem exists_entryOp {n : ℕ} (a : Matrix (Fin n) (Fin n) (B ι)) :
    ∃ T : B (Fin n × ι), ∀ i j u v, T (delta (j,v)) (i,u) = a i j (delta v) u := by
  classical
  let e (i j : Fin n) : B (Fin n) := InnerProductSpace.rankOne ℂ (delta i) (delta j)
  have coeff (i j k l : Fin n) :
      e i j (delta l) k = (if k = i then if l = j then 1 else 0 else 0 : ℂ) := by
    have hd (u v : Fin n) : delta u v = (if v = u then 1 else 0 : ℂ) := by
      by_cases h : v = u
      · subst v
        simp [delta]
      · simp [delta, h]
    have hi (u v : Fin n) : inner ℂ (delta u) (delta v) = delta v u := by
      simp only [delta, lp.inner_single_left]
      simp [RCLike.inner_apply]
    change ((inner ℂ (delta j) (delta l)) • delta i : L2 (Fin n)) k = _
    rw [hi]
    change delta l j * delta i k = _
    rw [hd, hd]
    by_cases hki : k = i <;> by_cases hlj : l = j <;> simp [hki, hlj, eq_comm] <;> aesop
  refine ⟨∑ i, ∑ j, e i j ⊗ₒ a i j, ?_⟩
  intro i j u v
  simp only [sum_apply, lp.coeFn_sum, Finset.sum_apply, tensor_coeff, coeff]
  simp [Finset.sum_ite_eq, ite_mul]
def entryOp {n : ℕ} (a : Matrix (Fin n) (Fin n) (B ι)) := (exists_entryOp a).choose
def matrixAlg (n : ℕ) (S : Alg ι) : Alg (Fin n × ι) := cstarGen (entryOp '' {a | ∀ i j, a i j ∈ S.set})
theorem entry_mem {n : ℕ} {S : Alg ι} (a : Matrix (Fin n) (Fin n) S.Elem) :
    entryOp (fun i j => (a i j).val) ∈ (matrixAlg n S).set :=
  subset_closure (StarAlgebra.subset_adjoin ℂ _ ⟨_, fun i j => (a i j).property, rfl⟩)
def entryElem {n : ℕ} {S : Alg ι} (a : Matrix (Fin n) (Fin n) S.Elem) :
    (matrixAlg n S).Elem := ⟨_, entry_mem a⟩
open scoped ENNReal InnerProductSpace

private theorem matrix_op_ext {α : Type*} {T U : B α}
    (h : ∀ i j, T (delta i) j = U (delta i) j) : T = U := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  intro i
  ext1
  exact lp.ext (funext (h i))

private theorem matrix_norm_sq {α : Type*} (x : L2 α) : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x

private theorem matrix_summable_sq {α : Type*} (x : L2 α) : Summable (fun i => ‖x i‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
    (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

private def blockRow {n : ℕ} (x : L2 (Fin n × ι)) (i : Fin n) : L2 ι :=
  ⟨fun u => x (i,u), by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp (matrix_summable_sq x)).1 i⟩

private def matrixRow {n : ℕ} (i : Fin n) : L2 (Fin n × ι) →L[ℂ] L2 ι :=
  LinearMap.mkContinuous
    { toFun x := blockRow x i
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    1 (by
      intro x
      have hsum : Summable (fun i => ‖blockRow x i‖ ^ 2) := by
        simp only [matrix_norm_sq]
        exact ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp (matrix_summable_sq x)).2
      have htsum : (∑' i, ‖blockRow x i‖ ^ 2) = ‖x‖ ^ 2 := by
        simp only [matrix_norm_sq]
        exact ((matrix_summable_sq x).tsum_prod' fun j => matrix_summable_sq (blockRow x j)).symm
      have hi := (hsum.le_tsum i fun j _ => sq_nonneg ‖blockRow x j‖).trans_eq htsum
      change ‖blockRow x i‖ ≤ 1 * ‖x‖
      rw [one_mul]
      nlinarith [norm_nonneg (blockRow x i), norm_nonneg x])

private theorem matrix_inner_delta {α : Type*} (i : α) (x : L2 α) :
    ⟪delta i,x⟫_ℂ = x i := by
  classical
  simp [delta, lp.inner_single_left, RCLike.inner_apply]

private theorem blockRow_delta {n : ℕ} (i j : Fin n) (v : ι) :
    matrixRow (ι := ι) i (delta (j,v)) = if i = j then delta v else 0 := by
  classical
  apply lp.ext
  funext u
  by_cases hij : i = j
  · subst j
    by_cases huv : u = v <;> simp [matrixRow, blockRow, delta, lp.single_apply, Prod.mk.injEq, huv]
  · simp [matrixRow, blockRow, delta, lp.single_apply, Prod.mk.injEq, hij]

private def matrixColumn {n : ℕ} (j : Fin n) : L2 ι →L[ℂ] L2 (Fin n × ι) :=
  (matrixRow j).adjoint

private theorem matrixColumn_delta {n : ℕ} (j : Fin n) (v : ι) :
    matrixColumn j (delta v) = delta (j,v) := by
  apply lp.ext
  funext p
  obtain ⟨i,u⟩ := p
  rw [← matrix_inner_delta, matrixColumn, ContinuousLinearMap.adjoint_inner_right,
    blockRow_delta]
  by_cases h : j = i
  · subst i
    simp only [ite_true, matrix_inner_delta]
    classical
    by_cases huv : u = v
    · simp [delta, lp.single_apply, Prod.mk.injEq, huv]
    · simp [delta, lp.single_apply, Prod.mk.injEq, huv, Ne.symm huv]
  · simp [h, delta, lp.single_apply, Prod.mk.injEq]

private def entryAt {n : ℕ} (T : B (Fin n × ι)) (i j : Fin n) : B ι :=
  (matrixRow i).comp (T.comp (matrixColumn j))

private theorem entryAt_coeff {n : ℕ} (T : B (Fin n × ι)) (i j : Fin n) (u v : ι) :
    entryAt T i j (delta v) u = T (delta (j,v)) (i,u) := by
  change T (matrixColumn j (delta v)) (i,u) = _
  rw [matrixColumn_delta]

private theorem entryAt_continuous {n : ℕ} (i j : Fin n) :
    Continuous (fun T : B (Fin n × ι) => entryAt T i j) :=
  (continuous_id.clm_comp_const (matrixColumn j)).const_clm_comp (matrixRow i)

private theorem entryAt_entryOp {n : ℕ} (a : Matrix (Fin n) (Fin n) (B ι)) (i j : Fin n) :
    entryAt (entryOp a) i j = a i j := by
  apply matrix_op_ext
  intro v u
  rw [entryAt_coeff]
  exact (exists_entryOp a).choose_spec i j u v

private theorem entryAt_ext {n : ℕ} {T U : B (Fin n × ι)}
    (h : ∀ i j, entryAt T i j = entryAt U i j) : T = U := by
  apply matrix_op_ext
  rintro ⟨j,v⟩ ⟨i,u⟩
  rw [← entryAt_coeff, ← entryAt_coeff, h i j]

private theorem matrix_decomposition {n : ℕ} (x : L2 (Fin n × ι)) :
    ∑ i : Fin n, matrixColumn i (matrixRow i x) = x := by
  suffices he : (∑ i : Fin n, (matrixColumn i).comp (matrixRow i) : B (Fin n × ι)) = 1 by
    simpa only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply]
      using congrArg (fun T : B (Fin n × ι) => T x) he
  classical
  apply matrix_op_ext
  rintro ⟨j,v⟩ q
  simp only [sum_apply, ContinuousLinearMap.comp_apply, blockRow_delta]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp only [ite_true, matrixColumn_delta]
    rfl
  · intro i _ hi
    simp [hi]

private theorem entryAt_one {n : ℕ} (i j : Fin n) :
    entryAt (1 : B (Fin n × ι)) i j = (1 : Matrix (Fin n) (Fin n) (B ι)) i j := by
  classical
  apply matrix_op_ext
  intro v u
  rw [entryAt_coeff]
  have hd : delta (j,v) (i,u) = (if i = j then delta v u else 0) := by
    by_cases hij : i = j
    · subst j
      by_cases huv : u = v <;> simp [delta, lp.single_apply, Prod.mk.injEq, huv]
    · simp [delta, lp.single_apply, Prod.mk.injEq, hij]
  change delta (j,v) (i,u) = _
  rw [hd, Matrix.one_apply]
  split <;> rfl

private theorem entryAt_mul {n : ℕ} (T U : B (Fin n × ι)) (i j : Fin n) :
    entryAt (T * U) i j = ∑ k, entryAt T i k * entryAt U k j := by
  ext1 x
  change matrixRow i (T (U (matrixColumn j x))) = _
  calc
    _ = matrixRow i (T (∑ k : Fin n, matrixColumn k (matrixRow k (U (matrixColumn j x))))) :=
      congrArg (fun y => matrixRow i (T y)) (matrix_decomposition (U (matrixColumn j x))).symm
    _ = _ := by
      simp only [map_sum, sum_apply, ContinuousLinearMap.mul_apply]
      rfl

private theorem entryAt_star {n : ℕ} (T : B (Fin n × ι)) (i j : Fin n) :
    entryAt (star T) i j = star (entryAt T j i) := by
  simp only [entryAt, ContinuousLinearMap.star_eq_adjoint, matrixColumn,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]

private def matrixCoefficients {n : ℕ} :
    B (Fin n × ι) →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) (B ι) where
  toFun T := Matrix.of (entryAt T)
  map_one' := Matrix.ext (entryAt_one (ι := ι))
  map_mul' T U := Matrix.ext fun i j => entryAt_mul T U i j
  map_zero' := Matrix.ext fun i j => by
    ext1 x
    simp [entryAt]
  map_add' T U := Matrix.ext fun i j => by
    ext1 x
    simp [entryAt]
  map_star' T := Matrix.ext fun i j => entryAt_star T i j
  commutes' z := Matrix.ext fun i j => by
    simp only [Algebra.algebraMap_eq_smul_one]
    change entryAt (z • (1 : B (Fin n × ι))) i j = z • (1 : Matrix (Fin n) (Fin n) (B ι)) i j
    rw [← entryAt_one]
    ext1 x
    simp [entryAt]

private def entryMatrices (n : ℕ) (S : Alg ι) : StarSubalgebra ℂ (Matrix (Fin n) (Fin n) (B ι)) where
  carrier := {a | ∀ i j, a i j ∈ S.set}
  zero_mem' _ _ := S.alg.zero_mem
  one_mem' i j := by
    rw [Matrix.one_apply]
    split <;> first | exact S.alg.one_mem | exact S.alg.zero_mem
  add_mem' hx hy i j := S.alg.add_mem (hx i j) (hy i j)
  mul_mem' hx hy i j := by
    rw [Matrix.mul_apply]
    exact S.alg.sum_mem fun k _ => S.alg.mul_mem (hx i k) (hy k j)
  star_mem' hx i j := star_mem (hx j i)
  algebraMap_mem' z i j := by
    change (algebraMap ℂ (Matrix (Fin n) (Fin n) (B ι)) z) i j ∈ S.set
    rw [Algebra.algebraMap_eq_smul_one]
    change (z • (1 : Matrix (Fin n) (Fin n) (B ι)) i j) ∈ S.set
    apply S.alg.smul_mem
    rw [Matrix.one_apply]
    split <;> first | exact S.alg.one_mem | exact S.alg.zero_mem

private theorem matrixEntries_mem {n : ℕ} {S : Alg ι} (x : (matrixAlg n S).Elem) (i j : Fin n) :
    entryAt x.val i j ∈ S.set := by
  let R := (entryMatrices n S).comap (matrixCoefficients (ι := ι))
  have hR : IsClosed (R : Set (B (Fin n × ι))) := by
    change IsClosed {T : B (Fin n × ι) | ∀ i j, entryAt T i j ∈ S.set}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      S.closed.preimage (entryAt_continuous i j)
  have hle : (matrixAlg n S).alg ≤ R :=
    StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le (by
      rintro _ ⟨a,ha,rfl⟩
      intro i j
      change entryAt (entryOp a) i j ∈ S.set
      rw [entryAt_entryOp]
      exact ha i j)) hR
  exact hle x.property i j

private theorem matrixOne_coe {n : ℕ} (S : Alg ι) (i j : Fin n) :
    ((1 : Matrix (Fin n) (Fin n) S.Elem) i j).val = (1 : Matrix (Fin n) (Fin n) (B ι)) i j := by
  rw [Matrix.one_apply, Matrix.one_apply]
  split <;> rfl

private def matrixRead {n : ℕ} (S : Alg ι) :
    (matrixAlg n S).Elem →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) S.Elem where
  toFun T := Matrix.of (fun i j => ⟨entryAt T.val i j, matrixEntries_mem T i j⟩)
  map_one' := Matrix.ext fun i j => Subtype.ext (by
    exact (entryAt_one (ι := ι) i j).trans (matrixOne_coe S i j).symm)
  map_mul' T U := Matrix.ext fun i j => Subtype.ext (by
    change entryAt (T.val * U.val) i j = S.alg.subtype (∑ k, (_ : S.Elem))
    rw [map_sum, entryAt_mul]
    rfl)
  map_zero' := Matrix.ext fun i j => Subtype.ext (by
    exact congrArg (fun a : Matrix (Fin n) (Fin n) (B ι) => a i j)
      ((matrixCoefficients (n := n) (ι := ι)).map_zero))
  map_add' T U := Matrix.ext fun i j => Subtype.ext (by
    exact congrArg (fun a : Matrix (Fin n) (Fin n) (B ι) => a i j)
      ((matrixCoefficients (n := n) (ι := ι)).map_add T.val U.val))
  map_star' T := Matrix.ext fun i j => Subtype.ext (entryAt_star T.val i j)
  commutes' z := Matrix.ext fun i j => Subtype.ext (by
    simp only [Algebra.algebraMap_eq_smul_one]
    change entryAt (z • (1 : B (Fin n × ι))) i j =
      z • ((1 : Matrix (Fin n) (Fin n) S.Elem) i j).val
    rw [matrixOne_coe, ← entryAt_one]
    ext1 x
    simp [entryAt])

private theorem matrixRead_entryElem {n : ℕ} (S : Alg ι) (a : Matrix (Fin n) (Fin n) S.Elem) :
    matrixRead S (entryElem a) = a :=
  Matrix.ext fun i j => Subtype.ext (entryAt_entryOp (fun i j => (a i j).val) i j)

private def matrixEquiv (n : ℕ) (S : Alg ι) :
    (matrixAlg n S).Elem ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) S.Elem :=
  StarAlgEquiv.ofBijective (matrixRead S)
    ⟨fun _ _ h => Subtype.ext (entryAt_ext fun i j =>
      congrArg (fun a : Matrix (Fin n) (Fin n) S.Elem => (a i j).val) h),
      fun a => ⟨entryElem a, matrixRead_entryElem S a⟩⟩

private theorem matrixEquiv_symm {n : ℕ} (S : Alg ι) (a : Matrix (Fin n) (Fin n) S.Elem) :
    (matrixEquiv n S).symm a = entryElem a :=
  (matrixEquiv n S).symm_apply_eq.mpr (matrixRead_entryElem S a).symm

private def matrixOperator {n : ℕ} :
    Matrix (Fin n) (Fin n) (B ι) ≃⋆ₐ[ℂ] B (Fin n × ι) :=
  (StarAlgEquiv.ofBijective (matrixCoefficients (n := n) (ι := ι))
    ⟨fun _ _ h => entryAt_ext fun i j =>
      congrArg (fun a : Matrix (Fin n) (Fin n) (B ι) => a i j) h,
     fun a => ⟨entryOp a, Matrix.ext (entryAt_entryOp a)⟩⟩).symm

private def scalarMatrix (n : ℕ) (A : Type*) [Ring A] [StarRing A]
    [Algebra ℂ A] [StarModule ℂ A] : A →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) A where
  toAlgHom := Matrix.scalarAlgHom (Fin n) ℂ
  map_star' a := by
    change Matrix.diagonal (fun _ : Fin n => star a) = star (Matrix.diagonal (fun _ : Fin n => a))
    exact (Matrix.diagonal_conjTranspose _).symm

private def entrywise {A D : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring D] [StarRing D] [Algebra ℂ D] (n : ℕ) (f : A →⋆ₐ[ℂ] D) :
    Matrix (Fin n) (Fin n) A →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) D where
  toAlgHom := f.toAlgHom.mapMatrix
  map_star' M := Matrix.ext fun i j => map_star f (M j i)

private theorem entrywise_scalar {A D : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D]
    {n : ℕ} (f : A →⋆ₐ[ℂ] D) (a : A) :
    entrywise n f (scalarMatrix n A a) = scalarMatrix n D (f a) := by
  ext i j
  change f (Matrix.diagonal (fun _ => a) i j) = Matrix.diagonal (fun _ => f a) i j
  by_cases h : i = j <;> simp [h]

private theorem scalarMatrix_commute {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (a : A) (h : ∀ i j, Commute (M i j) a) :
    Commute M (scalarMatrix n A a) := by
  change M * Matrix.diagonal (fun _ => a) = Matrix.diagonal (fun _ => a) * M
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  exact (h i j).eq

private theorem scalarMatrix_injective {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {n : ℕ} (i : Fin n) : Function.Injective (scalarMatrix n A) := by
  intro x y h
  simpa only [Matrix.diagonal_apply_eq] using
    (congrArg (fun m : Matrix (Fin n) (Fin n) A => m i i) h :
      Matrix.diagonal (fun _ => x) i i = Matrix.diagonal (fun _ => y) i i)

open scoped CStarAlgebra Pointwise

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
  · apply matrix_op_ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    change D 1 (delta (i,k)) (j,l) = delta (i,k) (j,l)
    rw [coeff]
    exact (one_coeff i j k l).symm
  · intro U V
    exact (blockDiag_mul _ _ (h U) (h V) (h (U * V))).symm
  · apply matrix_op_ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    rw [coeff]
    split <;> rfl
  · intro U V
    apply matrix_op_ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    change D (U + V) (delta (i,k)) (j,l) = D U (delta (i,k)) (j,l) + D V (delta (i,k)) (j,l)
    rw [coeff, coeff, coeff]
    split <;> simp
  · intro z
    apply matrix_op_ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    rw [coeff, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change (if i = j then z * delta k l else 0) = z * delta (i,k) (j,l)
    rw [one_coeff]
    split <;> simp
  · intro U
    exact (blockDiag_star _ (h U) (h (star U))).symm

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

private def evaluatePair {S : Alg ι} {C : Alg κ} (p : Pairs S C) :
    (S ⊗ₘ C).Elem →⋆ₐ[ℂ] B (PairIndex S C) :=
  (max_universal p.first p.second p.commute).exists.choose

private theorem evaluatePair_sum {S : Alg ι} {C : Alg κ} (p : Pairs S C) {n : ℕ}
    (a : Fin n → S.Elem) (b : Fin n → C.Elem) :
    evaluatePair p (∑ i, maxElem (a i) (b i)) =
      ∑ i, p.first (a i) * p.second (b i) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (max_universal p.first p.second p.commute).exists.choose_spec (a i) (b i)

private theorem maxBlockLeft (S : Alg ι) (C : Alg κ) (a : S.Elem) :
    diagonal (familyLeg (fun p : Pairs S C => p.first) a) = maxOp a (1 : C.Elem) := by
  change diagonal (familyLeg (fun p : Pairs S C => p.first) a) =
    diagonal (boundedFamily (fun p : Pairs S C => p.first a * p.second 1) (pair_bounded a 1))
  apply congrArg (diagonal (α := Pairs S C) (β := PairIndex S C))
  apply lp.ext
  funext p
  change p.first a = p.first a * p.second 1
  rw [map_one, mul_one]

private theorem maxBlockRight (S : Alg ι) (C : Alg κ) (b : C.Elem) :
    diagonal (familyLeg (fun p : Pairs S C => p.second) b) = maxOp (1 : S.Elem) b := by
  change diagonal (familyLeg (fun p : Pairs S C => p.second) b) =
    diagonal (boundedFamily (fun p : Pairs S C => p.first 1 * p.second b) (pair_bounded 1 b))
  apply congrArg (diagonal (α := Pairs S C) (β := PairIndex S C))
  apply lp.ext
  funext p
  change p.second b = p.first 1 * p.second b
  rw [map_one, one_mul]

private def maxLegLeft (S : Alg ι) (C : Alg κ) : S.Elem →⋆ₐ[ℂ] (S ⊗ₘ C).Elem :=
  (diagonal.comp (familyLeg (fun p : Pairs S C => p.first))).codRestrict (S ⊗ₘ C).alg
    (fun a => by
      change diagonal (familyLeg (fun p : Pairs S C => p.first) a) ∈ (S ⊗ₘ C).set
      rw [maxBlockLeft]
      exact maxOp_mem a 1)

private def maxLegRight (S : Alg ι) (C : Alg κ) : C.Elem →⋆ₐ[ℂ] (S ⊗ₘ C).Elem :=
  (diagonal.comp (familyLeg (fun p : Pairs S C => p.second))).codRestrict (S ⊗ₘ C).alg
    (fun b => by
      change diagonal (familyLeg (fun p : Pairs S C => p.second) b) ∈ (S ⊗ₘ C).set
      rw [maxBlockRight]
      exact maxOp_mem 1 b)

private theorem maxElem_eq_legs (S : Alg ι) (C : Alg κ) (a : S.Elem) (b : C.Elem) :
    maxElem a b = maxLegLeft S C a * maxLegRight S C b := by
  apply Subtype.ext
  change maxOp a b = diagonal (familyLeg (fun p : Pairs S C => p.first) a) *
    diagonal (familyLeg (fun p : Pairs S C => p.second) b)
  rw [← map_mul]
  rfl

private theorem maxLeg_commute (S : Alg ι) (C : Alg κ) (a : S.Elem) (b : C.Elem) :
    Commute (maxLegLeft S C a) (maxLegRight S C b) := by
  apply Subtype.ext
  change diagonal (familyLeg (fun p : Pairs S C => p.first) a) *
      diagonal (familyLeg (fun p : Pairs S C => p.second) b) =
    diagonal (familyLeg (fun p : Pairs S C => p.second) b) *
      diagonal (familyLeg (fun p : Pairs S C => p.first) a)
  rw [← map_mul, ← map_mul]
  congr 1
  apply lp.ext
  funext p
  exact (p.commute a b).eq

private theorem max_hom_ext {S : Alg ι} {C : Alg κ} {D : Type*} [CStarAlgebra D]
    {f g : (S ⊗ₘ C).Elem →⋆ₐ[ℂ] D}
    (h : ∀ a b, f (maxElem a b) = g (maxElem a b)) : f = g :=
  DFunLike.ext f g (cstarGen_relative (f.equalizer g)
    (isClosed_eq (map_continuous f) (map_continuous g)) (by
      intro x hx; rcases hx with ⟨a,b,rfl⟩; exact h a b))

private theorem evaluatePair_jointly_injective {S : Alg ι} {C : Alg κ}
    (x y : (S ⊗ₘ C).Elem) (h : ∀ p : Pairs S C, evaluatePair p x = evaluatePair p y) :
    x = y := by
  let Φ := diagonal.comp (familyLeg (fun p : Pairs S C => evaluatePair p))
  have hΦ : Φ = (S ⊗ₘ C).alg.subtype := max_hom_ext (by
    intro a b
    change diagonal (familyLeg (fun p : Pairs S C => evaluatePair p) (maxElem a b))
      = maxOp a b
    have he : (familyLeg (fun p : Pairs S C => evaluatePair p) (maxElem a b)) =
        boundedFamily (fun p : Pairs S C => p.first a * p.second b) (pair_bounded a b) := by
      apply lp.ext
      funext p
      exact (max_universal p.first p.second p.commute).exists.choose_spec a b
    rw [he]
    rfl)
  apply Subtype.ext
  change (S ⊗ₘ C).alg.subtype x = (S ⊗ₘ C).alg.subtype y
  rw [← hΦ]
  apply congrArg diagonal
  exact lp.ext (funext h)

private def matrixDiagonal (n : ℕ) (S : Alg ι) : S.Elem →⋆ₐ[ℂ] (matrixAlg n S).Elem :=
  (matrixEquiv n S).symm.toStarAlgHom.comp (scalarMatrix n S.Elem)

private theorem diagonal_tensor_injective {n : ℕ} (i : Fin n) (S : Alg ι) (C : Alg κ)
    (F : (S ⊗ₘ C).Elem →⋆ₐ[ℂ] ((matrixAlg n S) ⊗ₘ C).Elem)
    (hF : ∀ a b, F (maxElem a b) = maxElem (matrixDiagonal n S a) b) :
    Function.Injective F := by
  intro x y hxy
  apply evaluatePair_jointly_injective x y
  intro p
  let W : Matrix (Fin n) (Fin n) (B (PairIndex S C)) ≃⋆ₐ[ℂ] B (Fin n × PairIndex S C) :=
    matrixOperator
  let A := W.toStarAlgHom.comp (scalarMatrix n (B (PairIndex S C)))
  let π := W.toStarAlgHom.comp ((entrywise n p.first).comp (matrixRead S))
  let σ := A.comp p.second
  have hc (X : (matrixAlg n S).Elem) (b : C.Elem) : Commute (π X) (σ b) :=
    (scalarMatrix_commute (entrywise n p.first (matrixRead S X)) (p.second b)
      (fun u v => p.commute (matrixRead S X u v) b)).map W.toStarAlgHom
  obtain ⟨q,hq,_⟩ := max_universal π σ hc
  have he : q.comp F = A.comp (evaluatePair p) := max_hom_ext (by
    intro a b
    have hπ : π (matrixDiagonal n S a) = A (p.first a) := by
      have hD : matrixRead S (matrixDiagonal n S a) = scalarMatrix n S.Elem a :=
        (matrixEquiv n S).apply_symm_apply _
      exact congrArg W (by
        change entrywise n p.first (matrixRead S (matrixDiagonal n S a)) =
          scalarMatrix n (B (PairIndex S C)) (p.first a)
        rw [hD, entrywise_scalar])
    change q (F (maxElem a b)) = A (evaluatePair p (maxElem a b))
    rw [hF, hq, hπ]
    change A (p.first a) * A (p.second b) = A (evaluatePair p (maxElem a b))
    rw [← map_mul]
    exact congrArg A ((max_universal p.first p.second p.commute).exists.choose_spec a b).symm)
  apply W.injective.comp (scalarMatrix_injective i)
  change A (evaluatePair p x) = A (evaluatePair p y)
  change (A.comp (evaluatePair p)) x = (A.comp (evaluatePair p)) y
  rw [← he]
  exact congrArg q hxy

private theorem matrix_single_scalar_mul {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] {n : ℕ} (i j : Fin n) (a : A) :
    Matrix.single i j (1 : A) * scalarMatrix n A a = Matrix.single i j a := by
  ext u v
  change ((Matrix.single i j (1 : A) : Matrix (Fin n) (Fin n) A) *
    Matrix.diagonal (fun _ : Fin n => a)) u v =
    Matrix.single i j a u v
  rw [Matrix.mul_diagonal]
  by_cases hi : i = u <;> by_cases hj : j = v <;> simp [Matrix.single, hi, hj]

private theorem matrix_single_scalar_commute {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] {n : ℕ} (i j : Fin n) (a : A) :
    Commute (Matrix.single i j (1 : A)) (scalarMatrix n A a) :=
  scalarMatrix_commute _ a (fun u v => by
    by_cases hi : i = u <;> by_cases hj : j = v <;> simp [Matrix.single, hi, hj, Commute])

private theorem exists_matrixAssembly {A D : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D]
    {n : ℕ} (e : Fin n → Fin n → A) (F : D →⋆ₐ[ℂ] A)
    (hm : ∀ i j k l, e i j * e k l = if j = k then e i l else 0)
    (hs : ∀ i j, star (e i j) = e j i)
    (h₁ : ∑ i, e i i = 1)
    (hc : ∀ i j x, Commute (e i j) (F x)) :
    ∃ H : Matrix (Fin n) (Fin n) D →⋆ₐ[ℂ] A,
      (∀ M, H M = ∑ i, ∑ j, e i j * F (M i j)) ∧
      (∀ i j x, H (Matrix.single i j x) = e i j * F x) := by
  classical
  let f (i j : Fin n) : D →ₗ[ℂ] A :=
    { toFun := fun x => e i j * F x
      map_add' := fun x y => by simp only [map_add, mul_add]
      map_smul' := fun z x => by simp only [map_smul, mul_smul_comm, RingHom.id_apply] }
  let L := Matrix.liftLinear ℂ f
  have hsingle (i j : Fin n) (x : D) : L (Matrix.single i j x) = e i j * F x :=
    Matrix.liftLinear_single ℂ f i j x
  have hL₁ : L 1 = 1 := by
    rw [← Matrix.sum_single_one, map_sum]
    simp only [hsingle, map_one, mul_one, h₁]
  have hLm (M N : Matrix (Fin n) (Fin n) D) : L (M * N) = L M * L N := by
    refine Matrix.induction_on' M (by simp) (fun x y hx hy => ?_) (fun i j x => ?_)
    · simp only [add_mul, map_add, hx, hy]
    · refine Matrix.induction_on' N (by simp) (fun y z hy hz => ?_) (fun k l y => ?_)
      · simp only [mul_add, map_add, hy, hz]
      · rw [hsingle, hsingle]
        calc
          L (Matrix.single i j x * Matrix.single k l y) =
              (e i j * e k l) * F (x * y) := by
                by_cases hjk : j = k
                · subst k
                  simp only [Matrix.single_mul_single_same, hsingle, hm, ite_true]
                · rw [Matrix.single_mul_single_of_ne x i j k hjk y, hm, ite_eq_right hjk, zero_mul, map_zero]
          _ = _ := by
            rw [map_mul]
            calc
              _ = e i j * ((e k l * F x) * F y) := by simp only [mul_assoc]
              _ = _ := by rw [(hc k l x).eq]; simp only [mul_assoc]
  have hLs (M : Matrix (Fin n) (Fin n) D) : L (star M) = star (L M) := by
    refine Matrix.induction_on' M (by simp) (fun x y hx hy => ?_) (fun i j x => ?_)
    · simp only [star_add, map_add, hx, hy]
    · change L ((Matrix.single i j x).conjTranspose) = _
      rw [Matrix.conjTranspose_single, hsingle, hsingle, star_mul, hs, ← map_star]
      exact (hc j i (star x)).eq
  exact ⟨{ toFun := L
           map_one' := hL₁
           map_mul' := hLm
           map_zero' := L.map_zero
           map_add' := L.map_add
           map_star' := hLs
           commutes' := fun z => by
             rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, hL₁] },
         Matrix.liftLinear_apply ℂ f, hsingle⟩

private theorem matrixAssembly_injective {A D : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [Ring D] [StarRing D] [Algebra ℂ D] {n : ℕ}
    (e : Fin n → Fin n → A) (F : D →⋆ₐ[ℂ] A)
    (H : Matrix (Fin n) (Fin n) D →⋆ₐ[ℂ] A)
    (hSingle : ∀ i j x, H (Matrix.single i j x) = e i j * F x)
    (h₁ : ∑ i, e i i = 1) (hF : Fin n → Function.Injective F) :
    Function.Injective H := by
  intro M N h
  apply Matrix.ext
  intro i j
  apply hF i
  have hx (k : Fin n) (X : Matrix (Fin n) (Fin n) D) :
      e k k * F (X i j) = e k i * H X * e j k := by
    rw [← show H (Matrix.single k i (1 : D)) = e k i by rw [hSingle, map_one, mul_one]]
    rw [← show H (Matrix.single j k (1 : D)) = e j k by rw [hSingle, map_one, mul_one]]
    rw [← map_mul, ← map_mul, Matrix.single_mul_mul_single, one_mul, mul_one, hSingle]
  calc
    F (M i j) = (∑ k, e k k) * F (M i j) := by rw [h₁, one_mul]
    _ = (∑ k, e k k) * F (N i j) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [hx k M, hx k N, h]
    _ = F (N i j) := by rw [h₁, one_mul]

set_option maxHeartbeats 1600000 in
theorem matrix_max (n : ℕ) (S : Alg ι) (C : Alg κ) :
    ∃ e : ((matrixAlg n S) ⊗ₘ C).Elem ≃⋆ₐ[ℂ] (matrixAlg n (S ⊗ₘ C)).Elem,
    ∀ a b, e (maxElem (entryElem a) b) = entryElem (fun i j => maxElem (a i j) b) := by
  classical
  let D := (S ⊗ₘ C).Elem
  let A := ((matrixAlg n S) ⊗ₘ C).Elem
  let J := matrixDiagonal n S
  obtain ⟨F,hF,_⟩ := max_functor J (StarAlgHom.id ℂ C.Elem)
  have hF' (a : S.Elem) (b : C.Elem) : F (maxElem a b) = maxElem (J a) b := hF a b
  let L := (maxLegLeft (matrixAlg n S) C).comp (matrixEquiv n S).symm.toStarAlgHom
  let R := maxLegRight (matrixAlg n S) C
  let u (i j : Fin n) : A := L (Matrix.single i j 1)
  have hm (i j k l : Fin n) : u i j * u k l = if j = k then u i l else 0 := by
    change L (Matrix.single i j 1) * L (Matrix.single k l 1) = _
    rw [← map_mul]
    by_cases hjk : j = k
    · subst k
      simp [u]
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ hjk _, map_zero, ite_eq_right hjk]
  have hs (i j : Fin n) : star (u i j) = u j i := by
    change star (L (Matrix.single i j 1)) = L (Matrix.single j i 1)
    rw [← map_star]
    congr 1
    change (Matrix.single i j (1 : S.Elem)).conjTranspose = _
    simp [Matrix.conjTranspose_single]
  have h₁ : ∑ i, u i i = 1 := by
    change (∑ i, L (Matrix.single i i 1)) = 1
    rw [← map_sum, Matrix.sum_single_one, map_one]
  have hgen (a : S.Elem) (b : C.Elem) (i j : Fin n) : Commute (u i j) (maxElem (J a) b) := by
    have ha : Commute (u i j) (maxLegLeft (matrixAlg n S) C (J a)) :=
      (matrix_single_scalar_commute i j a).map L
    have hb : Commute (u i j) (R b) :=
      maxLeg_commute (matrixAlg n S) C ((matrixEquiv n S).symm (Matrix.single i j 1)) b
    rw [maxElem_eq_legs]
    exact ha.mul_right hb
  let U := StarSubalgebra.centralizer ℂ (Set.range (fun p : Fin n × Fin n => u p.1 p.2))
  have hU : IsClosed (U : Set A) := Set.isClosed_centralizer _
  have hc (i j : Fin n) (x : D) : Commute (u i j) (F x) := by
    have hu : F x ∈ U :=
      cstarGen_relative (U.comap F) (hU.preimage (map_continuous F)) (by
        intro z hz
        rcases hz with ⟨a,b,rfl⟩
        change F (maxElem a b) ∈ U
        rw [hF']
        apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
        rintro _ ⟨⟨i,j⟩,rfl⟩
        exact ⟨(hgen a b i j).eq, (hs i j).symm ▸ (hgen a b j i).eq⟩) x
    exact (((StarSubalgebra.mem_centralizer_iff ℂ).mp hu) _ ⟨(i,j),rfl⟩).1
  obtain ⟨H,hH,hSingle⟩ := exists_matrixAssembly u F hm hs h₁ hc
  let K := H.comp (matrixRead (S ⊗ₘ C))
  have hKinj : Function.Injective K :=
    (matrixAssembly_injective u F H hSingle h₁ (fun i => diagonal_tensor_injective i S C F hF')).comp
      (matrixEquiv n (S ⊗ₘ C)).injective
  have he (a : Matrix (Fin n) (Fin n) S.Elem) (b : C.Elem) :
      K (entryElem (fun i j => maxElem (a i j) b)) = maxElem (entryElem a) b := by
    let M : Matrix (Fin n) (Fin n) D := fun i j => maxElem (a i j) b
    change H (matrixRead (S ⊗ₘ C) (entryElem M)) = _
    rw [matrixRead_entryElem, hH]
    change (∑ i, ∑ j, u i j * F (maxElem (a i j) b)) = _
    have hi (i j : Fin n) :
        u i j * (maxLegLeft (matrixAlg n S) C (J (a i j)) * R b) =
          L (Matrix.single i j (a i j)) * R b := by
      change L (Matrix.single i j 1) * (L (scalarMatrix n S.Elem (a i j)) * R b) = _
      rw [← mul_assoc, ← map_mul, matrix_single_scalar_mul]
    calc
      _ = ∑ i, ∑ j, L (Matrix.single i j (a i j)) * R b := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [hF', maxElem_eq_legs (matrixAlg n S) C]
        exact hi i j
      _ = L (∑ i, ∑ j, Matrix.single i j (a i j)) * R b := by
        simp only [map_sum, Finset.sum_mul]
      _ = L a * R b :=
        congrArg (fun M => L M * R b) (Matrix.sum_sum_single a)
      _ = _ := by
        rw [maxElem_eq_legs (matrixAlg n S) C]
        change maxLegLeft (matrixAlg n S) C ((matrixEquiv n S).symm a) * R b = _
        rw [matrixEquiv_symm]

  have hKsurj : Function.Surjective K := by
    have hclosed : IsClosed (K.range : Set A) :=
      (NonUnitalStarAlgHom.isometry K hKinj).isClosedEmbedding.isClosed_range
    intro x
    exact cstarGen_relative K.range hclosed (by
      intro z hz
      rcases hz with ⟨a,b,rfl⟩
      have ha : entryElem (matrixRead S a) = a := by
        rw [← matrixEquiv_symm]
        exact (matrixEquiv n S).symm_apply_apply a
      exact ⟨_, (he (matrixRead S a) b).trans (congrArg (fun t => maxElem t b) ha)⟩) x
  let E : (matrixAlg n (S ⊗ₘ C)).Elem ≃⋆ₐ[ℂ] A :=
    StarAlgEquiv.ofBijective (R := ℂ) (A := (matrixAlg n (S ⊗ₘ C)).Elem) (B := A) K
      ⟨hKinj,hKsurj⟩
  refine ⟨E.symm, fun a b => E.symm_apply_eq.mpr ?_⟩
  change maxElem (entryElem a) b = K (entryElem (fun i j => maxElem (a i j) b))
  exact (he a b).symm

private theorem exists_countable_supremum_family {X I : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (v : I → X → ℝ) (hv : ∀ i, Continuous (v i))
    (h₀ : ∀ i x, 0 ≤ v i x) (hb : ∀ x, BddAbove (Set.range fun i => v i x)) :
    ∃ D : Set I, D.Countable ∧ ∀ x, (⨆ i, v i x) = ⨆ i : D, v i.val x := by
  classical
  let U (q : ℚ) (i : I) : Set X := {x | (q : ℝ) < v i x}
  have ho (q : ℚ) (i : I) : IsOpen (U q i) := isOpen_lt continuous_const (hv i)
  choose T hc hT using fun q => TopologicalSpace.isOpen_iUnion_countable (U q) (ho q)
  let D := ⋃ q, T q
  refine ⟨D,Set.countable_iUnion hc,fun x => ?_⟩
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨q,hq,hqx⟩ := exists_rat_btwn hlt
    have hq0 : 0 < (q : ℝ) := (Real.iSup_nonneg fun i : D => h₀ i.val x).trans_lt hq
    haveI : Nonempty I := by
      by_contra! hn
      letI : IsEmpty I := hn
      rw [iSup_of_empty', Real.sSup_empty] at hqx
      exact (not_lt_of_ge hq0.le) hqx
    obtain ⟨i,hi⟩ := exists_lt_of_lt_ciSup hqx
    have hu : x ∈ ⋃ i, U q i := Set.mem_iUnion.mpr ⟨i,hi⟩
    rw [← hT q] at hu
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hu
    obtain ⟨ht,hjx⟩ := Set.mem_iUnion.mp hj
    let jD : D := ⟨j,Set.mem_iUnion.mpr ⟨q,ht⟩⟩
    have hjle : v j x ≤ ⨆ i : D, v i.val x := by
      obtain ⟨M,hM⟩ := hb x
      exact le_ciSup ⟨M, Set.forall_mem_range.mpr fun p => hM ⟨p.val,rfl⟩⟩ jD
    exact (not_lt_of_ge hjle) (hq.trans (show (q : ℝ) < v j x from hjx))
  · cases isEmpty_or_nonempty D with
    | inl h =>
      letI : IsEmpty D := h
      rw [iSup_of_empty', Real.sSup_empty]
      exact Real.iSup_nonneg fun i => h₀ i x
    | inr h => exact ciSup_le fun i => le_ciSup (hb x) i.val

theorem countable_norming_pairs (S : Alg ι) (C : Alg κ)
    [TopologicalSpace.SeparableSpace S.Elem] [TopologicalSpace.SeparableSpace C.Elem] :
    ∃ D : Set (Pairs S C), D.Countable ∧ ∀ (n : ℕ) (a : Fin n → S.Elem) (b : Fin n → C.Elem),
      ‖∑ i, maxOp (a i) (b i)‖ = ⨆ p : D, ‖∑ i, p.val.first (a i) * p.val.second (b i)‖ := by
  letI := max_separable S C
  obtain ⟨D,hD,hDnorm⟩ := exists_countable_supremum_family
    (fun (p : Pairs S C) (x : (S ⊗ₘ C).Elem) => ‖evaluatePair p x‖)
    (fun p => (map_continuous (evaluatePair p)).norm)
    (fun _ _ => norm_nonneg _)
    (fun x => ⟨‖x‖, Set.forall_mem_range.mpr fun p =>
      NonUnitalStarAlgHom.norm_apply_le (evaluatePair p) x⟩)
  refine ⟨D,hD,fun n a b => ?_⟩
  rw [max_norm]
  simpa only [evaluatePair_sum] using hDnorm (∑ i, maxElem (a i) (b i))

end CloseCStarAlgebras
