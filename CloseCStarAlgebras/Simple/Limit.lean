module

public import CloseCStarAlgebras.Simple.Cuntz
public import CloseCStarAlgebras.Kazhdan.Invariant
public import CloseCStarAlgebras.Distance.Exactness

/-! # The simple inductive limits

The base algebras, the projection `pTilde`, the embedding `psi` into `1 ⊗ V ⊗ 1`, the connecting
maps `x ↦ diag(x, ψ(x))`, and the inductive limit `simpleLimit` inside a common ambient algebra
(Section 4).
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

open scoped ENNReal InnerProductSpace

variable {ι : Type}
def baseAlg (D : Alg ι) := (D ⊗ₛ N) ⊗ₛ Q
theorem rankOneE_mem : rankOneE ∈ N.set := by
  have hc : IsCompactOperator rankOneE := by
    rw [rankOneE, InnerProductSpace.rankOne_def']
    exact (isCompactOperator_of_locallyCompactSpace_rng
      (ContinuousLinearMap.toSpanSingleton ℂ (delta (0 : ℕ)))).comp_clm
        (innerSL ℂ (delta (0 : ℕ)))
  have hm : rankOneE ∈ (compactOps ℕ).set := (mem_compactOps _).mpr hc
  exact subset_closure (StarAlgebra.subset_adjoin ℂ _ (Or.inl hm))
def pTilde (D : Alg ι) := maxOp
  (spElem (spElem (1 : D.Elem) (⟨rankOneE, rankOneE_mem⟩ : N.Elem)) (1 : Q.Elem))
  (1 : Qρ.Elem) * pD (D ⊗ₛ N)
structure Embedding (U : Alg ι) where
  hom : (baseAlg U).Elem →⋆ₐ[ℂ] V.Elem
  faithful : Function.Injective hom

private theorem op_ext_basis {α : Type*} {T S : B α}
    (h : ∀ i j, T (delta i) j = S (delta i) j) : T = S := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  intro i
  ext1
  change T (delta i) = S (delta i)
  exact lp.ext (funext (h i))

private theorem one_tensor_rightLeg {κ : Type} (v : B κ) :
    (1 : B ι) ⊗ₒ v = rightLeg ι v := by
  classical
  apply op_ext_basis
  rintro ⟨i,k⟩ ⟨j,l⟩
  calc
    _ = delta i j * v (delta k) l := tensor_coeff _ _ _ _ _ _
    _ = if i = j then v (delta k) l else 0 := by
      by_cases h : i = j
      · subst j
        simp [delta]
      · simp [delta, h, Ne.symm h]
    _ = _ := ((exists_blockDiag (fun _ : ι => v) ⟨‖v‖, fun _ => le_rfl⟩).choose_spec
      i k j l).symm

theorem psi_mem (U : Alg ι) (v : V.Elem) :
    (rightLeg ι v.val ⊗ₒ (1 : B Γ)) ∈ (baseAlg U).set := by
  have hv : v.val ∈ N.set :=
    subset_closure (StarAlgebra.subset_adjoin ℂ _ (Or.inr v.property))
  rw [← one_tensor_rightLeg]
  exact spatial_generator (spElem (1 : U.Elem) (⟨v.val, hv⟩ : N.Elem)) (1 : Q.Elem)
def psi {U : Alg ι} (e : Embedding U) (x : (baseAlg U).Elem) : (baseAlg U).Elem :=
  ⟨_, psi_mem U (e.hom x)⟩
abbrev Stage (U : Alg ι) (k : ℕ) := Matrix (Fin (2^k)) (Fin (2^k)) (baseAlg U).Elem
def lowIndex (k n : ℕ) : Fin (2^k) := ⟨n % (2^k), Nat.mod_lt _ (by positivity)⟩
def phi {U : Alg ι} (e : Embedding U) (k : ℕ) (x : Stage U k) : Stage U (k+1) :=
  fun i j =>
    let a := x (lowIndex k i.val) (lowIndex k j.val)
    if i.val < 2^k then (if j.val < 2^k then a else 0)
    else if j.val < 2^k then 0 else psi e a
def stagesFrom {U : Alg ι} (e : Embedding U) {k : ℕ} (x : Stage U k) :
    (j : ℕ) → Stage U (k+j)
  | 0 => x
  | j+1 => phi e (k+j) (stagesFrom e x j)

private theorem tensor_one {α β : Type*} : (1 : B α) ⊗ₒ (1 : B β) = 1 := by
  classical
  apply op_ext_basis
  rintro ⟨i,k⟩ ⟨j,l⟩
  rw [tensor_coeff]
  change delta i j * delta k l = delta (i,k) (j,l)
  by_cases hij : j = i <;> by_cases hkl : l = k <;>
    simp [delta, lp.single_apply, Prod.mk.injEq, hij, hkl]

private def psiLeg (D : Alg ι) : V.Elem →⋆ₐ[ℂ] (baseAlg D).Elem := by
  let F (v : V.Elem) : (baseAlg D).Elem := ⟨_, psi_mem D v⟩
  have hF (v : V.Elem) : (F v).val = ((1 : B ι) ⊗ₒ v.val) ⊗ₒ (1 : B Γ) := by
    rw [one_tensor_rightLeg]
  let f : V.Elem →ₗ[ℂ] (baseAlg D).Elem :=
    { toFun := F
      map_add' := by
        intro a b
        apply Subtype.ext
        change (F (a + b)).val = (F a).val + (F b).val
        simp only [hF]
        change (((1 : B ι) ⊗ₒ (a.val + b.val)) ⊗ₒ (1 : B Γ)) =
          ((1 : B ι) ⊗ₒ a.val) ⊗ₒ (1 : B Γ) + ((1 : B ι) ⊗ₒ b.val) ⊗ₒ (1 : B Γ)
        apply op_ext_basis
        rintro ⟨⟨i,k⟩,g⟩ ⟨⟨j,l⟩,h⟩
        simp only [tensor_coeff, add_apply, lp.coeFn_add, Pi.add_apply, mul_add, add_mul]
      map_smul' := by
        intro z a
        apply Subtype.ext
        change (F (z • a)).val = z • (F a).val
        simp only [hF]
        apply op_ext_basis
        rintro ⟨⟨i,k⟩,g⟩ ⟨⟨j,l⟩,h⟩
        change (((1 : B ι) ⊗ₒ (z • a.val)) ⊗ₒ (1 : B Γ)) (delta ((i,k),g)) ((j,l),h) =
          (z • (((1 : B ι) ⊗ₒ a.val) ⊗ₒ (1 : B Γ))) (delta ((i,k),g)) ((j,l),h)
        simp only [tensor_coeff, smul_apply, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul]
        ring }
  have hOne : f 1 = 1 := by
    apply Subtype.ext
    change (F 1).val = 1
    rw [hF]
    exact (congrArg (fun t : B (ι × ℕ) => t ⊗ₒ (1 : B Γ)) tensor_one).trans tensor_one
  have hMul (a b : V.Elem) : f (a * b) = f a * f b := by
    apply Subtype.ext
    change (F (a * b)).val = (F a).val * (F b).val
    simp only [hF, tensor_mul, one_mul]
    rfl
  exact { AlgHom.ofLinearMap f hOne hMul with
          map_star' := by
            intro a
            apply Subtype.ext
            change (F (star a)).val = star (F a).val
            simp only [hF, tensor_star, star_one]
            rfl }

private def doubleMatrix {A : Type*} [Semiring A] [StarRing A] [Algebra ℂ A]
    (n : ℕ) (f : A →⋆ₐ[ℂ] A) :
    Matrix (Fin n) (Fin n) A →⋆ₐ[ℂ] Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) A := by
  let F (x : Matrix (Fin n) (Fin n) A) := Matrix.fromBlocks x 0 0 (x.map f)
  have hmap (x y : Matrix (Fin n) (Fin n) A) : (x*y).map f = x.map f * y.map f := by
    ext i j
    simp [Matrix.mul_apply, map_mul, map_sum]
  have hone : (1 : Matrix (Fin n) (Fin n) A).map f = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  refine { toFun := F
           map_one' := ?_
           map_mul' := ?_
           map_zero' := ?_
           map_add' := ?_
           commutes' := ?_
           map_star' := ?_ }
  · exact (congrArg (Matrix.fromBlocks 1 0 0) hone).trans Matrix.fromBlocks_one
  · intro x y
    simp [F, Matrix.fromBlocks_multiply, hmap]
  · ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [F, Matrix.fromBlocks]
  · intro x y
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [F, Matrix.fromBlocks, map_add]
  · intro z
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [F, Matrix.fromBlocks, Matrix.algebraMap_matrix_apply, apply_ite f, AlgHomClass.commutes]
  · intro x
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [F, Matrix.fromBlocks, Matrix.star_apply, map_star]

private def dyadicEquiv (k : ℕ) : Fin (2^k) ⊕ Fin (2^k) ≃ Fin (2^(k+1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ, Nat.mul_two]))

private theorem phi_reindexed {U : Alg ι} (e : Embedding U) (k : ℕ) (x : Stage U k) :
    Matrix.reindex (dyadicEquiv k) (dyadicEquiv k)
      (doubleMatrix _ ((psiLeg U).comp e.hom) x) = phi e k x := by
  have left (i : Fin (2^k)) : ((dyadicEquiv k) (Sum.inl i)).val = i.val := rfl
  have right (i : Fin (2^k)) : ((dyadicEquiv k) (Sum.inr i)).val = 2^k + i.val := rfl
  have lowLeft (i : Fin (2^k)) : lowIndex k ((dyadicEquiv k) (Sum.inl i)).val = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have lowRight (i : Fin (2^k)) : lowIndex k ((dyadicEquiv k) (Sum.inr i)).val = i := by
    apply Fin.ext
    change (2^k + i.val) % 2^k = i.val
    rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  apply Matrix.ext
  intro i j
  obtain ⟨i,rfl⟩ := (dyadicEquiv k).surjective i
  obtain ⟨j,rfl⟩ := (dyadicEquiv k).surjective j
  rcases i with i | i <;> rcases j with j | j
  all_goals
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, phi]
  · rw [ite_eq_left (show ((dyadicEquiv k) (Sum.inl i)).val < 2^k from i.isLt),
      ite_eq_left (show ((dyadicEquiv k) (Sum.inl j)).val < 2^k from j.isLt), lowLeft, lowLeft]
    rfl
  · rw [ite_eq_left (show ((dyadicEquiv k) (Sum.inl i)).val < 2^k from i.isLt),
      ite_eq_right (show ¬ ((dyadicEquiv k) (Sum.inr j)).val < 2^k by rw [right]; omega)]
    rfl
  · rw [ite_eq_right (show ¬ ((dyadicEquiv k) (Sum.inr i)).val < 2^k by rw [right]; omega),
      ite_eq_left (show ((dyadicEquiv k) (Sum.inl j)).val < 2^k from j.isLt)]
    rfl
  · rw [ite_eq_right (show ¬ ((dyadicEquiv k) (Sum.inr i)).val < 2^k by rw [right]; omega),
      ite_eq_right (show ¬ ((dyadicEquiv k) (Sum.inr j)).val < 2^k by rw [right]; omega), lowRight, lowRight]
    rfl

private def phiHom {U : Alg ι} (e : Embedding U) (k : ℕ) : Stage U k →⋆ₐ[ℂ] Stage U (k+1) :=
  (StarAlgEquiv.ofAlgEquiv (Matrix.reindexAlgEquiv ℂ _ (dyadicEquiv k)) (by
    intro x
    ext i j
    rfl)).toStarAlgHom.comp (doubleMatrix _ ((psiLeg U).comp e.hom))

private theorem phiHom_apply {U : Alg ι} (e : Embedding U) (k : ℕ) (x : Stage U k) :
    phiHom e k x = phi e k x :=
  phi_reindexed e k x

private theorem amp_apply {α : Type} {n : ℕ} (a : Matrix (Fin n) (Fin n) (B α))
    (v : Col n (L2 α)) (i : Fin n) : amp n a v i = ∑ j, a i j (v j) :=
  (exists_amp n a).choose_spec v i

private def ampHom (α : Type) (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) (B α) →⋆ₐ[ℂ] Op (Col n (L2 α)) := by
  let A := CStarMatrix (Fin n) (Fin n) (B α)
  let F (a : A) := amp n (CStarMatrix.ofMatrix.symm a)
  have hF (a : A) (v : Col n (L2 α)) (i : Fin n) :
      F a v i = ∑ j, a i j (v j) := amp_apply _ _ _
  refine { toFun := F
           map_one' := ?_
           map_mul' := ?_
           map_zero' := ?_
           map_add' := ?_
           commutes' := ?_
           map_star' := ?_ }
  · ext1 v
    apply PiLp.ext
    intro i
    rw [hF]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [CStarMatrix.one_apply, hj.symm]
    · simp
  · intro a b
    ext1 v
    apply PiLp.ext
    intro i
    change F (a*b) v i = F a (F b v) i
    simp only [hF, CStarMatrix.mul_apply, sum_apply, mul_apply_eq_comp, map_sum]
    exact Finset.sum_comm
  · ext1 v
    apply PiLp.ext
    intro i
    simp [hF, CStarMatrix.zero_apply]
  · intro a b
    ext1 v
    apply PiLp.ext
    intro i
    change F (a+b) v i = F a v i + F b v i
    simp [hF, Finset.sum_add_distrib]
  · intro c
    ext1 v
    apply PiLp.ext
    intro i
    rw [hF]
    rw [Finset.sum_eq_single i]
    · simp [CStarMatrix.algebraMap_apply, Algebra.algebraMap_eq_smul_one, PiLp.smul_apply]
    · intro j _ hj
      simp [CStarMatrix.algebraMap_apply, hj.symm]
    · simp
  · intro a
    ext1 v
    apply ext_inner_left ℂ
    intro w
    change ⟪w, F (star a) v⟫_ℂ = ⟪w, (F a).adjoint v⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [PiLp.inner_apply, hF, CStarMatrix.star_apply, inner_sum, sum_inner]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      ContinuousLinearMap.adjoint_inner_right (a i j) (w j) (v i)

private theorem squareNorm {α : Type*} {E : α → Type*} [∀ i, NormedAddCommGroup (E i)]
    (x : lp E 2) : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x

private theorem squareSummable {α : Type*} {E : α → Type*} [∀ i, NormedAddCommGroup (E i)]
    (x : lp E 2) : Summable (fun i => ‖x i‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
    (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

private theorem squareMemLp {α : Type*} {E : α → Type*} [∀ i, NormedAddCommGroup (E i)]
    {x : ∀ i, E i} (h : Summable (fun i => ‖x i‖ ^ 2)) : Memℓp x 2 := by
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using h

private def sigmaHilbertEquiv {α : Type*} (β : α → Type*) :
    L2 (Sigma β) ≃ₗᵢ[ℂ] lp (fun i => L2 (β i)) 2 := by
  let slice (x : L2 (Sigma β)) (i : α) : L2 (β i) :=
    ⟨fun j => x ⟨i,j⟩, squareMemLp
      (((summable_sigma_of_nonneg (fun _ => sq_nonneg _)).mp (squareSummable x)).1 i)⟩
  let toFun (x : L2 (Sigma β)) : lp (fun i => L2 (β i)) 2 :=
    ⟨slice x, squareMemLp (by
      simp only [squareNorm]
      exact ((summable_sigma_of_nonneg (fun _ => sq_nonneg _)).mp (squareSummable x)).2)⟩
  let invFun (y : lp (fun i => L2 (β i)) 2) : L2 (Sigma β) :=
    ⟨fun p => y p.1 p.2, squareMemLp ((summable_sigma_of_nonneg (fun _ => sq_nonneg _)).mpr
      ⟨fun i => squareSummable (y i), by simpa only [← squareNorm] using squareSummable y⟩)⟩
  exact { toFun := toFun
          invFun := invFun
          left_inv x := lp.ext (funext fun _ => rfl)
          right_inv y := lp.ext (funext fun _ => lp.ext (funext fun _ => rfl))
          map_add' _ _ := rfl
          map_smul' _ _ := rfl
          norm_map' x := by
            change ‖toFun x‖ = ‖x‖
            have h : ‖toFun x‖ ^ 2 = ‖x‖ ^ 2 := by
              rw [squareNorm, squareNorm]
              change (∑' i, ‖slice x i‖ ^ 2) = ∑' p, ‖x p‖ ^ 2
              simp only [squareNorm]
              exact ((squareSummable x).tsum_sigma' (fun i => squareSummable (slice x i))).symm
            nlinarith [norm_nonneg (toFun x), norm_nonneg x] }

private def mapMatrix {A C : Type*} [Semiring A] [StarRing A] [Algebra ℂ A]
    [Semiring C] [StarRing C] [Algebra ℂ C] (n : ℕ) (f : A →⋆ₐ[ℂ] C) :
    Matrix (Fin n) (Fin n) A →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) C where
  toFun x := x.map f
  map_one' := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  map_mul' x y := by ext i j; simp [Matrix.mul_apply, map_mul, map_sum]
  map_zero' := by ext i j; simp
  map_add' x y := by ext i j; simp [map_add]
  commutes' z := by ext i j; simp [Matrix.algebraMap_matrix_apply, apply_ite f, AlgHomClass.commutes]
  map_star' x := by ext i j; simp [Matrix.star_apply, map_star]

private def stageIterate {U : Alg ι} (e : Embedding U) (k : ℕ) :
    (j : ℕ) → Stage U k →⋆ₐ[ℂ] Stage U (k+j)
  | 0 => StarAlgHom.id ℂ _
  | j+1 => (phiHom e (k+j)).comp (stageIterate e k j)

private theorem stageIterate_apply {U : Alg ι} (e : Embedding U) (k j : ℕ) (x : Stage U k) :
    stageIterate e k j x = stagesFrom e x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change phiHom e (k+j) (stageIterate e k j x) = phi e (k+j) (stagesFrom e x j)
    rw [phiHom_apply, ih]

private def layerSize (k : ℕ) : ℕ → ℕ
  | 0 => 2^k
  | j+1 => 2^(k+j)

private def layerStart (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => 2^(k+j)

private theorem layer_end (k j : ℕ) : layerStart k j + layerSize k j = 2^(k+j) := by
  cases j with
  | zero => simp [layerStart, layerSize]
  | succ j =>
    change 2^(k+j) + 2^(k+j) = 2^((k+j)+1)
    rw [pow_succ, Nat.mul_two]

private theorem exists_layer (k n : ℕ) : ∃ j : ℕ, n < 2^(k+j) :=
  ⟨n, Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left n k))⟩

private def layer (k n : ℕ) := Nat.find (exists_layer k n)

private theorem layer_le_iff (k n j : ℕ) : layer k n ≤ j ↔ n < 2^(k+j) := by
  constructor
  · intro h
    exact (Nat.find_spec (exists_layer k n)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left h k))
  · exact Nat.find_min' (exists_layer k n)

private theorem layer_lower (k n : ℕ) : layerStart k (layer k n) ≤ n := by
  cases hj : layer k n with
  | zero => exact Nat.zero_le n
  | succ j =>
    have hh : ¬ layer k n ≤ j := by omega
    simpa only [layerStart, not_lt] using mt (layer_le_iff k n j).mpr hh

private theorem layer_of_mem (k j n : ℕ) (hl : layerStart k j ≤ n) (hu : n < 2^(k+j)) :
    layer k n = j := by
  apply le_antisymm ((layer_le_iff k n j).mpr hu)
  cases j with
  | zero => exact Nat.zero_le _
  | succ j =>
    have h : ¬ layer k n ≤ j := mt (layer_le_iff k n j).mp (not_lt_of_ge hl)
    omega

private def layerEquiv (k : ℕ) : (Σ j, Fin (layerSize k j)) ≃ ℕ where
  toFun p := layerStart k p.1 + p.2.val
  invFun n := ⟨layer k n, ⟨n - layerStart k (layer k n), by
    have lo := layer_lower k n
    have hi := (layer_le_iff k n (layer k n)).mp le_rfl
    rw [← layer_end] at hi
    omega⟩⟩
  left_inv := by
    rintro ⟨j,i⟩
    have h : layer k (layerStart k j + i.val) = j :=
      layer_of_mem k j _ (Nat.le_add_right _ _) (by
        rw [← layer_end]
        exact Nat.add_lt_add_left i.isLt _)
    apply Sigma.ext h
    apply (Fin.heq_ext_iff (congrArg (layerSize k) h)).mpr
    change layerStart k j + i.val - layerStart k (layer k (layerStart k j + i.val)) = i.val
    rw [h, Nat.add_sub_cancel_left]
  right_inv n := Nat.add_sub_of_le (layer_lower k n)

private def layerMatrix {U : Alg ι} (e : Embedding U) (k : ℕ) :
    (j : ℕ) → Stage U k →⋆ₐ[ℂ]
      Matrix (Fin (layerSize k j)) (Fin (layerSize k j)) (B (BaseIndex ι))
  | 0 => mapMatrix _ (baseAlg U).alg.subtype
  | j+1 => (mapMatrix _ ((baseAlg U).alg.subtype.comp ((psiLeg U).comp e.hom))).comp
      (stageIterate e k j)

abbrev LimitIndex (ι : Type) := ℕ × BaseIndex ι

private def lpCongrRight {J : Type*} {E F : J → Type*}
    [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℂ (E j)]
    [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℂ (F j)]
    (e : ∀ j, E j ≃ₗᵢ[ℂ] F j) : lp E 2 ≃ₗᵢ[ℂ] lp F 2 where
  toFun v := ⟨fun i => e i (v i), squareMemLp (by
    simpa only [LinearIsometryEquiv.norm_map] using squareSummable v)⟩
  invFun v := ⟨fun i => (e i).symm (v i), squareMemLp (by
    simpa only [LinearIsometryEquiv.norm_map] using squareSummable v)⟩
  left_inv v := lp.ext (funext fun i => (e i).symm_apply_apply (v i))
  right_inv v := lp.ext (funext fun i => (e i).apply_symm_apply (v i))
  map_add' x y := lp.ext (funext fun i => map_add (e i) (x i) (y i))
  map_smul' z v := lp.ext (funext fun i => map_smul (e i) z (v i))
  norm_map' v := by
    let w : lp F 2 := ⟨fun i => e i (v i), squareMemLp (by
      simpa only [LinearIsometryEquiv.norm_map] using squareSummable v)⟩
    change ‖w‖ = ‖v‖
    have h : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [squareNorm, squareNorm]
      exact tsum_congr fun i => congrArg (· ^ 2) ((e i).norm_map (v i))
    nlinarith [norm_nonneg w, norm_nonneg v]

private def layerIndexEquiv (α : Type) (k : ℕ) :
    (Σ j, Fin (layerSize k j) × α) ≃ ℕ × α :=
  (Equiv.sigmaProdDistrib _ α).symm.trans ((layerEquiv k).prodCongr (Equiv.refl α))

private def columnsEquiv (α : Type) (n : ℕ) : L2 (Fin n × α) ≃ₗᵢ[ℂ] Col n (L2 α) :=
  (reindex (Equiv.sigmaEquivProd (Fin n) α).symm).trans
    ((sigmaHilbertEquiv (fun _ : Fin n => α)).trans (lpPiLpₗᵢ _ ℂ))

private theorem columnsEquiv_apply {α : Type} {n : ℕ}
    (x : L2 (Fin n × α)) (i : Fin n) (u : α) :
    columnsEquiv α n x i u = x (i,u) :=
  (exists_reindex (Equiv.sigmaEquivProd (Fin n) α).symm).choose_spec x (i,u)

private def layerSpace (α : Type) (k : ℕ) :
    L2 (ℕ × α) ≃ₗᵢ[ℂ] lp (fun j => Col (layerSize k j) (L2 α)) 2 :=
  (reindex (layerIndexEquiv α k).symm).trans
    ((sigmaHilbertEquiv _).trans (lpCongrRight fun j => columnsEquiv α (layerSize k j)))

private theorem layerSpace_apply {α : Type} (k : ℕ) (x : L2 (ℕ × α))
    (j : ℕ) (i : Fin (layerSize k j)) (u : α) :
    layerSpace α k x j i u = x (layerStart k j + i.val,u) := by
  change columnsEquiv α (layerSize k j)
    (sigmaHilbertEquiv _ (reindex (layerIndexEquiv α k).symm x) j) i u = _
  rw [columnsEquiv_apply]
  change reindex (layerIndexEquiv α k).symm x ⟨j,(i,u)⟩ = _
  have h := (exists_reindex (layerIndexEquiv α k).symm).choose_spec x (layerStart k j + i.val,u)
  change reindex (layerIndexEquiv α k).symm x
    ((layerIndexEquiv α k).symm (layerIndexEquiv α k ⟨j,(i,u)⟩)) = _ at h
  rwa [Equiv.symm_apply_apply] at h

private def hilbertSumHom {A J : Type*} [CStarAlgebra A]
    {H : J → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℂ (H j)]
    [∀ j, CompleteSpace (H j)] (f : ∀ j, A →⋆ₐ[ℂ] Op (H j)) :
    A →⋆ₐ[ℂ] Op (lp H 2) := by
  have bound (a : A) (v : lp H 2) (j : J) :
      ‖f j a (v j)‖ ^ 2 ≤ ‖a‖ ^ 2 * ‖v j‖ ^ 2 := by
    have h := (f j a).le_of_opNorm_le (NonUnitalStarAlgHom.norm_apply_le (f j) a) (v j)
    calc
      _ ≤ (‖a‖ * ‖v j‖) ^ 2 := by gcongr
      _ = _ := mul_pow _ _ _
  let vec (a : A) (v : lp H 2) : lp H 2 :=
    ⟨fun j => f j a (v j), squareMemLp (((squareSummable v).mul_left (‖a‖ ^ 2)).of_nonneg_of_le
      (fun _ => sq_nonneg _) (bound a v))⟩
  have vecBound (a : A) (v : lp H 2) : ‖vec a v‖ ≤ ‖a‖ * ‖v‖ := by
    have h : ‖vec a v‖ ^ 2 ≤ (‖a‖ * ‖v‖) ^ 2 := by
      rw [squareNorm, mul_pow, squareNorm v, ← tsum_mul_left]
      exact (squareSummable (vec a v)).tsum_le_tsum (bound a v) ((squareSummable v).mul_left _)
    nlinarith [norm_nonneg (vec a v), mul_nonneg (norm_nonneg a) (norm_nonneg v)]
  let T (a : A) : Op (lp H 2) :=
    ({ toFun := vec a
       map_add' := fun x y => lp.ext (funext fun j => map_add (f j a) (x j) (y j))
       map_smul' := fun z v => lp.ext (funext fun j => map_smul (f j a) z (v j)) } :
      lp H 2 →ₗ[ℂ] lp H 2).mkContinuous ‖a‖ (vecBound a)
  refine { toFun := T
           map_one' := ?_
           map_zero' := ?_
           map_add' := ?_
           map_mul' := ?_
           commutes' := ?_
           map_star' := ?_ }
  · ext1 v
    exact lp.ext (funext fun j => congrArg (fun S : Op (H j) => S (v j)) (map_one (f j)))
  · intro a b
    ext1 v
    exact lp.ext (funext fun j => congrArg (fun S : Op (H j) => S (v j)) (map_mul (f j) a b))
  · ext1 v
    exact lp.ext (funext fun j => congrArg (fun S : Op (H j) => S (v j)) (map_zero (f j)))
  · intro a b
    ext1 v
    exact lp.ext (funext fun j => congrArg (fun S : Op (H j) => S (v j)) (map_add (f j) a b))
  · intro z
    ext1 v
    exact lp.ext (funext fun j => congrArg (fun S : Op (H j) => S (v j)) ((f j).commutes z))
  · intro a
    ext1 v
    apply ext_inner_left ℂ
    intro w
    change ⟪w, T (star a) v⟫_ℂ = ⟪w, (T a).adjoint v⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro j
    change ⟪w j, f j (star a) (v j)⟫_ℂ = ⟪f j a (w j), v j⟫_ℂ
    rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private def layerRepresentation {U : Alg ι} (e : Embedding U) (k j : ℕ) :
    CStarMatrix (Fin (2^k)) (Fin (2^k)) (baseAlg U).Elem →⋆ₐ[ℂ]
      Op (Col (layerSize k j) (L2 (BaseIndex ι))) :=
  (ampHom _ _).comp (CStarMatrix.ofMatrixStarAlgEquiv.toStarAlgHom.comp
    ((layerMatrix e k j).comp CStarMatrix.ofMatrixStarAlgEquiv.symm.toStarAlgHom))

private def thetaModel {U : Alg ι} (e : Embedding U) (k : ℕ) :
    Stage U k →⋆ₐ[ℂ] B (LimitIndex ι) := by
  letI : PartialOrder (baseAlg U).Elem := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (baseAlg U).Elem := CStarAlgebra.spectralOrderedRing _
  exact (layerSpace (BaseIndex ι) k).symm.conjStarAlgEquiv.toStarAlgHom.comp
    ((hilbertSumHom (layerRepresentation e k)).comp CStarMatrix.ofMatrixStarAlgEquiv.toStarAlgHom)

private theorem thetaModel_action {U : Alg ι} (e : Embedding U) (k : ℕ) (x : Stage U k)
    (v : L2 (LimitIndex ι)) (j : ℕ) (i : Fin (layerSize k j)) (u : BaseIndex ι) :
    thetaModel e k x v (layerStart k j + i.val,u) =
      (∑ l, layerMatrix e k j x i l ((layerSpace _ k v) j l)) u := by
  rw [← layerSpace_apply k (thetaModel e k x v)]
  letI : PartialOrder (baseAlg U).Elem := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (baseAlg U).Elem := CStarAlgebra.spectralOrderedRing _
  let S := layerSpace (BaseIndex ι) k
  let A := hilbertSumHom (layerRepresentation e k) (CStarMatrix.ofMatrix x) (S v)
  change (S (S.symm A)) j i u = _
  rw [S.apply_symm_apply]
  exact congrArg (fun z : L2 (BaseIndex ι) => z u) (amp_apply _ _ _)

private theorem layerSpace_delta {α : Type} (k j : ℕ) (i : Fin (layerSize k j)) (u : α) :
    layerSpace α k (delta (layerStart k j + i.val,u)) =
      lp.single 2 j (PiLp.single 2 i (delta u)) := by
  classical
  apply lp.ext
  funext l
  by_cases h : l = j
  · subst l
    rw [lp.single_apply_self]
    apply PiLp.ext
    intro b
    apply lp.ext
    funext v
    rw [layerSpace_apply]
    have hc : layerStart k j + b.val = layerStart k j + i.val ↔ b = i := by
      rw [Nat.add_right_inj]
      exact Fin.val_inj
    by_cases hbi : b = i
    · subst b
      simp [delta, lp.single_apply, Pi.single_apply, Prod.mk.injEq]
    · have hn : b.val ≠ i.val := Fin.val_injective.ne hbi
      simp [delta, lp.single_apply, Pi.single_apply, Prod.mk.injEq, hbi, hn]
  · rw [lp.single_apply_ne _ _ _ h]
    apply PiLp.ext
    intro b
    apply lp.ext
    funext v
    have hne : layerStart k l + b.val ≠ layerStart k j + i.val := fun he =>
      h (congrArg Sigma.fst ((layerEquiv k).injective (a₁ := ⟨l,b⟩) (a₂ := ⟨j,i⟩) he))
    rw [layerSpace_apply]
    simp [delta, lp.single_apply, Prod.mk.injEq, hne]

private theorem thetaModel_same {U : Alg ι} (e : Embedding U) (k : ℕ) (x : Stage U k)
    (j : ℕ) (a b : Fin (layerSize k j)) (u v : BaseIndex ι) :
    thetaModel e k x (delta (layerStart k j + b.val,v)) (layerStart k j + a.val,u) =
      layerMatrix e k j x a b (delta v) u := by
  classical
  rw [thetaModel_action, layerSpace_delta, lp.single_apply_self]
  simp_rw [PiLp.single_apply, apply_ite]
  simp [Finset.sum_ite_eq]

private theorem thetaModel_other {U : Alg ι} (e : Embedding U) (k : ℕ) (x : Stage U k)
    {j l : ℕ} (h : j ≠ l) (a : Fin (layerSize k j)) (b : Fin (layerSize k l))
    (u v : BaseIndex ι) :
    thetaModel e k x (delta (layerStart k l + b.val,v)) (layerStart k j + a.val,u) = 0 := by
  classical
  rw [thetaModel_action, layerSpace_delta, lp.single_apply_ne _ _ _ h]
  simp

private theorem thetaModel_cross {U : Alg ι} (e : Embedding U) (k : ℕ) (x : Stage U k)
    {a b : ℕ} (h : layer k a ≠ layer k b) (u v : BaseIndex ι) :
    thetaModel e k x (delta (b,v)) (a,u) = 0 := by
  let a' := (layerEquiv k).symm a
  let b' := (layerEquiv k).symm b
  have ha : layerStart k a'.1 + a'.2.val = a := (layerEquiv k).apply_symm_apply a
  have hb : layerStart k b'.1 + b'.2.val = b := (layerEquiv k).apply_symm_apply b
  have he := thetaModel_other e k x (show a'.1 ≠ b'.1 from h) a'.2 b'.2 u v
  rw [ha, hb] at he
  exact he

private theorem lowIndex_below (m : ℕ) {a : ℕ} (ha : a < 2^m) :
    (lowIndex m a).val = a :=
  Nat.mod_eq_of_lt ha

private theorem lowIndex_above (m a : ℕ) (ha : 2^m ≤ a) (hb : a < 2^(m+1)) :
    2^m + (lowIndex m a).val = a := by
  have hh : a - 2^m < 2^m := by rw [pow_succ, Nat.mul_two] at hb; omega
  have he := Nat.add_sub_of_le ha
  change 2^m + a % 2^m = a
  conv_lhs =>
    congr
    · skip
    · rw [← he, Nat.add_comm (2^m), Nat.add_mod_right, Nat.mod_eq_of_lt hh]
  exact he

private theorem thetaModel_matches {U : Alg ι} (e : Embedding U) (k : ℕ) (x : Stage U k) :
    ∀ j (a b : Fin (2^(k+j))) u v,
      thetaModel e k x (delta (b.val,v)) (a.val,u) =
        ((stagesFrom e x j a b).val (delta v)) u := by
  intro j
  induction j with
  | zero =>
    intro a b u v
    have h := thetaModel_same e k x 0 a b u v
    rw [layerStart, zero_add, zero_add] at h
    exact h
  | succ j ih =>
    intro a b u v
    change thetaModel e k x (delta (b.val,v)) (a.val,u) =
      ((phi e (k+j) (stagesFrom e x j) a b).val (delta v)) u
    unfold phi
    by_cases ha : a.val < 2^(k+j) <;> by_cases hb : b.val < 2^(k+j)
    · rw [ite_eq_left ha, ite_eq_left hb]
      simpa only [lowIndex_below _ ha, lowIndex_below _ hb] using
        ih (lowIndex (k+j) a.val) (lowIndex (k+j) b.val) u v
    · rw [ite_eq_left ha, ite_eq_right hb]
      exact thetaModel_cross e k x (fun h => hb ((layer_le_iff k _ j).mp
        (h ▸ (layer_le_iff k _ j).mpr ha))) u v
    · rw [ite_eq_right ha, ite_eq_left hb]
      exact thetaModel_cross e k x (fun h => ha ((layer_le_iff k _ j).mp
        (h.symm ▸ (layer_le_iff k _ j).mpr hb))) u v
    · rw [ite_eq_right ha, ite_eq_right hb]
      have h := thetaModel_same e k x (j+1)
        (lowIndex (k+j) a.val) (lowIndex (k+j) b.val) u v
      rw [layerStart, lowIndex_above _ _ (Nat.le_of_not_gt ha) a.isLt,
        lowIndex_above _ _ (Nat.le_of_not_gt hb) b.isLt] at h
      change thetaModel e k x _ _ =
        ((psiLeg U) (e.hom (stageIterate e k j x
          (lowIndex (k+j) a.val) (lowIndex (k+j) b.val)))).val (delta v) u at h
      rw [stageIterate_apply] at h
      exact h

theorem exists_theta {U : Alg ι} (e : Embedding U) {k : ℕ} (x : Stage U k) :
    ∃ T : B (LimitIndex ι), ∀ j (a b : Fin (2^(k+j))) u v,
      T (delta (b.val,v)) (a.val,u) = ((stagesFrom e x j a b).val (delta v)) u :=
  ⟨thetaModel e k x, thetaModel_matches e k x⟩
def theta {U : Alg ι} (e : Embedding U) {k : ℕ} (x : Stage U k) := (exists_theta e x).choose
def simpleLimit {U : Alg ι} (e : Embedding U) (D : Alg ι) := cstarGen
  {T | ∃ (k : ℕ) (x : Stage U k), (∀ i j, (x i j).val ∈ (baseAlg D).set) ∧ T = theta e x}
def ambientLimit {U : Alg ι} (e : Embedding U) := simpleLimit e U

private theorem stagesFrom_shift {U : Alg ι} (e : Embedding U) (k : ℕ) (x : Stage U k)
    (j : ℕ) (a b : Fin (2^(k+1+j))) :
    stagesFrom e (phi e k x) j a b =
      stagesFrom e x (j+1) (a.cast (by congr 1; omega)) (b.cast (by congr 1; omega)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hs : 2^(k+1+j) = 2^(k+(j+1)) := by congr 1; omega
    have hs' : 2^(k+1+(j+1)) = 2^(k+(j+1+1)) := by congr 1; omega
    change phi e (k+1+j) (stagesFrom e (phi e k x) j) a b =
      phi e (k+(j+1)) (stagesFrom e x (j+1)) (a.cast hs') (b.cast hs')
    unfold phi
    have ha : (lowIndex (k+1+j) a.val).cast hs = lowIndex (k+(j+1)) a.val := by
      apply Fin.ext
      exact congrArg (a.val % ·) hs
    have hb : (lowIndex (k+1+j) b.val).cast hs = lowIndex (k+(j+1)) b.val := by
      apply Fin.ext
      exact congrArg (b.val % ·) hs
    have hentry := ih (lowIndex (k+1+j) a.val) (lowIndex (k+1+j) b.val)
    rw [ha, hb] at hentry
    simp only [Fin.val_cast, ← hs]
    split <;> split <;> first | rfl | exact hentry | exact congrArg (psi e) hentry

theorem theta_compatible {U : Alg ι} (e : Embedding U) (k : ℕ) (x : Stage U k) :
    theta e (phi e k x) = theta e x := by
  apply op_ext_basis
  rintro ⟨b,v⟩ ⟨a,u⟩
  let j := a + b
  have hab : j < 2^(k+1+j) :=
    (Nat.lt_two_pow_self (n := j)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  let a' : Fin (2^(k+1+j)) := ⟨a, (Nat.le_add_right a b).trans_lt hab⟩
  let b' : Fin (2^(k+1+j)) := ⟨b, (Nat.le_add_left b a).trans_lt hab⟩
  have hsize : 2^(k+1+j) = 2^(k+(j+1)) := by congr 1; omega
  exact ((exists_theta e (phi e k x)).choose_spec j a' b' u v).trans <|
    (congrArg (fun z : (baseAlg U).Elem => z.val (delta v) u)
      (stagesFrom_shift e k x j a' b')).trans <|
    ((exists_theta e x).choose_spec (j+1) (a'.cast hsize) (b'.cast hsize) u v).symm
theorem theta_embedding {U : Alg ι} (e : Embedding U) (k : ℕ) :
    ∃ f : Stage U k →⋆ₐ[ℂ] B (LimitIndex ι), Function.Injective f ∧ ∀ x, f x = theta e x := by
  refine ⟨thetaModel e k, ?_, ?_⟩
  · intro x y h
    apply Matrix.ext
    intro a b
    apply Subtype.ext
    apply op_ext_basis
    intro v u
    exact (thetaModel_matches e k x 0 a b u v).symm.trans
      ((congrArg (fun T : B (LimitIndex ι) => T (delta (b.val,v)) (a.val,u)) h).trans
        (thetaModel_matches e k y 0 a b u v))
  · intro x
    apply op_ext_basis
    rintro ⟨b,v⟩ ⟨a,u⟩
    let j := a+b
    have h : j < 2^(k+j) :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left j k))
    let i : Fin (2^(k+j)) := ⟨a, (Nat.le_add_right a b).trans_lt h⟩
    let l : Fin (2^(k+j)) := ⟨b, (Nat.le_add_left b a).trans_lt h⟩
    exact (thetaModel_matches e k x j i l u v).trans
      ((exists_theta e x).choose_spec j i l u v).symm
end CloseCStarAlgebras
