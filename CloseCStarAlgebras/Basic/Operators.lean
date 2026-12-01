module

public import Mathlib

/-! # Operators on ℓ²

The Hilbert spaces `L2 ι = ℓ²(ι)`, the bounded operators `B ι`, the standard basis, reindexing,
block diagonal operators and the tensor product of operators.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

open scoped InnerProductSpace ENNReal
abbrev L2 (ι : Type*) := lp (fun _ : ι => ℂ) 2
abbrev B (ι : Type*) := L2 ι →L[ℂ] L2 ι
variable {ι κ μ : Type*}
def delta (i : ι) : L2 ι := by classical exact lp.single 2 i 1

private theorem norm_sq_l2 (x : L2 ι) : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x

private theorem summable_sq_l2 (x : L2 ι) : Summable (fun i => ‖x i‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
    (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

private theorem mem_l2 {f : ι → ℂ} (h : Summable (fun i => ‖f i‖ ^ 2)) :
    Memℓp f 2 := by
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using h

private def reindexVector (e : ι ≃ κ) (x : L2 ι) : L2 κ :=
  ⟨fun j => x (e.symm j), mem_l2 (e.symm.summable_iff.mpr (summable_sq_l2 x))⟩

theorem exists_reindex (e : ι ≃ κ) :
    ∃ R : L2 ι ≃ₗᵢ[ℂ] L2 κ, ∀ x i, (R x) (e i) = x i := by
  refine ⟨{ toFun := reindexVector e
            invFun := reindexVector e.symm
            left_inv := ?_
            right_inv := ?_
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            norm_map' := ?_ }, ?_⟩
  · intro x
    apply lp.ext
    funext i
    exact congrArg x (e.symm_apply_apply i)
  · intro x
    apply lp.ext
    funext i
    exact congrArg x (e.apply_symm_apply i)
  · intro x
    change ‖reindexVector e x‖ = ‖x‖
    have hsq : ‖reindexVector e x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_l2, norm_sq_l2]
      exact e.symm.tsum_eq (fun i : ι => ‖x i‖ ^ 2)
    nlinarith [norm_nonneg (reindexVector e x), norm_nonneg x]
  · intro x i
    exact congrArg x (e.symm_apply_apply i)

def reindex (e : ι ≃ κ) := (exists_reindex e).choose
def conjEquiv (e : ι ≃ κ) := (reindex e).conjStarAlgEquiv
def UniformBound (U : ι → B κ) := ∃ C : ℝ, ∀ i, ‖U i‖ ≤ C

private def slice (x : L2 (ι × κ)) (i : ι) : L2 κ :=
  ⟨fun k => x (i, k), mem_l2
    (((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp (summable_sq_l2 x)).1 i)⟩

private theorem summable_slice_sq (x : L2 (ι × κ)) :
    Summable (fun i => ‖slice x i‖ ^ 2) := by
  simp only [norm_sq_l2]
  exact ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp (summable_sq_l2 x)).2

private theorem tsum_slice_sq (x : L2 (ι × κ)) : (∑' i, ‖slice x i‖ ^ 2) = ‖x‖ ^ 2 := by
  simp only [norm_sq_l2]
  exact ((summable_sq_l2 x).tsum_prod' fun i => summable_sq_l2 (slice x i)).symm

open Classical in
private theorem delta_apply (i j : ι) :
    delta i j = (if i = j then 1 else 0 : ℂ) := by
  classical
  by_cases h : i = j
  · subst j
    simp [delta]
  · rw [ite_eq_right h, delta, lp.single_apply_ne _ _ _ (Ne.symm h)]

open Classical in
private theorem slice_delta (i j : ι) (k : κ) :
    slice (delta (i,k)) j = if i = j then delta k else 0 := by
  classical
  apply lp.ext
  funext l
  by_cases h : i = j <;> simp [h, slice, delta_apply, Prod.mk.injEq]

private def mkBlock (U : ι → B κ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, ‖U i‖ ≤ C) :
    {D : B (ι × κ) // ‖D‖ ≤ C} := by
  have bound (x : L2 (ι × κ)) (i : ι) :
      ‖U i (slice x i)‖ ^ 2 ≤ C ^ 2 * ‖slice x i‖ ^ 2 := by
    have hle := (U i).le_of_opNorm_le (h i) (slice x i)
    calc
      _ ≤ (C * ‖slice x i‖) ^ 2 := by gcongr
      _ = _ := mul_pow _ _ _
  let F (x : L2 (ι × κ)) : L2 (ι × κ) :=
    ⟨fun p => U p.1 (slice x p.1) p.2, mem_l2
      ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
        ⟨fun i => summable_sq_l2 (U i (slice x i)), by
          simp only [← norm_sq_l2]
          exact ((summable_slice_sq x).mul_left (C ^ 2)).of_nonneg_of_le
            (fun _ => sq_nonneg _) (bound x)⟩)⟩
  have hF (x : L2 (ι × κ)) : ‖F x‖ ≤ C * ‖x‖ := by
    have hs : ‖F x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
      rw [← tsum_slice_sq (F x), mul_pow, ← tsum_slice_sq x, ← tsum_mul_left]
      exact (summable_slice_sq (F x)).tsum_le_tsum (bound x)
        ((summable_slice_sq x).mul_left _)
    nlinarith [norm_nonneg (F x), mul_nonneg hC (norm_nonneg x)]
  let f : L2 (ι × κ) →ₗ[ℂ] L2 (ι × κ) :=
    { toFun := F
      map_add' := fun x y => lp.ext (funext fun p => by
        change U p.1 (slice (x + y) p.1) p.2 = (U p.1 (slice x p.1) + U p.1 (slice y p.1)) p.2
        rw [show slice (x + y) p.1 = slice x p.1 + slice y p.1 from rfl, map_add])
      map_smul' := fun c x => lp.ext (funext fun p => by
        change U p.1 (slice (c • x) p.1) p.2 = (c • U p.1 (slice x p.1)) p.2
        rw [show slice (c • x) p.1 = c • slice x p.1 from rfl, map_smul]) }
  exact ⟨f.mkContinuous C hF, f.mkContinuous_norm_le hC hF⟩

private theorem mkBlock_apply (U : ι → B κ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i, ‖U i‖ ≤ C) (x : L2 (ι × κ)) (i : ι) (k : κ) :
    (mkBlock U C hC h).val x (i,k) = U i (slice x i) k := rfl

open Classical in
theorem exists_blockDiag (U : ι → B κ) (h : UniformBound U) :
    ∃ D : B (ι × κ), ∀ i k j l, D (delta (i,k)) (j,l) =
      if @Eq ι i j then U i (delta k) l else 0 := by
  classical
  obtain ⟨C, hC⟩ := h
  refine ⟨(mkBlock U (max C 0) (le_max_right _ _) (fun i => (hC i).trans (le_max_left _ _))).val,
    ?_⟩
  intro i k j l
  rw [mkBlock_apply, slice_delta]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij]

def blockDiag (U : ι → B κ) (h : UniformBound U) := (exists_blockDiag U h).choose
def rightLeg (ι : Type*) (b : B κ) : B (ι × κ) :=
  blockDiag (fun _ => b) ⟨‖b‖, fun _ => le_rfl⟩
def leftLeg (κ : Type*) (a : B ι) : B (ι × κ) :=
  conjEquiv (Equiv.prodComm κ ι) (rightLeg κ a)
def opTensor (a : B ι) (b : B κ) := leftLeg κ a * rightLeg ι b
scoped infixr:72 " ⊗ₒ " => opTensor
private theorem op_ext_delta {T S : B ι} (h : ∀ i, T (delta i) = S (delta i)) :
    T = S := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  intro i
  ext1
  exact h i

private theorem blockDiag_eq_mkBlock (U : ι → B κ) (h : UniformBound U)
    (C : ℝ) (hC : 0 ≤ C) (hU : ∀ i, ‖U i‖ ≤ C) :
    blockDiag U h = (mkBlock U C hC hU).val := by
  classical
  apply op_ext_delta
  rintro ⟨i, k⟩
  apply lp.ext
  funext p
  obtain ⟨j, l⟩ := p
  change (exists_blockDiag U h).choose (delta (i,k)) (j,l) = _
  rw [(exists_blockDiag U h).choose_spec, mkBlock_apply, slice_delta]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij]

private theorem blockDiag_slice (U : ι → B κ) (h : UniformBound U)
    (x : L2 (ι × κ)) (i : ι) :
    slice (blockDiag U h x) i = U i (slice x i) := by
  obtain ⟨C, hC⟩ := (show ∃ C : ℝ, ∀ i, ‖U i‖ ≤ C from h)
  rw [blockDiag_eq_mkBlock U h (max C 0) (le_max_right _ _)
    (fun j => (hC j).trans (le_max_left _ _))]
  rfl

private theorem norm_block_le (U : ι → B κ) (h : UniformBound U)
    (C : ℝ) (hC : 0 ≤ C) (hU : ∀ i, ‖U i‖ ≤ C) : ‖blockDiag U h‖ ≤ C := by
  rw [blockDiag_eq_mkBlock U h C hC hU]
  exact (mkBlock U C hC hU).property

private def pureTensor (x : L2 ι) (y : L2 κ) : L2 (ι × κ) :=
  ⟨fun p => x p.1 * y p.2, mem_l2 <| by
    simp only [norm_mul, mul_pow]
    apply (summable_prod_of_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).mpr
    refine ⟨fun i => (summable_sq_l2 y).mul_left (‖x i‖ ^ 2), ?_⟩
    simp only [tsum_mul_left, ← norm_sq_l2]
    exact (summable_sq_l2 x).mul_right _⟩

private theorem slice_pureTensor (x : L2 ι) (y : L2 κ) (i : ι) :
    slice (pureTensor x y) i = x i • y := rfl

private theorem norm_pureTensor (x : L2 ι) (y : L2 κ) :
    ‖pureTensor x y‖ = ‖x‖ * ‖y‖ := by
  have hs : ‖pureTensor x y‖ ^ 2 = (‖x‖ * ‖y‖) ^ 2 := by
    rw [← tsum_slice_sq (pureTensor x y), mul_pow]
    simp only [slice_pureTensor, lp.norm_const_smul (by norm_num : (2 : ℝ≥0∞) ≠ 0),
      mul_pow, tsum_mul_right, ← norm_sq_l2]
  nlinarith [norm_nonneg (pureTensor x y), mul_nonneg (norm_nonneg x) (norm_nonneg y)]

private theorem norm_delta (i : ι) : ‖delta i‖ = 1 := by
  classical
  simp [delta, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]

theorem norm_blockDiag (U : ι → B κ) (h : UniformBound U) :
    ‖blockDiag U h‖ = ⨆ i, ‖U i‖ := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hempty =>
    let := hempty
    rw [iSup_of_empty', Real.sSup_empty]
    exact le_antisymm (norm_block_le U h 0 le_rfl (fun i => isEmptyElim i)) (norm_nonneg _)
  | inr hnonempty =>
    let := hnonempty
    have hb : BddAbove (Set.range fun i => ‖U i‖) := by
      obtain ⟨C, hC⟩ := h
      exact ⟨C, fun _ ⟨i, hi⟩ => hi ▸ hC i⟩
    have hle (i : ι) : ‖U i‖ ≤ ⨆ j, ‖U j‖ := le_ciSup hb i
    refine le_antisymm (norm_block_le U h _ ((norm_nonneg _).trans (hle (Classical.choice hnonempty))) hle) ?_
    apply ciSup_le
    intro i
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro y
    have hs (z : L2 (ι × κ)) : ‖slice z i‖ ≤ ‖z‖ := by
      have hsq : ‖slice z i‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [← tsum_slice_sq z]
        exact (summable_slice_sq z).le_tsum i (fun j _ => sq_nonneg _)
      nlinarith [norm_nonneg (slice z i), norm_nonneg z]
    let z := pureTensor (delta i) y
    have hzi : slice z i = y := by simp [z, slice_pureTensor, delta_apply]
    calc
      ‖U i y‖ = ‖slice (blockDiag U h z) i‖ := by rw [blockDiag_slice, hzi]
      _ ≤ ‖blockDiag U h z‖ := hs _
      _ ≤ ‖blockDiag U h‖ * ‖z‖ := (blockDiag U h).le_opNorm z
      _ = _ := by rw [norm_pureTensor, norm_delta, one_mul]
theorem blockDiag_mul (U V : ι → B κ) (hU : UniformBound U) (hV : UniformBound V)
    (h : UniformBound (fun i => U i * V i)) :
    blockDiag U hU * blockDiag V hV = blockDiag _ h := by
  ext1 x
  apply lp.ext
  funext p
  obtain ⟨i, k⟩ := p
  change slice (blockDiag U hU (blockDiag V hV x)) i k = slice (blockDiag _ h x) i k
  rw [blockDiag_slice, blockDiag_slice, blockDiag_slice]
  rfl
private theorem inner_delta_left (i : ι) (x : L2 ι) : ⟪delta i, x⟫_ℂ = x i := by
  classical
  rw [delta, lp.inner_single_left]
  simp [RCLike.inner_apply]

private theorem star_coeff (T : B ι) (i j : ι) :
    (star T) (delta i) j = star (T (delta j) i) := by
  rw [← inner_delta_left, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_delta_left]
  rfl

theorem blockDiag_star (U : ι → B κ) (h : UniformBound U)
    (hs : UniformBound (fun i => star (U i))) :
    star (blockDiag U h) = blockDiag _ hs := by
  classical
  apply op_ext_delta
  rintro ⟨i, k⟩
  apply lp.ext
  funext p
  obtain ⟨j, l⟩ := p
  rw [star_coeff]
  change star ((exists_blockDiag U h).choose (delta (j,l)) (i,k)) =
    (exists_blockDiag (fun i => star (U i)) hs).choose (delta (i,k)) (j,l)
  rw [(exists_blockDiag U h).choose_spec, (exists_blockDiag _ hs).choose_spec]
  by_cases hij : i = j
  · subst j
    simpa using (star_coeff (U i) k l).symm
  · simp [hij, Ne.symm hij]
theorem blockDiag_unitary (U : ι → unitary (B κ)) (h : UniformBound (fun i => (U i).val)) :
    blockDiag _ h ∈ unitary (B (ι × κ)) := by
  let V (i : ι) := (U i : B κ)
  have hs : UniformBound (fun i => star (V i)) := by
    obtain ⟨C, hC⟩ := h
    refine ⟨C, fun i => ?_⟩
    change ‖star (U i : B κ)‖ ≤ C
    simpa only [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.norm_map] using hC i
  have h₁ (i : ι) : star (V i) * V i = 1 := (U i).property.1
  have h₂ (i : ι) : V i * star (V i) = 1 := (U i).property.2
  refine ⟨?_, ?_⟩
  · change star (blockDiag V h) * blockDiag V h = 1
    rw [blockDiag_star V h hs]
    ext1 x
    apply lp.ext
    funext p
    obtain ⟨i, k⟩ := p
    change slice (blockDiag _ hs (blockDiag V h x)) i k = slice x i k
    rw [blockDiag_slice, blockDiag_slice, ← mul_apply_eq_comp, h₁]
    rfl
  · change blockDiag V h * star (blockDiag V h) = 1
    rw [blockDiag_star V h hs]
    ext1 x
    apply lp.ext
    funext p
    obtain ⟨i, k⟩ := p
    change slice (blockDiag V h (blockDiag _ hs x)) i k = slice x i k
    rw [blockDiag_slice, blockDiag_slice, ← mul_apply_eq_comp, h₂]
    rfl
private theorem reindex_pureTensor_swap (x : L2 ι) (y : L2 κ) :
    reindex (Equiv.prodComm ι κ) (pureTensor x y) = pureTensor y x := by
  apply lp.ext
  funext p
  obtain ⟨k,i⟩ := p
  have h := (exists_reindex (Equiv.prodComm ι κ)).choose_spec (pureTensor x y) (i,k)
  change reindex (Equiv.prodComm ι κ) (pureTensor x y) (k,i) = x i * y k at h
  exact h.trans (mul_comm _ _)

private theorem rightLeg_pureTensor (b : B κ) (x : L2 ι) (y : L2 κ) :
    rightLeg ι b (pureTensor x y) = pureTensor x (b y) := by
  apply lp.ext
  funext p
  obtain ⟨i,k⟩ := p
  change slice (rightLeg ι b (pureTensor x y)) i k = _
  have hs : slice (rightLeg ι b (pureTensor x y)) i = b (slice (pureTensor x y) i) :=
    blockDiag_slice (fun _ => b) _ _ _
  rw [hs, slice_pureTensor, map_smul]
  rfl

private theorem leftLeg_pureTensor (a : B ι) (x : L2 ι) (y : L2 κ) :
    leftLeg κ a (pureTensor x y) = pureTensor (a x) y := by
  rw [← reindex_pureTensor_swap y x, leftLeg, conjEquiv,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply,
    rightLeg_pureTensor, reindex_pureTensor_swap]

private theorem tensor_pureTensor (a : B ι) (b : B κ) (x : L2 ι) (y : L2 κ) :
    (a ⊗ₒ b) (pureTensor x y) = pureTensor (a x) (b y) := by
  change leftLeg κ a (rightLeg ι b (pureTensor x y)) = _
  rw [rightLeg_pureTensor, leftLeg_pureTensor]

private theorem pureTensor_delta (i : ι) (k : κ) :
    pureTensor (delta i) (delta k) = delta (i,k) := by
  classical
  apply lp.ext
  funext p
  obtain ⟨j,l⟩ := p
  change delta i j * delta k l = delta (i,k) (j,l)
  by_cases h : i = j <;> by_cases h' : k = l <;> simp [delta_apply, h, h', Prod.mk.injEq]

theorem tensor_mul (a c : B ι) (b d : B κ) :
    (a ⊗ₒ b) * (c ⊗ₒ d) = (a*c) ⊗ₒ (b*d) := by
  apply op_ext_delta
  rintro ⟨i,k⟩
  rw [← pureTensor_delta, mul_apply_eq_comp, tensor_pureTensor,
    tensor_pureTensor, tensor_pureTensor]
  rfl
private theorem rightLeg_star (α : Type*) (b : B κ) :
    star (rightLeg α b) = rightLeg α (star b) :=
  blockDiag_star _ _ _

theorem tensor_star (a : B ι) (b : B κ) : star (a ⊗ₒ b) = star a ⊗ₒ star b := by
  have hleft : star (leftLeg κ a) = leftLeg κ (star a) := by
    rw [leftLeg, leftLeg, ← map_star, rightLeg_star]
  rw [opTensor, star_mul, rightLeg_star, hleft, opTensor]
  apply op_ext_delta
  rintro ⟨i,k⟩
  rw [← pureTensor_delta, mul_apply_eq_comp, mul_apply_eq_comp,
    leftLeg_pureTensor, rightLeg_pureTensor, rightLeg_pureTensor, leftLeg_pureTensor]
private theorem norm_rightLeg_le (α : Type*) (b : B κ) : ‖rightLeg α b‖ ≤ ‖b‖ :=
  norm_block_le _ _ _ (norm_nonneg _) (fun _ => le_rfl)

theorem tensor_norm (a : B ι) (b : B κ) : ‖a ⊗ₒ b‖ = ‖a‖ * ‖b‖ := by
  have hleft : ‖leftLeg κ a‖ ≤ ‖a‖ := by
    rw [leftLeg, (NonUnitalStarAlgHom.isometry (conjEquiv (Equiv.prodComm κ ι))
      (conjEquiv (Equiv.prodComm κ ι)).injective).norm_map_of_map_zero
        (map_zero _) (rightLeg κ a)]
    exact norm_rightLeg_le _ _
  refine le_antisymm ((norm_mul_le _ _).trans (mul_le_mul hleft (norm_rightLeg_le ι b) (norm_nonneg _) (norm_nonneg _))) ?_
  by_cases ha : ‖a‖ = 0
  · simp [ha]
  have ha' : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha)
  have hxy (x : L2 ι) (y : L2 κ) :
      ‖a x‖ * ‖b y‖ ≤ (‖a ⊗ₒ b‖ * ‖y‖) * ‖x‖ := by
    have h := (a ⊗ₒ b).le_opNorm (pureTensor x y)
    rw [tensor_pureTensor, norm_pureTensor, norm_pureTensor] at h
    convert h using 1
    ring
  have hy (y : L2 κ) : ‖a‖ * ‖b y‖ ≤ ‖a ⊗ₒ b‖ * ‖y‖ := by
    by_cases hby : ‖b y‖ = 0
    · rw [hby, mul_zero]
      positivity
    have hby' : 0 < ‖b y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hby)
    rw [← le_div_iff₀ hby']
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hby').mpr (hxy x y)
  rw [mul_comm, ← le_div_iff₀ ha']
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  rw [div_mul_eq_mul_div, le_div_iff₀ ha', mul_comm ‖b y‖]
  exact hy y
theorem tensor_coeff (a : B ι) (b : B κ) (i j : ι) (k l : κ) :
    (a ⊗ₒ b) (delta (i,k)) (j,l) = a (delta i) j * b (delta k) l := by
  rw [← pureTensor_delta, tensor_pureTensor]
  rfl

end CloseCStarAlgebras
