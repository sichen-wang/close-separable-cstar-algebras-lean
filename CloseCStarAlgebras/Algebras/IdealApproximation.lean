module

public import CloseCStarAlgebras.Algebras.Split
import CloseCStarAlgebras.Basic.Lemmas
import CloseCStarAlgebras.FreeGroup.Amenability
import Mathlib.Data.Matrix.Composition

/-! # Approximation property of the common ideal

The common ideal `I0 = A ⊗ 𝒦(L)` has the completely bounded approximation property with constant
one: finite-rank complete contractions of `A`, applied entrywise to compressions of `I0` to finite
blocks of coordinates, approximate the identity of `I0` (Remark 3.5).
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

open Filter TopologicalSpace
open scoped Pointwise InnerProductSpace Topology
open scoped ENNReal ComplexOrder

private theorem basis_ext {ι : Type*} {T S : B ι}
    (h : ∀ i j, T (delta i) j = S (delta i) j) : T = S := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  intro i
  ext1
  exact lp.ext (funext (h i))

open Classical in
private theorem block_coeff {ι κ : Type*} (U : ι → B κ) (h : UniformBound U)
    (i j : ι) (k l : κ) :
    blockDiag U h (delta (i, k)) (j, l) = if i = j then U i (delta k) l else 0 :=
  (exists_blockDiag U h).choose_spec i k j l

private theorem block_one {ι κ : Type*} (h : UniformBound (fun _ : ι => (1 : B κ))) :
    blockDiag _ h = 1 := by
  classical
  apply basis_ext
  rintro ⟨i, k⟩ ⟨j, l⟩
  rw [block_coeff]
  change (if i = j then delta k l else 0) = delta (i, k) (j, l)
  by_cases hij : i = j <;> by_cases hkl : k = l <;>
    simp [delta, lp.single_apply, Prod.mk.injEq, hij, hkl, Ne.symm]

open Classical in
private theorem right_coeff {ι κ : Type*} (T : B κ) (i j : ι) (k l : κ) :
    rightLeg ι T (delta (i, k)) (j, l) = if i = j then T (delta k) l else 0 :=
  block_coeff _ _ i j k l

private def rightAmplification {κ : Type*} (ι : Type*) : B κ →⋆ₐ[ℂ] B (ι × κ) where
  toFun := rightLeg ι
  map_zero' := by
    classical
    apply basis_ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    rw [right_coeff]
    simp
  map_add' T S := by
    classical
    apply basis_ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    change rightLeg ι (T + S) (delta (i,k)) (j,l) =
      rightLeg ι T (delta (i,k)) (j,l) + rightLeg ι S (delta (i,k)) (j,l)
    rw [right_coeff, right_coeff, right_coeff]
    by_cases h : i = j <;> simp [h, add_apply]
  map_one' := block_one _
  map_mul' T S := (blockDiag_mul _ _ _ _ _).symm
  map_star' T := (blockDiag_star _ _ _).symm
  commutes' a := by
    classical
    apply basis_ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    rw [right_coeff]
    by_cases h : i = j <;> by_cases hkl : k = l <;>
      simp [h, hkl, Ne.symm, Algebra.algebraMap_eq_smul_one,
        smul_apply, delta, lp.single_apply, Prod.mk.injEq]

open Classical in
private theorem delta_coord {ι : Type*} (i j : ι) :
    (delta i : L2 ι) j = if i = j then 1 else 0 := by
  classical
  simp [delta, lp.single_apply, Pi.single_apply, eq_comm]

private theorem op_ext_basis {ι κ : Type*} {S T : L2 ι →L[ℂ] L2 κ}
    (h : ∀ i, S (delta i) = T (delta i)) : S = T := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  intro i
  ext1
  exact h i

private theorem norm_delta_split {ι : Type*} (i : ι) : ‖delta i‖ = 1 := by
  classical
  simp [delta, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]

private theorem inner_delta_split {ι : Type*} (i : ι) (x : L2 ι) :
    ⟪delta i, x⟫_ℂ = x i := by
  classical
  simp [delta, lp.inner_single_left]

private def matrixUnit {ι : Type*} (i j : ι) : B ι :=
  InnerProductSpace.rankOne ℂ (delta i) (delta j)

private theorem matrixUnit_norm {ι : Type*} (i j : ι) : ‖matrixUnit i j‖ = 1 := by
  simp [matrixUnit, norm_delta_split]

private theorem matrixUnit_apply {ι : Type*} (i j : ι) (x : L2 ι) :
    matrixUnit i j x = x j • delta i := by
  simp [matrixUnit, inner_delta_split]

private def cutoff {ι : Type*} (s : Finset ι) : B ι :=
  ∑ i ∈ s, matrixUnit i i

private theorem cutoff_apply {ι : Type*} (s : Finset ι) (x : L2 ι) :
    cutoff s x = ∑ i ∈ s, x i • delta i := by
  simp [cutoff, matrixUnit_apply]

open Classical in
private theorem cutoff_coord {ι : Type*} (s : Finset ι) (x : L2 ι) (i : ι) :
    cutoff s x i = if i ∈ s then x i else 0 := by
  rw [cutoff_apply, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, delta_coord, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq', eq_comm]

private theorem cutoff_tendsto {ι : Type*} (x : L2 ι) :
    Tendsto (fun s : Finset ι => cutoff s x) atTop (𝓝 x) := by
  classical
  have h := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x
  change Tendsto (fun s : Finset ι => ∑ i ∈ s, lp.single 2 i (x i)) atTop (𝓝 x) at h
  convert h using 1
  funext s
  rw [cutoff_apply]
  congr 1
  funext i
  rw [delta, ← lp.single_smul, smul_eq_mul, mul_one]

private theorem cutoff_error_le {ι : Type*} (s : Finset ι) (x : L2 ι) :
    ‖(1 - cutoff s) x‖ ≤ ‖x‖ := by
  classical
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro i
  rw [sub_apply, one_apply_eq_self]
  change ‖x i - cutoff s x i‖ ≤ ‖x i‖
  by_cases h : i ∈ s <;> simp [cutoff_coord, h]

private theorem cutoff_compact_tendsto {ι : Type*} (b : B ι) (hb : IsCompactOperator b) :
    Tendsto (fun s : Finset ι => cutoff s * b) atTop (𝓝 b) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hK := hb.isCompact_closure_image_closedBall 1
  obtain ⟨cs, -, hcs, hcover⟩ := hK.finite_cover_balls (show 0 < ε / 4 by positivity)
  have h : ∀ᶠ s : Finset ι in atTop, ∀ y ∈ cs, ‖(1 - cutoff s) y‖ < ε / 4 := by
    apply hcs.eventually_all.2
    intro y hy
    have hy := (Metric.tendsto_nhds.mp (cutoff_tendsto y)) _ (show 0 < ε / 4 by positivity)
    filter_upwards [hy] with s hs
    simpa only [sub_apply, one_apply_eq_self, ← dist_eq_norm, dist_comm y] using hs
  filter_upwards [h] with s hs
  rw [dist_eq_norm, norm_sub_rev,
    show b - cutoff s * b = (1 - cutoff s) * b by rw [sub_mul, one_mul]]
  have hnorm : ‖(1 - cutoff s) * b‖ ≤ ε / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity : 0 ≤ ε / 2)
    intro x hx
    have hx' : x ∈ Metric.closedBall (0 : L2 ι) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx.le
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcover (subset_closure ⟨x, hx', rfl⟩))
    have hsub := cutoff_error_le s (b x - y)
    rw [map_sub] at hsub
    have hy' := hs y hy
    rw [Metric.mem_ball, dist_eq_norm] at hxy
    change ‖b x - y‖ < ε / 4 at hxy
    have htri := norm_le_norm_add_norm_sub ((1 - cutoff s) y) ((1 - cutoff s) (b x))
    rw [norm_sub_rev] at htri
    change ‖(1 - cutoff s) (b x)‖ ≤ ε / 2
    linarith
  linarith

private theorem square_sum {ι : Type*} (x : L2 ι) :
    ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x

private theorem square_summable {ι : Type*} (x : L2 ι) : Summable (fun i => ‖x i‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
    (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

private def restrictL2 {ι κ : Type*} (e : ι ↪ κ) : L2 κ →L[ℂ] L2 ι := by
  let R (x : L2 κ) : L2 ι := ⟨fun i => x (e i), by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
      show Summable (fun i => ‖x (e i)‖ ^ 2) from (square_summable x).comp_injective e.injective⟩
  let f : L2 κ →ₗ[ℂ] L2 ι :=
    { toFun := R
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine f.mkContinuous 1 fun x => ?_
  change ‖R x‖ ≤ 1 * ‖x‖
  rw [one_mul]
  have hs : ‖R x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [square_sum, square_sum]
    exact Summable.tsum_le_tsum_of_inj e e.injective (fun _ _ => sq_nonneg _)
      (fun _ => le_rfl) (square_summable (R x)) (square_summable x)
  nlinarith [norm_nonneg (R x), norm_nonneg x]

private theorem restrictL2_apply {ι κ : Type*} (e : ι ↪ κ) (x : L2 κ) (i : ι) :
    restrictL2 e x i = x (e i) := rfl

private theorem restrictL2_adjoint_delta {ι κ : Type*} (e : ι ↪ κ) (i : ι) :
    (restrictL2 e).adjoint (delta i) = delta (e i) := by
  apply ext_inner_right ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left, inner_delta_split, inner_delta_split,
    restrictL2_apply]

private def fiberEmb {ι κ : Type*} (j : κ) : ι ↪ ι × κ :=
  ⟨fun i => (i,j), fun _ _ h => congrArg Prod.fst h⟩

private def fiberEntry {ι κ : Type*} (j k : κ) (T : B (ι × κ)) : B ι :=
  (restrictL2 (fiberEmb j)).comp (T.comp (restrictL2 (fiberEmb k)).adjoint)

private theorem fiberEntry_basis {ι κ : Type*} (j k : κ) (T : B (ι × κ)) (a c : ι) :
    fiberEntry j k T (delta a) c = T (delta (a,k)) (c,j) := by
  rw [fiberEntry, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    restrictL2_adjoint_delta, restrictL2_apply]
  rfl

private def leftAmplification {ι : Type*} (κ : Type*) : B ι →⋆ₐ[ℂ] B (ι × κ) :=
  (conjEquiv (Equiv.prodComm κ ι)).toStarAlgHom.comp (rightAmplification κ)

private theorem tensor_to_I0 {a : B G} {b : B KIndex}
    (ha : a ∈ A.set) (hb : IsCompactOperator b) : a ⊗ₒ b ∈ I0.set := by
  apply NonUnitalStarSubalgebra.le_topologicalClosure
  exact NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨a,ha,b,(mem_compactOps b).mpr hb,rfl⟩

private theorem matrixUnit_compact {ι : Type*} (i j : ι) :
    IsCompactOperator (matrixUnit i j) := by
  rw [matrixUnit, InnerProductSpace.rankOne_def, ← ContinuousLinearMap.toSpanSingleton_comp]
  exact (isCompactOperator_of_locallyCompactSpace_rng
    (ContinuousLinearMap.toSpanSingleton ℂ (delta i))).comp_clm (innerSL ℂ (delta j))

private theorem cutoff_norm_le {ι : Type*} (S : Finset ι) : ‖cutoff S‖ ≤ 1 := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound (cutoff S) zero_le_one
  intro x
  rw [one_mul]
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro i
  rw [cutoff_coord]
  split <;> simp

private theorem matrixUnit_star {ι : Type*} (i j : ι) : star (matrixUnit i j) = matrixUnit j i := by
  rw [matrixUnit, ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
  rfl

private theorem cutoff_star {ι : Type*} (S : Finset ι) : star (cutoff S) = cutoff S := by
  unfold cutoff
  have he := map_sum (starAddEquiv : B ι ≃+ B ι) (fun i => matrixUnit i i) S
  change star (∑ i ∈ S, matrixUnit i i) = _ at he
  rw [he]
  exact Finset.sum_congr rfl (fun i _ => matrixUnit_star i i)

private theorem cutoff_sandwich_compact {ι : Type*} {b : B ι} (hb : IsCompactOperator b) :
    Tendsto (fun S : Finset ι => cutoff S * b * cutoff S) atTop (𝓝 b) := by
  have h₁ := cutoff_compact_tendsto b hb
  have h₂ : Tendsto (fun S : Finset ι => b * cutoff S) atTop (𝓝 b) := by
    have hb' := (mem_compactOps (star b)).mp
      (star_mem ((mem_compactOps b).mpr hb : b ∈ (compactOps ι).alg))
    have hcont : Continuous (star : B ι → B ι) :=
      (starₗᵢ (𝕜 := ℂ) (E := B ι)).continuous
    simpa only [Function.comp_def, star_mul, star_star, cutoff_star] using
      (hcont.tendsto (star b)).comp (cutoff_compact_tendsto (star b) hb')
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp h₁) (ε/2) (by positivity),
    (Metric.tendsto_nhds.mp h₂) (ε/2) (by positivity)] with S hS hS'
  rw [dist_eq_norm] at hS hS' ⊢
  have he : cutoff S * b * cutoff S - b =
      (cutoff S * b - b) * cutoff S + (b * cutoff S - b) := by
    rw [sub_mul, sub_add_sub_cancel]
  rw [he]
  calc
    _ ≤ ‖(cutoff S * b - b) * cutoff S‖ + ‖b * cutoff S - b‖ := norm_add_le _ _
    _ ≤ ‖cutoff S * b - b‖ + ‖b * cutoff S - b‖ := by
      gcongr
      exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (cutoff_norm_le S))
    _ < ε := by linarith

private def idealCutoff (S : Finset KIndex) : B HIndex := (1 : B G) ⊗ₒ cutoff S

private theorem idealCutoff_norm (S : Finset KIndex) : ‖idealCutoff S‖ ≤ 1 := by
  rw [idealCutoff, tensor_norm]
  exact (mul_le_mul ContinuousLinearMap.norm_id_le (cutoff_norm_le S) (norm_nonneg _)
    zero_le_one).trans_eq (one_mul _)

private def idealCompress (S : Finset KIndex) : B HIndex →L[ℂ] B HIndex :=
  ((ContinuousLinearMap.mul ℂ (B HIndex)).flip (idealCutoff S)).comp
    ((ContinuousLinearMap.mul ℂ (B HIndex)) (idealCutoff S))

private theorem idealCompress_apply (S : Finset KIndex) (x : B HIndex) :
    idealCompress S x = idealCutoff S * x * idealCutoff S := rfl

private theorem idealCompress_bound (S : Finset KIndex) (x : B HIndex) :
    ‖idealCompress S x‖ ≤ ‖x‖ := by
  rw [idealCompress_apply]
  refine (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (idealCutoff_norm S)).trans ?_)
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (idealCutoff_norm S))

private def cutoffConvergence : Submodule ℂ (B HIndex) where
  carrier := {x | Tendsto (fun S : Finset KIndex => idealCompress S x) atTop (𝓝 x)}
  zero_mem' := by simp only [Set.mem_setOf_eq, map_zero]; exact tendsto_const_nhds
  add_mem' := by
    intro x y hx hy
    change Tendsto (fun S => idealCompress S (x+y)) atTop (𝓝 (x+y))
    simpa only [map_add] using (Filter.Tendsto.add hx hy)
  smul_mem' := by
    intro a x hx
    change Tendsto (fun S => idealCompress S (a • x)) atTop (𝓝 (a • x))
    simpa only [map_smul] using (Filter.Tendsto.const_smul hx a)

private theorem cutoffConvergence_closed :
    IsClosed (cutoffConvergence : Set (B HIndex)) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  change Tendsto (fun S : Finset KIndex => idealCompress S x) atTop (𝓝 x)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y,hy,hyx⟩ := (Metric.mem_closure_iff.mp hx) (ε/4) (by positivity)
  have h : Tendsto (fun S : Finset KIndex => idealCompress S y) atTop (𝓝 y) := hy
  filter_upwards [(Metric.tendsto_nhds.mp h) (ε/2) (by positivity)] with S hS
  have hd : dist (idealCompress S x) (idealCompress S y) ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact idealCompress_bound S _
  calc
    dist (idealCompress S x) x ≤ dist (idealCompress S x) (idealCompress S y) +
        dist (idealCompress S y) y + dist y x := by
      exact (dist_triangle _ (idealCompress S y) _).trans
        (by linarith [dist_triangle (idealCompress S y) y x])
    _ < ε := by linarith [dist_comm x y]

private theorem idealCompress_tendsto {x : B HIndex} (hx : x ∈ I0.set) :
    Tendsto (fun S : Finset KIndex => idealCompress S x) atTop (𝓝 x) := by
  rw [I0, spatialIdeal_dense] at hx
  have h : x ∈ cutoffConvergence :=
    closure_minimal (Submodule.span_le.mpr ?_) cutoffConvergence_closed hx
  · exact h
  · rintro _ ⟨a,_,b,hb,rfl⟩
    let L : B KIndex →L[ℂ] B HIndex :=
      ((ContinuousLinearMap.mul ℂ (B HIndex)) (leftLeg KIndex a)).comp
        ((rightAmplification G).toAlgHom.toLinearMap.mkContinuous 1 (fun x => by
          rw [one_mul]
          exact NonUnitalStarAlgHom.norm_apply_le (rightAmplification G).toNonUnitalStarAlgHom x))
    have hL (y : B KIndex) : L y = a ⊗ₒ y := rfl
    change Tendsto (fun S : Finset KIndex => idealCompress S (a ⊗ₒ b)) atTop (𝓝 (a ⊗ₒ b))
    simp_rw [idealCompress_apply, idealCutoff, tensor_mul, one_mul, mul_one, ← hL]
    exact (L.continuous.tendsto _).comp (cutoff_sandwich_compact ((mem_compactOps b).mp hb))

private def fiberEntryCLM {ι κ : Type*} (j k : κ) : B (ι × κ) →L[ℂ] B ι :=
  ((restrictL2 (fiberEmb j)).postcomp (σ := RingHom.id ℂ) (L2 ι)).comp
    (((restrictL2 (fiberEmb k)).adjoint).precomp (σ := RingHom.id ℂ) (L2 (ι × κ)))

private theorem fiberEntryCLM_apply {ι κ : Type*} (j k : κ) (T : B (ι × κ)) :
    fiberEntryCLM j k T = fiberEntry j k T := rfl

private theorem fiberEntry_tensor {ι κ : Type*} (j k : κ) (a : B ι) (b : B κ) :
    fiberEntry j k (a ⊗ₒ b) = b (delta k) j • a := by
  apply op_ext_basis
  intro i
  apply lp.ext
  funext m
  rw [fiberEntry_basis, tensor_coeff, smul_apply]
  change a (delta i) m * b (delta k) j = b (delta k) j * a (delta i) m
  exact mul_comm _ _

private theorem fiberEntry_I0 (j k : KIndex) (x : B HIndex) (hx : x ∈ I0.set) :
    fiberEntry j k x ∈ A.set := by
  let f := fiberEntryCLM (ι := G) j k
  change f x ∈ A.set
  refine closure_minimal ?_ (A.closed.preimage f.continuous)
    ((spatialIdeal_dense A (compactOps KIndex)).le hx)
  intro y hy
  refine Submodule.span_induction (p := fun y _ => f y ∈ A.set) ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    change fiberEntry j k (a ⊗ₒ b) ∈ A.set
    rw [fiberEntry_tensor]
    exact SMulMemClass.smul_mem _ ha
  · rw [map_zero]; exact A.alg.zero_mem
  · intro y z _ _ hy hz
    rw [map_add]; exact A.alg.add_mem hy hz
  · intro z y _ hy
    rw [map_smul]; exact SMulMemClass.smul_mem z hy

private theorem matrixUnit_mul {ι : Type*} [DecidableEq ι] (i j k l : ι) :
    matrixUnit i j * matrixUnit k l = if j = k then matrixUnit i l else 0 := by
  change (InnerProductSpace.rankOne ℂ (delta i) (delta j)).comp
        (InnerProductSpace.rankOne ℂ (delta k) (delta l)) = _
  rw [InnerProductSpace.rankOne_comp_rankOne, inner_delta_split, delta_coord]
  by_cases h : j = k
  · subst k
    simp [matrixUnit]
  · simp [h, Ne.symm h, matrixUnit]

private def tensorLeft {ι κ : Type*} (b : B κ) : B ι →L[ℂ] B (ι × κ) :=
  ((ContinuousLinearMap.mul ℂ (B (ι × κ))).flip (rightLeg ι b)).comp
    ((leftAmplification κ : B ι →⋆ₐ[ℂ] B (ι × κ)).toAlgHom.toLinearMap.mkContinuous 1
      (fun x => by
        rw [one_mul]
        exact NonUnitalStarAlgHom.norm_apply_le
          (leftAmplification κ : B ι →⋆ₐ[ℂ] B (ι × κ)).toNonUnitalStarAlgHom x))

private theorem tensorLeft_apply {ι κ : Type*} (a : B ι) (b : B κ) :
    tensorLeft b a = a ⊗ₒ b := rfl

private def assemble (S : Finset KIndex) (X : CStarMatrix S S A.Elem) : B HIndex :=
  ∑ i : S, ∑ j : S, (X i j).val ⊗ₒ matrixUnit i.val j.val

private theorem assemble_mem (S : Finset KIndex) (X : CStarMatrix S S A.Elem) :
    assemble S X ∈ I0.set := by
  exact I0.alg.sum_mem (fun i _ =>
    I0.alg.sum_mem (fun j _ => tensor_to_I0 (X i j).property (matrixUnit_compact i.val j.val)))

private theorem assemble_mul (S : Finset KIndex) (X Y : CStarMatrix S S A.Elem) :
    assemble S (X*Y) = assemble S X * assemble S Y := by
  classical
  calc
    _ = ∑ i : S, ∑ l : S, ∑ j : S,
        ((X i j).val * (Y j l).val) ⊗ₒ matrixUnit i.val l.val := by
      unfold assemble
      simp only [CStarMatrix.mul_apply, ← tensorLeft_apply]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      change tensorLeft (matrixUnit i.val l.val) ((A.alg.subtype) (∑ j, X i j * Y j l)) = _
      simp only [map_sum, map_mul]
      rfl
    _ = ∑ i : S, ∑ j : S, ∑ l : S,
        ((X i j).val * (Y j l).val) ⊗ₒ matrixUnit i.val l.val := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := by
      symm
      unfold assemble
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      simp only [Finset.mul_sum, tensor_mul, matrixUnit_mul]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        have hk' : (j : KIndex) ≠ k.val := fun e => hk (Subtype.ext e.symm)
        simp [hk', opTensor,
          show rightLeg G (0 : B KIndex) = 0 from map_zero (rightAmplification G)]
      · simp

private def assembleHom (S : Finset KIndex) : CStarMatrix S S A.Elem →⋆ₙₐ[ℂ] I0.Elem where
  toFun X := ⟨assemble S X, assemble_mem S X⟩
  map_zero' := by
    apply Subtype.ext
    simp only [assemble, CStarMatrix.zero_apply, ZeroMemClass.coe_zero,
      ← tensorLeft_apply, map_zero, Finset.sum_const_zero]
  map_add' X Y := by
    apply Subtype.ext
    change assemble S (X+Y) = assemble S X + assemble S Y
    simp only [assemble, CStarMatrix.add_apply, AddMemClass.coe_add,
      ← tensorLeft_apply, map_add, Finset.sum_add_distrib]
  map_smul' a X := by
    apply Subtype.ext
    change assemble S (a • X) = a • assemble S X
    simp only [assemble, CStarMatrix.smul_apply, SetLike.val_smul, ← tensorLeft_apply, map_smul,
      Finset.smul_sum]
  map_mul' X Y := Subtype.ext (assemble_mul S X Y)
  map_star' X := by
    apply Subtype.ext
    change assemble S (star X) = star (assemble S X)
    let f : B HIndex ≃+ B HIndex := starAddEquiv
    have h : star (assemble S X) = ∑ i : S, ∑ j : S,
        star ((X i j).val ⊗ₒ matrixUnit i.val j.val) := by
      change f (assemble S X) = _
      unfold assemble
      rw [map_sum f]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_sum f]
      rfl
    rw [h]
    simp only [assemble, CStarMatrix.star_apply, StarMemClass.coe_star, tensor_star,
      matrixUnit_star]
    exact Finset.sum_comm

private theorem assemble_entry (S : Finset KIndex) (X : CStarMatrix S S A.Elem) (i j : S) :
    fiberEntry i.val j.val (assemble S X) = (X i j).val := by
  classical
  change fiberEntryCLM i.val j.val (assemble S X) = _
  simp only [assemble, map_sum, fiberEntryCLM_apply, fiberEntry_tensor,
    matrixUnit_apply, lp.coeFn_smul, Pi.smul_apply, delta_coord, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      have hk' : j.val ≠ k.val := fun eq => hk (Subtype.ext eq.symm)
      rw [ite_eq_right hk', zero_mul]
      exact zero_smul ℂ ((X i k).val : B G)
    · simp
  · intro l _ hl
    have hl' : l.val ≠ i.val := fun eq => hl (Subtype.ext eq)
    apply Finset.sum_eq_zero
    intro k _
    rw [ite_eq_right hl', mul_zero]
    exact zero_smul ℂ ((X l k).val : B G)
  · simp

private theorem assemble_injective (S : Finset KIndex) : Function.Injective (assembleHom S) := by
  intro X Y h
  apply CStarMatrix.ext
  intro i j
  apply Subtype.ext
  calc
    _ = fiberEntry i.val j.val (assemble S X) := (assemble_entry S X i j).symm
    _ = fiberEntry i.val j.val (assemble S Y) :=
      congrArg (fun x : I0.Elem => fiberEntry i.val j.val x.val) h
    _ = _ := assemble_entry S Y i j

private def extractBlock (S : Finset KIndex) : I0.Elem →ₗ[ℂ] CStarMatrix S S A.Elem where
  toFun x := CStarMatrix.ofMatrix fun i j =>
    ⟨fiberEntry i.val j.val x.val, fiberEntry_I0 i.val j.val _ x.property⟩
  map_add' x y := by
    apply CStarMatrix.ext
    intro i j
    apply Subtype.ext
    exact map_add (fiberEntryCLM i.val j.val) x.val y.val
  map_smul' c x := by
    apply CStarMatrix.ext
    intro i j
    apply Subtype.ext
    exact map_smul (fiberEntryCLM i.val j.val) c x.val

private theorem idealCutoff_star (S : Finset KIndex) : star (idealCutoff S) = idealCutoff S := by
  rw [idealCutoff, tensor_star, star_one, cutoff_star]

open Classical in
private theorem idealCutoff_delta (S : Finset KIndex) (g : G) (k : KIndex) :
    idealCutoff S (delta (g,k)) = if k ∈ S then delta (g,k) else 0 := by
  apply lp.ext
  funext ⟨h,j⟩
  change idealCutoff S (delta (g,k)) (h,j) = _
  rw [idealCutoff, tensor_coeff, one_apply_eq_self, cutoff_coord]
  by_cases hk : k ∈ S <;> by_cases hj : j ∈ S <;>
    by_cases he : k = j <;> simp_all [delta_coord, Prod.mk.injEq]

open Classical in
private theorem idealCutoff_coord (S : Finset KIndex) (x : L2 HIndex) (h : G) (j : KIndex) :
    idealCutoff S x (h,j) = if j ∈ S then x (h,j) else 0 := by
  rw [← inner_delta_split]
  have h :
      ⟪delta (h,j), idealCutoff S x⟫_ℂ = ⟪(star (idealCutoff S)) (delta (h,j)), x⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_left (idealCutoff S) x (delta (h,j))).symm
  rw [h, idealCutoff_star, idealCutoff_delta]
  by_cases hS : j ∈ S <;> simp [hS, inner_delta_split]

private theorem assemble_outside (S : Finset KIndex) (X : CStarMatrix S S A.Elem)
    (g h : G) (k j : KIndex) (hS : ¬(k ∈ S ∧ j ∈ S)) :
    assemble S X (delta (g,k)) (h,j) = 0 := by
  classical
  unfold assemble
  simp only [sum_apply, lp.coeFn_sum, Finset.sum_apply, tensor_coeff, matrixUnit_apply,
    lp.coeFn_smul, Pi.smul_apply, delta_coord, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  by_cases hb : b.val = k
  · have ha : a.val ≠ j := fun ha =>
      hS ⟨hb ▸ b.property, ha ▸ a.property⟩
    simp [hb, ha]
  · simp [Ne.symm hb]

private theorem assemble_extract (S : Finset KIndex) (x : I0.Elem) :
    (assembleHom S (extractBlock S x)).val = idealCompress S x.val := by
  classical
  change assemble S (extractBlock S x) = idealCutoff S * x.val * idealCutoff S
  apply basis_ext
  rintro ⟨g,k⟩ ⟨h,j⟩
  rw [mul_apply_eq_comp, mul_apply_eq_comp, idealCutoff_coord, idealCutoff_delta]
  by_cases hk : k ∈ S <;> by_cases hj : j ∈ S
  · rw [if_pos hk, if_pos hj]
    have he := congrArg (fun z : B G => z (delta g) h)
      (assemble_entry S (extractBlock S x) ⟨j,hj⟩ ⟨k,hk⟩)
    change fiberEntry j k (assemble S (extractBlock S x)) (delta g) h =
      fiberEntry j k x.val (delta g) h at he
    rw [fiberEntry_basis, fiberEntry_basis] at he
    exact he
  · simp [hk, hj, assemble_outside S _ g h k j]
  · simp [hk, hj, assemble_outside S _ g h k j]
  · simp [hk, hj, assemble_outside S _ g h k j]

private def flattenStarMatrix {I J D : Type*} [Fintype I] [Fintype J] [CStarAlgebra D] :
    CStarMatrix I I (CStarMatrix J J D) ≃⋆ₐ[ℂ] CStarMatrix (I × J) (I × J) D := by
  classical
  exact
    { toFun := fun X => CStarMatrix.ofMatrix (fun i j => X i.1 j.1 i.2 j.2)
      invFun := fun X => CStarMatrix.ofMatrix (fun i j => CStarMatrix.ofMatrix (fun a b =>
        X (i,a) (j,b)))
      left_inv := by intro X; rfl
      right_inv := by intro X; rfl
      map_add' := by intro X Y; rfl
      map_smul' := by intro c X; rfl
      map_star' := by intro X; rfl
      map_mul' := by
        intro X Y
        exact (Matrix.compRingEquiv I J D).map_mul
          (show Matrix I I (Matrix J J D) from X)
          (show Matrix I I (Matrix J J D) from Y) }

private def reindexStarMatrix {I J D : Type*} [Fintype I] [Fintype J] [CStarAlgebra D]
    (e : I ≃ J) : CStarMatrix I I D ≃⋆ₐ[ℂ] CStarMatrix J J D := by
  classical
  exact CStarMatrix.reindexₐ ℂ D e

private theorem amp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℕ) (x : Matrix (Fin n) (Fin n) (Op E)) (v : Col n E) (i : Fin n) :
    (amp n x v) i = ∑ j, x i j (v j) :=
  (exists_amp n x).choose_spec v i

private def ampHom (ι : Type*) (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) (B ι) →⋆ₙₐ[ℂ] Op (Col n (L2 ι)) where
  toFun M := amp n (CStarMatrix.ofMatrix.symm M)
  map_zero' := by
    ext1 v
    apply PiLp.ext
    intro i
    simp [amp_apply]
  map_add' M N := by
    ext1 v
    apply PiLp.ext
    intro i
    simp [amp_apply, CStarMatrix.add_apply, Finset.sum_add_distrib]
  map_smul' z M := by
    ext1 v
    apply PiLp.ext
    intro i
    simp [amp_apply, CStarMatrix.smul_apply, Finset.smul_sum]
  map_mul' M N := by
    ext1 v
    apply PiLp.ext
    intro i
    simp only [mul_apply_eq_comp, amp_apply, CStarMatrix.ofMatrix_symm_apply,
      CStarMatrix.mul_apply, sum_apply, map_sum]
    exact Finset.sum_comm
  map_star' M := by
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
    intro x y
    simp only [PiLp.inner_apply, amp_apply, CStarMatrix.ofMatrix_symm_apply,
      CStarMatrix.star_apply, sum_inner, inner_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact ContinuousLinearMap.adjoint_inner_left (M i j) (y j) (x i)

private theorem ampHom_injective (ι : Type*) (n : ℕ) : Function.Injective (ampHom ι n) := by
  intro M N h
  apply CStarMatrix.ext
  intro i j
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun T : Op (Col n (L2 ι)) => (T (PiLp.single 2 j v)) i) h
  change (amp n (CStarMatrix.ofMatrix.symm M) (PiLp.single 2 j v)) i =
    (amp n (CStarMatrix.ofMatrix.symm N) (PiLp.single 2 j v)) i at hv
  rw [amp_apply, amp_apply] at hv
  classical
  have hsingle (Q : CStarMatrix (Fin n) (Fin n) (B ι)) :
      (∑ k, Q i k ((show Col n (L2 ι) from PiLp.single 2 j v) k)) = Q i j v := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  exact (hsingle M).symm.trans (hv.trans (hsingle N))

private def diagonalAmp {ι : Type*} (n : ℕ) (u : B ι) : Op (Col n (L2 ι)) :=
  amp n (Matrix.diagonal fun _ => u)

private theorem diagonalAmp_apply {ι : Type*} {n : ℕ} (u : B ι)
    (v : Col n (L2 ι)) (i : Fin n) : (diagonalAmp n u v) i = u (v i) := by
  rw [diagonalAmp, amp_apply]
  classical
  simp only [Matrix.diagonal_apply]
  calc
    _ = ∑ j : Fin n, if i = j then u (v j) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp
    _ = _ := by simp

private theorem diagonalAmp_norm {ι : Type*} (n : ℕ) (u : B ι) :
    ‖diagonalAmp n u‖ ≤ ‖u‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [diagonalAmp_apply, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    (u.le_opNorm (v i))

private theorem amp_conjugation {ι : Type*} (n : ℕ) (w : B ι)
    (p : Matrix (Fin n) (Fin n) (B ι)) :
    amp n (fun i j => w * p i j * star w) =
      diagonalAmp n w * amp n p * diagonalAmp n (star w) := by
  ext1 v
  apply PiLp.ext
  intro i
  change (amp n _ v) i = (diagonalAmp n w (amp n p (diagonalAmp n (star w) v))) i
  rw [amp_apply n (fun i j => w * p i j * star w) v i, diagonalAmp_apply, amp_apply, map_sum]
  simp only [mul_apply_eq_comp, diagonalAmp_apply]

private local instance (D : NAlg ι) : PartialOrder D.Elem := CStarAlgebra.spectralOrder D.Elem
private local instance (D : NAlg ι) : StarOrderedRing D.Elem :=
  CStarAlgebra.spectralOrderedRing D.Elem
private local instance (D : Alg ι) : PartialOrder D.Elem := CStarAlgebra.spectralOrder D.Elem
private local instance (D : Alg ι) : StarOrderedRing D.Elem :=
  CStarAlgebra.spectralOrderedRing D.Elem

set_option maxHeartbeats 650000 in
private theorem concrete_matrix_norm {D : Type*} [NonUnitalCStarAlgebra D]
    [PartialOrder D] [StarOrderedRing D] {ι : Type*} {n : ℕ}
    (f : D →⋆ₙₐ[ℂ] B ι) (hf : Function.Injective f)
    (X : CStarMatrix (Fin n) (Fin n) D) :
    ‖amp n (fun i j => f (X i j))‖ = ‖X‖ := by
  let q := CStarMatrix.mapₙₐ (n := Fin n) f
  have hq : Function.Injective q := CStarMatrix.map_injective hf
  let g : CStarMatrix (Fin n) (Fin n) D →⋆ₙₐ[ℂ] Op (Col n (L2 ι)) :=
    (ampHom ι n).comp q
  have hg : Function.Injective g := by
    intro M N h
    apply hq
    apply ampHom_injective ι n
    exact h
  change ‖g X‖ = ‖X‖
  exact NonUnitalStarAlgHom.norm_map g hg X

private theorem ideal_matrix_norm {n : ℕ} (X : CStarMatrix (Fin n) (Fin n) I0.Elem) :
    ‖amp n (fun i j => (X i j).val)‖ = ‖X‖ :=
  concrete_matrix_norm (NonUnitalStarSubalgebraClass.subtype I0.alg) Subtype.val_injective X

private theorem reduced_matrix_norm {n : ℕ} (X : CStarMatrix (Fin n) (Fin n) A.Elem) :
    ‖amp n (fun i j => (X i j).val)‖ = ‖X‖ :=
  concrete_matrix_norm A.alg.subtype.toNonUnitalStarAlgHom Subtype.val_injective X

private theorem entrywise_contracts_fin {n : ℕ}
    (φ : A.Elem →ₗ[ℂ] A.Elem) (hφ : CBBound (X := A.set) (fun x => (φ x).val) 1)
    (X : CStarMatrix (Fin n) (Fin n) A.Elem) : ‖X.map φ‖ ≤ ‖X‖ := by
  calc
    _ = ‖amp n (fun i j => (φ (X i j)).val)‖ := (reduced_matrix_norm (X.map φ)).symm
    _ ≤ ‖amp n (fun i j => (X i j).val)‖ :=
      (hφ.2 n (CStarMatrix.ofMatrix.symm X)).trans_eq (one_mul _)
    _ = _ := reduced_matrix_norm X

private abbrev FlatSize (n : ℕ) (S : Finset KIndex) := Fintype.card (Fin n × S)

private def flattenBlock (n : ℕ) (S : Finset KIndex) :
    CStarMatrix (Fin n) (Fin n) (CStarMatrix S S A.Elem) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (FlatSize n S)) (Fin (FlatSize n S)) A.Elem :=
  (flattenStarMatrix (I := Fin n) (J := ↥S) (D := A.Elem)).trans
    (reindexStarMatrix (D := A.Elem) (Fintype.equivFin (Fin n × S)))

private theorem flattenBlock_map {n : ℕ} (S : Finset KIndex)
    (φ : A.Elem →ₗ[ℂ] A.Elem) (X : CStarMatrix (Fin n) (Fin n) (CStarMatrix S S A.Elem)) :
    flattenBlock n S (X.map (fun Y : CStarMatrix S S A.Elem => Y.map φ)) =
      (flattenBlock n S X).map φ := by
  apply CStarMatrix.ext
  intro i j
  rfl

private theorem flattenBlock_norm {n : ℕ} (S : Finset KIndex)
    (X : CStarMatrix (Fin n) (Fin n) (CStarMatrix S S A.Elem)) :
    ‖flattenBlock n S X‖ = ‖X‖ := by
  classical
  let e := flattenBlock n S
  exact NonUnitalStarAlgHom.norm_map e.toStarAlgHom.toNonUnitalStarAlgHom e.injective X

private theorem entrywise_contracts {n : ℕ} (S : Finset KIndex)
    (φ : A.Elem →ₗ[ℂ] A.Elem) (hφ : CBBound (X := A.set) (fun x => (φ x).val) 1)
    (X : CStarMatrix (Fin n) (Fin n) (CStarMatrix S S A.Elem)) :
    ‖X.map (fun Y : CStarMatrix S S A.Elem => Y.map φ)‖ ≤ ‖X‖ := by
  calc
    _ = ‖flattenBlock n S (X.map (fun Y : CStarMatrix S S A.Elem => Y.map φ))‖ :=
      (flattenBlock_norm S _).symm
    _ = ‖(flattenBlock n S X).map φ‖ := congrArg norm (flattenBlock_map S φ X)
    _ ≤ ‖flattenBlock n S X‖ := entrywise_contracts_fin φ hφ _
    _ = _ := flattenBlock_norm S X

private theorem finite_block_cb (S : Finset KIndex) (φ : A.Elem →ₗ[ℂ] A.Elem)
    (hφ : CBBound (X := A.set) (fun x => (φ x).val) 1) :
    CBBound (X := I0.set) (fun x => (assembleHom S ((extractBlock S x).map φ)).val) 1 := by
  classical
  refine ⟨zero_le_one, ?_⟩
  intro n x
  let X : CStarMatrix (Fin n) (Fin n) I0.Elem := CStarMatrix.ofMatrix x
  let Bx : CStarMatrix (Fin n) (Fin n) (CStarMatrix S S A.Elem) := X.map (extractBlock S)
  let f := CStarMatrix.mapₙₐ (n := Fin n) (assembleHom S)
  have hf : Function.Injective f := CStarMatrix.map_injective (assemble_injective S)
  have hfNorm (M : CStarMatrix (Fin n) (Fin n) (CStarMatrix S S A.Elem)) :
      ‖f M‖ = ‖M‖ := NonUnitalStarAlgHom.norm_map f hf M
  have hs : ‖f Bx‖ ≤ ‖X‖ := by
    rw [← ideal_matrix_norm (f Bx), ← ideal_matrix_norm X]
    have he : (fun i j => ((f Bx) i j).val) =
        (fun i j => idealCutoff S * (x i j).val * star (idealCutoff S)) := by
      funext i j
      change (assembleHom S (extractBlock S (x i j))).val = _
      rw [assemble_extract, idealCompress_apply, idealCutoff_star]
    rw [he, amp_conjugation n (idealCutoff S) (fun i j => (x i j).val)]
    have hp : ‖diagonalAmp n (idealCutoff S)‖ ≤ 1 :=
      (diagonalAmp_norm n _).trans (idealCutoff_norm S)
    rw [idealCutoff_star]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hp).trans ?_)
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hp)
  rw [one_mul]
  calc
    _ = ‖f (Bx.map (fun Y : CStarMatrix S S A.Elem => Y.map φ))‖ :=
      ideal_matrix_norm _
    _ = ‖Bx.map (fun Y : CStarMatrix S S A.Elem => Y.map φ)‖ := hfNorm _
    _ ≤ ‖Bx‖ := entrywise_contracts S φ hφ Bx
    _ = ‖f Bx‖ := (hfNorm Bx).symm
    _ ≤ ‖X‖ := hs
    _ = _ := (ideal_matrix_norm X).symm

private theorem assembled_norm_bound (S : Finset KIndex) (Y : CStarMatrix S S A.Elem)
    {d : ℝ} (h : ∀ i j : S, ‖Y i j‖ ≤ d) :
    ‖assemble S Y‖ ≤ (S.card : ℝ)^2 * d := by
  rw [assemble]
  calc
    _ ≤ ∑ i : S, ‖∑ j : S, (Y i j).val ⊗ₒ matrixUnit i.val j.val‖ := norm_sum_le _ _
    _ ≤ ∑ i : S, ∑ j : S, d := by
      apply Finset.sum_le_sum
      intro i _
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [tensor_norm, matrixUnit_norm, mul_one]
      exact h i j
    _ = _ := by simp [pow_two, mul_assoc]

set_option maxHeartbeats 800000 in
private theorem stable_ideal_cmap : HasCMAP I0 := by
  classical
  intro F ε hε
  have hev : ∀ᶠ S : Finset KIndex in atTop, ∀ x ∈ F,
      dist (idealCompress S x.val) x.val < ε/2 := by
    apply F.eventually_all.2
    intro x _
    exact (Metric.tendsto_nhds.mp (idealCompress_tendsto x.property)) _ (by positivity)
  obtain ⟨S,hS⟩ := hev.exists
  let d : ℝ := ε / (2 * ((S.card : ℝ)^2 + 1))
  have hd : 0 < d := by dsimp [d]; positivity
  let L : Finset A.Elem :=
    (F.product ((Finset.univ : Finset S).product (Finset.univ : Finset S))).image
      (fun p => extractBlock S p.1 p.2.1 p.2.2)
  obtain ⟨φ,hφdim,hcb,hφ⟩ := deCanniereHaagerup L d hd
  let φ' : A.Elem →ₗ[ℂ] A.Elem := φ
  let φS : CStarMatrix S S A.Elem →ₗ[ℂ] CStarMatrix S S A.Elem :=
    CStarMatrix.mapₗ φ'
  let aS : CStarMatrix S S A.Elem →ₗ[ℂ] I0.Elem := LinearMap.ofClass (assembleHom S)
  let ψ : I0.Elem →ₗ[ℂ] I0.Elem := aS.comp (φS.comp (extractBlock S))
  refine ⟨ψ, ?_, finite_block_cb S φ' hcb, ?_⟩
  · letI : FiniteDimensional ℂ (LinearMap.range φ') := hφdim
    letI : FiniteDimensional ℂ (↥S → LinearMap.range φ') :=
      FiniteDimensional.finiteDimensional_pi' ℂ (fun _ : ↥S => ↥(LinearMap.range φ'))
    letI : FiniteDimensional ℂ (Matrix S S (LinearMap.range φ')) :=
      FiniteDimensional.finiteDimensional_pi' ℂ (fun _ : ↥S => ↥S → ↥(LinearMap.range φ'))
    let e : CStarMatrix S S (LinearMap.range φ') ≃ₗ[ℂ] Matrix S S (LinearMap.range φ') :=
      (CStarMatrix.ofMatrixₗ (R := ℂ)).symm
    letI : FiniteDimensional ℂ (CStarMatrix S S (LinearMap.range φ')) :=
      FiniteDimensional.of_injective e.toLinearMap e.injective
    let g : CStarMatrix S S (LinearMap.range φ') →ₗ[ℂ] I0.Elem :=
      aS.comp (CStarMatrix.mapₗ (LinearMap.range φ').subtype)
    have hle : LinearMap.range ψ ≤ LinearMap.range g := by
      rintro _ ⟨x,rfl⟩
      refine ⟨CStarMatrix.ofMatrix (fun i j =>
        ⟨φ' (extractBlock S x i j), ⟨extractBlock S x i j,rfl⟩⟩), rfl⟩
    letI : FiniteDimensional ℂ (LinearMap.range g) := LinearMap.finiteDimensional_range g
    exact FiniteDimensional.of_injective
      (Submodule.inclusion hle : LinearMap.range ψ →ₗ[ℂ] LinearMap.range g)
      (Submodule.inclusion_injective hle)
  · intro x hx
    let X := extractBlock S x
    have hcut : ‖idealCompress S x.val - x.val‖ < ε / 2 := by
      rw [← dist_eq_norm]
      exact hS x hx
    have hentry (i j : S) : ‖(φS X - X) i j‖ ≤ d := by
      have hy : X i j ∈ L := Finset.mem_image.mpr ⟨(x,i,j), by simp [hx], rfl⟩
      exact (hφ (X i j) hy).le
    have hbound := assembled_norm_bound S (φS X - X) hentry
    have hd' : (S.card : ℝ)^2 * d ≤ ε/2 := by
      calc
        _ ≤ ((S.card : ℝ)^2 + 1) * d := mul_le_mul_of_nonneg_right (by linarith) hd.le
        _ = ε / 2 := by
          dsimp [d]
          field_simp
    have hval : (ψ x).val - idealCompress S x.val = assemble S (φS X - X) := by
      rw [← assemble_extract]
      exact congrArg Subtype.val (map_sub (assembleHom S) (φS X) X).symm
    change ‖(ψ x).val - x.val‖ < ε
    calc
      _ ≤ ‖(ψ x).val - idealCompress S x.val‖ + ‖idealCompress S x.val - x.val‖ := by
        rw [← sub_add_sub_cancel (ψ x).val (idealCompress S x.val) x.val]
        exact norm_add_le _ _
      _ < ε := by rw [hval]; linarith [hbound.trans hd']

theorem ideal_quotient_approximation : HasCMAP I0 ∧ HasCMAP A.forget ∧ ¬ IsNuclear A := by
  exact ⟨stable_ideal_cmap, deCanniereHaagerup, fun h => free_nonamenable (nuclear_amenable G h)⟩

end CloseCStarAlgebras
