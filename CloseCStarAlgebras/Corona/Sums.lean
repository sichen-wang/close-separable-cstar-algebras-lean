module

public import CloseCStarAlgebras.Corona.Quotient
public import CloseCStarAlgebras.Encoding.Family

/-! # c₀-sums and Corollary 1.2

The c₀-sum of a sequence of unital algebras and its multipliers as a bounded product. Corollary 1.2
for simple blocks at vanishing Kadison–Kastler distance (`corona_general`) and for the algebras of
Theorem 1.1 (`corona_instantiated`).
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

open Filter
open scoped ENNReal
variable {ι : Type}
def c0Sum (D : ℕ → Alg ι) := nonUnitalGen
  {T | ∃ (x : ℕ → B ι) (h : UniformBound x), (∀ n, x n ∈ (D n).set) ∧
    Tendsto (fun n => ‖x n‖) atTop (nhds 0) ∧ T = blockDiag x h}
abbrev BoundedProduct (D : ℕ → Alg ι) : Type := lp (fun n => (D n).Elem) ∞
local instance productSMul (D : ℕ → Alg ι) : SMul ℂ (BoundedProduct D) :=
  letI (n : ℕ) : NormedSpace ℂ (D n).Elem := inferInstance
  letI (n : ℕ) : Module ℂ (D n).Elem := (inferInstance : NormedSpace ℂ (D n).Elem).toModule
  letI (n : ℕ) : MulAction ℂ (D n).Elem := (inferInstance : Module ℂ (D n).Elem).toMulAction
  inferInstanceAs (SMul ℂ ↥(lpSubmodule ℂ (fun n => (D n).Elem) ∞))

local instance productNormed (D : ℕ → Alg ι) : NormedAddCommGroup (BoundedProduct D) :=
  letI (n : ℕ) : NormedAddCommGroup (D n).Elem := inferInstance
  lp.normedAddCommGroup

local instance productMetric (D : ℕ → Alg ι) : MetricSpace (BoundedProduct D) :=
  (productNormed D).toMetricSpace

local instance productPseudoMetric (D : ℕ → Alg ι) : PseudoMetricSpace (BoundedProduct D) :=
  (productMetric D).toPseudoMetricSpace

local instance productTopology (D : ℕ → Alg ι) : TopologicalSpace (BoundedProduct D) :=
  (productMetric D).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance productRing (D : ℕ → Alg ι) : NonUnitalRing (BoundedProduct D) :=
  letI (n : ℕ) : NonUnitalNormedRing (D n).Elem := inferInstance
  lp.nonUnitalRing

local instance productStar (D : ℕ → Alg ι) : Star (BoundedProduct D) :=
  letI (n : ℕ) : StarAddMonoid (D n).Elem := inferInstance
  letI (n : ℕ) : NormedStarGroup (D n).Elem := inferInstance
  inferInstanceAs (Star (lp (fun n => (D n).Elem) ∞))

private def blockProduct (D : ℕ → Alg ι) (x : BoundedProduct D) : B (ℕ × ι) :=
  blockDiag (fun n => (x n).val) ⟨‖x‖, fun n => lp.norm_apply_le_norm ENNReal.top_ne_zero x n⟩

private theorem blockProduct_coeff (D : ℕ → Alg ι) (x : BoundedProduct D)
    (n m : ℕ) (i j : ι) :
    blockProduct D x (delta (n, i)) (m, j) =
      if n = m then (x n).val (delta i) j else 0 := by
  classical
  unfold blockProduct blockDiag
  by_cases h : n = m <;>
    simpa [h] using
      (exists_blockDiag (fun j => (x j).val)
        ⟨‖x‖, fun j => lp.norm_apply_le_norm ENNReal.top_ne_zero x j⟩).choose_spec n i m j

private theorem blockProduct_ext {T S : B (ℕ × ι)}
    (h : ∀ n m i j, T (delta (n, i)) (m, j) = S (delta (n, i)) (m, j)) : T = S := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  rintro ⟨n, i⟩
  ext1
  apply lp.ext
  funext p
  have he : lp.single (E := fun _ : ℕ × ι => ℂ) 2 (n, i) 1 = delta (n, i) := by
    apply lp.ext
    funext j
    by_cases hj : j = (n, i)
    · subst j
      change lp.single (E := fun _ : ℕ × ι => ℂ) 2 (n, i) 1 (n, i) = (delta (n, i)) (n, i)
      simp only [delta, lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ hj]
      unfold delta
      exact (@lp.single_apply_ne (ℕ × ι) (fun _ => ℂ) _ (Classical.decEq _) 2 (n, i) 1 j hj).symm
  simpa only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply, he] using h n p.1 i p.2

private theorem blockProduct_zero (D : ℕ → Alg ι) : blockProduct D 0 = 0 := by
  apply blockProduct_ext
  intro n m i j
  rw [blockProduct_coeff]
  split <;> rfl

private theorem blockProduct_add (D : ℕ → Alg ι) (x y : BoundedProduct D) :
    blockProduct D (x + y) = blockProduct D x + blockProduct D y := by
  apply blockProduct_ext
  intro n m i j
  change blockProduct D (x + y) _ _ = blockProduct D x _ _ + blockProduct D y _ _
  rw [blockProduct_coeff, blockProduct_coeff, blockProduct_coeff]
  split <;> simp only [add_zero]
  rfl

private theorem blockProduct_smul (D : ℕ → Alg ι) (c : ℂ) (x : BoundedProduct D) :
    blockProduct D (c • x) = c • blockProduct D x := by
  apply blockProduct_ext
  intro n m i j
  change blockProduct D (c • x) _ _ = c * blockProduct D x _ _
  rw [blockProduct_coeff, blockProduct_coeff]
  split
  · rfl
  · exact (mul_zero c).symm

private theorem blockProduct_mul (D : ℕ → Alg ι) (x y : BoundedProduct D) :
    blockProduct D (x * y) = blockProduct D x * blockProduct D y := by
  symm
  exact blockDiag_mul _ _ _ _ _

private theorem blockProduct_star (D : ℕ → Alg ι) (x : BoundedProduct D) :
    blockProduct D (star x) = star (blockProduct D x) := by
  symm
  exact blockDiag_star _ _ _

private theorem blockProduct_norm (D : ℕ → Alg ι) (x : BoundedProduct D) :
    ‖blockProduct D x‖ = ‖x‖ := by
  calc
    ‖blockProduct D x‖ = ⨆ n, ‖(x n).val‖ :=
      norm_blockDiag (fun n => (x n).val) ⟨‖x‖, fun n => lp.norm_apply_le_norm ENNReal.top_ne_zero x n⟩
    _ = ‖x‖ := (lp.norm_eq_ciSup x).symm

private def blockProductAdd (D : ℕ → Alg ι) : BoundedProduct D →+ B (ℕ × ι) where
  toFun := blockProduct D
  map_zero' := blockProduct_zero D
  map_add' := blockProduct_add D

private theorem blockProduct_isometry (D : ℕ → Alg ι) : Isometry (blockProduct D) :=
  AddMonoidHomClass.isometry_of_norm (blockProductAdd D) (blockProduct_norm D)

private def vanishes (D : ℕ → Alg ι) (x : BoundedProduct D) :=
  Tendsto (fun n => ‖x n‖) atTop (nhds 0)

private theorem vanishes_zero (D : ℕ → Alg ι) : vanishes D 0 := by
  simp [vanishes]

private theorem vanishes_add (D : ℕ → Alg ι) {x y : BoundedProduct D}
    (hx : vanishes D x) (hy : vanishes D y) : vanishes D (x + y) := by
  have h := hx.add hy
  rw [add_zero] at h
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_add_le (x n) (y n)) h

private theorem vanishes_smul (D : ℕ → Alg ι) (c : ℂ) {x : BoundedProduct D}
    (hx : vanishes D x) : vanishes D (c • x) := by
  have h := (tendsto_const_nhds (x := ‖c‖)).mul hx
  rw [mul_zero] at h
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_smul_le c (x n)) h

private theorem vanishes_mul (D : ℕ → Alg ι) {x y : BoundedProduct D}
    (hx : vanishes D x) : vanishes D (x * y) := by
  have h := hx.mul (tendsto_const_nhds (x := ‖y‖))
  rw [zero_mul] at h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
  exact (norm_mul_le (x n) (y n)).trans
    (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero y n) (norm_nonneg _))

private theorem mul_vanishes (D : ℕ → Alg ι) {x y : BoundedProduct D}
    (hy : vanishes D y) : vanishes D (x * y) := by
  have h := (tendsto_const_nhds (x := ‖x‖)).mul hy
  rw [mul_zero] at h
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
  exact (norm_mul_le (x n) (y n)).trans
    (mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero x n) (norm_nonneg _))

private theorem vanishes_star (D : ℕ → Alg ι) {x : BoundedProduct D}
    (hx : vanishes D x) : vanishes D (star x) := by
  refine hx.congr (fun n => ?_)
  exact (norm_star (x n)).symm

private theorem closed_vanishes (D : ℕ → Alg ι) : IsClosed {x | vanishes D x} := by
  rw [← closure_eq_iff_isClosed]
  apply Set.Subset.antisymm ?_ subset_closure
  intro x hx
  change Tendsto (fun n => ‖x n‖) atTop (nhds 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (by positivity)
  have hy' := Metric.tendsto_nhds.mp (show vanishes D y from hy) (ε / 2) (by positivity)
  filter_upwards [hy'] with n hn
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hn ⊢
  rw [dist_eq_norm] at hxy
  have hbound := lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y) n
  have htriangle := norm_sub_le_norm_sub_add_norm_sub (x n) (y n) 0
  rw [sub_zero, sub_zero] at htriangle
  change ‖x n - y n‖ ≤ ‖x - y‖ at hbound
  linarith

private def representedSum (D : ℕ → Alg ι) :
    NonUnitalStarSubalgebra ℂ (B (ℕ × ι)) where
  carrier := blockProduct D '' {x | vanishes D x}
  zero_mem' := ⟨0, vanishes_zero D, blockProduct_zero D⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, vanishes_add D hx hy, blockProduct_add D x y⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, _, rfl⟩
    exact ⟨x * y, vanishes_mul D hx, blockProduct_mul D x y⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩
    exact ⟨c • x, vanishes_smul D c hx, blockProduct_smul D c x⟩
  star_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨star x, vanishes_star D hx, blockProduct_star D x⟩

private theorem c0Sum_eq_represented (D : ℕ → Alg ι) : (c0Sum D).alg = representedSum D := by
  have hc : IsClosed ((representedSum D : Set (B (ℕ × ι)))) :=
    (blockProduct_isometry D).isClosedEmbedding.isClosedMap _ (closed_vanishes D)
  apply le_antisymm
  · refine NonUnitalStarSubalgebra.topologicalClosure_minimal _ ?_ hc
    apply NonUnitalStarAlgebra.adjoin_le_iff.mpr
    rintro T ⟨x, ⟨C, hC⟩, hx, hn, rfl⟩
    let u : BoundedProduct D := ⟨fun n => ⟨x n, hx n⟩,
      memℓp_infty ⟨C, fun _ ⟨n, h⟩ => h ▸ hC n⟩⟩
    exact ⟨u, hn, rfl⟩
  · rintro T ⟨x, hx, rfl⟩
    apply NonUnitalStarSubalgebra.le_topologicalClosure
    apply NonUnitalStarAlgebra.subset_adjoin
    exact ⟨fun n => (x n).val, ⟨‖x‖, fun n => lp.norm_apply_le_norm ENNReal.top_ne_zero x n⟩,
        fun n => (x n).property, hx, rfl⟩


private theorem exists_sumCoordinates (D : ℕ → Alg ι) (x : (c0Sum D).Elem) :
    ∃ v : BoundedProduct D, vanishes D v ∧ blockProduct D v = x.val := by
  have h := congrArg (fun S : NonUnitalStarSubalgebra ℂ (B (ℕ × ι)) => x.val ∈ S)
    (c0Sum_eq_represented D)
  exact h.mp x.property

private def sumCoordinates (D : ℕ → Alg ι) (x : (c0Sum D).Elem) : BoundedProduct D :=
  (exists_sumCoordinates D x).choose

private theorem sumCoordinates_vanishes (D : ℕ → Alg ι) (x : (c0Sum D).Elem) :
    vanishes D (sumCoordinates D x) :=
  (exists_sumCoordinates D x).choose_spec.1

private theorem sumCoordinates_spec (D : ℕ → Alg ι) (x : (c0Sum D).Elem) :
    blockProduct D (sumCoordinates D x) = x.val :=
  (exists_sumCoordinates D x).choose_spec.2

private theorem sumCoordinates_norm (D : ℕ → Alg ι) (x : (c0Sum D).Elem) :
    ‖sumCoordinates D x‖ = ‖x‖ :=
  (blockProduct_norm D _).symm.trans (congrArg norm (sumCoordinates_spec D x))

private theorem sumCoordinates_injective (D : ℕ → Alg ι) : Function.Injective (sumCoordinates D) := by
  intro x y h
  exact Subtype.ext ((sumCoordinates_spec D x).symm.trans
    ((congrArg (blockProduct D) h).trans (sumCoordinates_spec D y)))

private def asSum (D : ℕ → Alg ι) (x : BoundedProduct D) (hx : vanishes D x) : (c0Sum D).Elem :=
  ⟨blockProduct D x, by rw [c0Sum_eq_represented]; exact ⟨x, hx, rfl⟩⟩

private theorem coordinates_asSum (D : ℕ → Alg ι) (x : BoundedProduct D) (hx : vanishes D x) :
    sumCoordinates D (asSum D x hx) = x :=
  (blockProduct_isometry D).injective (sumCoordinates_spec D (asSum D x hx))

private theorem sumCoordinates_add (D : ℕ → Alg ι) (x y : (c0Sum D).Elem) :
    sumCoordinates D (x + y) = sumCoordinates D x + sumCoordinates D y :=
  (blockProduct_isometry D).injective (by
    rw [sumCoordinates_spec, blockProduct_add, sumCoordinates_spec, sumCoordinates_spec]
    rfl)

local instance sumAddCommMonoid (D : ℕ → Alg ι) : AddCommMonoid (c0Sum D).Elem :=
  (inferInstance : AddCommGroup (c0Sum D).Elem).toAddCommMonoid

local instance sumSMul (D : ℕ → Alg ι) : SMul ℂ (c0Sum D).Elem :=
  (c0Sum D).alg.instModule.toSMul

private theorem sumCoordinates_smul (D : ℕ → Alg ι) (c : ℂ) (x : (c0Sum D).Elem) :
    sumCoordinates D (c • x) = c • sumCoordinates D x :=
  (blockProduct_isometry D).injective (by
    rw [sumCoordinates_spec, blockProduct_smul, sumCoordinates_spec]
    rfl)

private theorem sumCoordinates_mul (D : ℕ → Alg ι) (x y : (c0Sum D).Elem) :
    sumCoordinates D (x * y) = sumCoordinates D x * sumCoordinates D y :=
  (blockProduct_isometry D).injective (by
    rw [sumCoordinates_spec, blockProduct_mul, sumCoordinates_spec, sumCoordinates_spec]
    rfl)

private theorem sumCoordinates_star (D : ℕ → Alg ι) (x : (c0Sum D).Elem) :
    sumCoordinates D (star x) = star (sumCoordinates D x) :=
  (blockProduct_isometry D).injective (by
    rw [sumCoordinates_spec, blockProduct_star, sumCoordinates_spec]
    rfl)

private def singleUnit (D : ℕ → Alg ι) (n : ℕ) : BoundedProduct D :=
  lp.single ∞ n 1

private theorem singleUnit_vanishes (D : ℕ → Alg ι) (n : ℕ) : vanishes D (singleUnit D n) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop n] with m hm
  change 0 = ‖lp.single (E := fun i => (D i).Elem) ∞ n (1 : (D n).Elem) m‖
  rw [lp.single_apply_ne _ _ _ hm.ne', norm_zero]

private def blockUnit (D : ℕ → Alg ι) (n : ℕ) : (c0Sum D).Elem :=
  asSum D (singleUnit D n) (singleUnit_vanishes D n)

private theorem blockUnit_coordinates (D : ℕ → Alg ι) (n : ℕ) :
    sumCoordinates D (blockUnit D n) = singleUnit D n :=
  coordinates_asSum D (singleUnit D n) (singleUnit_vanishes D n)

private theorem blockUnit_eval (D : ℕ → Alg ι) (n : ℕ) :
    sumCoordinates D (blockUnit D n) n = 1 :=
  (congrArg (fun v : BoundedProduct D => v n) (blockUnit_coordinates D n)).trans
    (lp.single_apply_self _ _ _)

private theorem blockUnit_norm (D : ℕ → Alg ι) (n : ℕ) : ‖blockUnit D n‖ ≤ 1 := by
  classical
  change ‖blockProduct D (lp.single (E := fun i => (D i).Elem) ∞ n (1 : (D n).Elem))‖ ≤ 1
  rw [blockProduct_norm, lp.norm_single (by simp : (0 : ℝ≥0∞) < ∞)]
  exact ContinuousLinearMap.norm_id_le

private theorem blockUnit_star (D : ℕ → Alg ι) (n : ℕ) : star (blockUnit D n) = blockUnit D n := by
  classical
  apply sumCoordinates_injective D
  rw [sumCoordinates_star]
  rw [blockUnit_coordinates]
  apply lp.ext
  funext i
  change star (lp.single (E := fun i => (D i).Elem) ∞ n (1 : (D n).Elem) i) = lp.single (E := fun i => (D i).Elem) ∞ n (1 : (D n).Elem) i
  by_cases h : i = n
  · subst i
    simp only [lp.single_apply_self, star_one]
  · simp only [lp.single_apply_ne _ _ _ h, star_zero]

private def multCoordinates (D : ℕ → Alg ι) (m : Mult (c0Sum D)) : BoundedProduct D :=
  ⟨fun n => sumCoordinates D (m.fst (blockUnit D n)) n, memℓp_infty ⟨‖m‖, by
    rintro _ ⟨n, rfl⟩
    refine (lp.norm_apply_le_norm ENNReal.top_ne_zero _ n).trans ?_
    rw [sumCoordinates_norm]
    refine (m.fst.le_opNorm _).trans ?_
    rw [DoubleCentralizer.norm_fst]
    exact mul_le_of_le_one_right (norm_nonneg _) (blockUnit_norm D n)⟩⟩

private theorem multCoordinates_fst (D : ℕ → Alg ι) (m : Mult (c0Sum D))
    (x : (c0Sum D).Elem) (n : ℕ) :
    sumCoordinates D (m.fst x) n = multCoordinates D m n * sumCoordinates D x n := by
  have aux (y : (c0Sum D).Elem) := congrArg (fun v => sumCoordinates D v n) (m.central (blockUnit D n) y)
  simp only [sumCoordinates_mul] at aux
  change ∀ y, sumCoordinates D (m.snd (blockUnit D n)) n * sumCoordinates D y n =
    sumCoordinates D (blockUnit D n) n * sumCoordinates D (m.fst y) n at aux
  simp only [blockUnit_eval, one_mul] at aux
  have he := aux (blockUnit D n)
  rw [blockUnit_eval, mul_one] at he
  exact (aux x).symm.trans (congrArg (fun z => z * sumCoordinates D x n) he)

private theorem multCoordinates_snd (D : ℕ → Alg ι) (m : Mult (c0Sum D))
    (x : (c0Sum D).Elem) (n : ℕ) :
    sumCoordinates D (m.snd x) n = sumCoordinates D x n * multCoordinates D m n := by
  have h := congrArg (fun v => sumCoordinates D v n) (m.central x (blockUnit D n))
  change sumCoordinates D (m.snd x * blockUnit D n) n =
    sumCoordinates D (x * m.fst (blockUnit D n)) n at h
  rw [sumCoordinates_mul, sumCoordinates_mul] at h
  change sumCoordinates D (m.snd x) n * sumCoordinates D (blockUnit D n) n = _ at h
  rw [blockUnit_eval, mul_one] at h
  exact h

private theorem sum_multiply_bound (D : ℕ → Alg ι) (x y : BoundedProduct D) :
    ‖x * y‖ ≤ ‖x‖ * ‖y‖ := by
  apply lp.norm_le_of_forall_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro n
  exact (norm_mul_le (x n) (y n)).trans
    (mul_le_mul (lp.norm_apply_le_norm ENNReal.top_ne_zero x n)
      (lp.norm_apply_le_norm ENNReal.top_ne_zero y n) (norm_nonneg _) (norm_nonneg _))

private def productLeft (D : ℕ → Alg ι) (x : BoundedProduct D) :
    (c0Sum D).Elem →L[ℂ] (c0Sum D).Elem :=
  LinearMap.mkContinuous
    { toFun := fun y => asSum D (x * sumCoordinates D y)
        (mul_vanishes D (sumCoordinates_vanishes D y))
      map_add' := by
        intro u v
        apply sumCoordinates_injective D
        rw [coordinates_asSum, sumCoordinates_add, sumCoordinates_add, coordinates_asSum, coordinates_asSum,
          ]
        exact lp.ext (funext fun n => mul_add (x n) (sumCoordinates D u n) (sumCoordinates D v n))
      map_smul' := by
        intro k y
        apply sumCoordinates_injective D
        rw [coordinates_asSum, sumCoordinates_smul, sumCoordinates_smul, coordinates_asSum]
        apply lp.ext
        funext n
        exact mul_smul_comm k (x n) (sumCoordinates D y n) } ‖x‖ (by
      intro y
      change ‖blockProduct D (x * sumCoordinates D y)‖ ≤ ‖x‖ * ‖y‖
      rw [blockProduct_norm, ← sumCoordinates_norm D y]
      exact sum_multiply_bound D x (sumCoordinates D y))

private def productRight (D : ℕ → Alg ι) (x : BoundedProduct D) :
    (c0Sum D).Elem →L[ℂ] (c0Sum D).Elem :=
  LinearMap.mkContinuous
    { toFun := fun y => asSum D (sumCoordinates D y * x)
        (vanishes_mul D (sumCoordinates_vanishes D y))
      map_add' := by
        intro u v
        apply sumCoordinates_injective D
        rw [coordinates_asSum, sumCoordinates_add, sumCoordinates_add, coordinates_asSum, coordinates_asSum,
          ]
        exact lp.ext (funext fun n => add_mul (sumCoordinates D u n) (sumCoordinates D v n) (x n))
      map_smul' := by
        intro k y
        apply sumCoordinates_injective D
        rw [coordinates_asSum, sumCoordinates_smul, sumCoordinates_smul, coordinates_asSum]
        apply lp.ext
        funext n
        exact smul_mul_assoc k (sumCoordinates D y n) (x n) } ‖x‖ (by
      intro y
      change ‖blockProduct D (sumCoordinates D y * x)‖ ≤ ‖x‖ * ‖y‖
      rw [blockProduct_norm, mul_comm ‖x‖, ← sumCoordinates_norm D y]
      exact sum_multiply_bound D (sumCoordinates D y) x)

private def productMultiplier (D : ℕ → Alg ι) (x : BoundedProduct D) : Mult (c0Sum D) where
  fst := productLeft D x
  snd := productRight D x
  central := by
    intro u v
    apply sumCoordinates_injective D
    rw [sumCoordinates_mul, sumCoordinates_mul]
    change sumCoordinates D (asSum D (sumCoordinates D u * x)
      (vanishes_mul D (sumCoordinates_vanishes D u))) * sumCoordinates D v =
      sumCoordinates D u * sumCoordinates D (asSum D (x * sumCoordinates D v) (mul_vanishes D (sumCoordinates_vanishes D v)))
    rw [coordinates_asSum, coordinates_asSum]
    exact lp.ext (funext fun n => mul_assoc (sumCoordinates D u n) (x n) (sumCoordinates D v n))

private theorem productMultiplier_inverse (D : ℕ → Alg ι) (m : Mult (c0Sum D)) :
    productMultiplier D (multCoordinates D m) = m := by
  apply DoubleCentralizer.ext ℂ (c0Sum D).Elem
  refine Prod.ext (ContinuousLinearMap.ext fun x => ?_) (ContinuousLinearMap.ext fun x => ?_)
  · apply sumCoordinates_injective D
    change sumCoordinates D (asSum D (multCoordinates D m * sumCoordinates D x) (mul_vanishes D (sumCoordinates_vanishes D x))) =
      sumCoordinates D (m.fst x)
    rw [coordinates_asSum]
    exact lp.ext (funext fun n => (multCoordinates_fst D m x n).symm)
  · apply sumCoordinates_injective D
    change sumCoordinates D (asSum D (sumCoordinates D x * multCoordinates D m) (vanishes_mul D (sumCoordinates_vanishes D x))) =
      sumCoordinates D (m.snd x)
    rw [coordinates_asSum]
    exact lp.ext (funext fun n => (multCoordinates_snd D m x n).symm)

private theorem multCoordinates_inverse (D : ℕ → Alg ι) (v : BoundedProduct D) :
    multCoordinates D (productMultiplier D v) = v := by
  apply lp.ext
  funext n
  change sumCoordinates D (asSum D (v * sumCoordinates D (blockUnit D n))
    (mul_vanishes D (sumCoordinates_vanishes D (blockUnit D n)))) n = v n
  rw [coordinates_asSum]
  change v n * sumCoordinates D (blockUnit D n) n = v n
  rw [blockUnit_eval, mul_one]



private theorem multCoordinates_apply (D : ℕ → Alg ι) (m : Mult (c0Sum D)) (n : ℕ) :
    multCoordinates D m n = sumCoordinates D (m.fst (blockUnit D n)) n := rfl

private theorem product_add_eval (D : ℕ → Alg ι) (x y : BoundedProduct D) (n : ℕ) :
    (x + y) n = x n + y n := rfl

private theorem product_smul_eval (D : ℕ → Alg ι) (c : ℂ) (x : BoundedProduct D) (n : ℕ) :
    (c • x) n = c • x n := rfl

private theorem multCoordinates_add (D : ℕ → Alg ι) (a b : Mult (c0Sum D)) :
    multCoordinates D (a + b) = multCoordinates D a + multCoordinates D b := by
  apply lp.ext
  funext n
  have h : sumCoordinates D (a.fst (blockUnit D n) + b.fst (blockUnit D n)) n =
      sumCoordinates D (a.fst (blockUnit D n)) n + sumCoordinates D (b.fst (blockUnit D n)) n := by
    rw [sumCoordinates_add, product_add_eval]
  rw [product_add_eval, multCoordinates_apply, multCoordinates_apply, multCoordinates_apply,
    DoubleCentralizer.add_fst, add_apply]
  exact h

private theorem multCoordinates_mul (D : ℕ → Alg ι) (a b : Mult (c0Sum D)) :
    multCoordinates D (a * b) = multCoordinates D a * multCoordinates D b := by
  apply lp.ext
  funext n
  change sumCoordinates D (a.fst (b.fst (blockUnit D n))) n =
    multCoordinates D a n * sumCoordinates D (b.fst (blockUnit D n)) n
  exact multCoordinates_fst D a _ n

private theorem multCoordinates_smul (D : ℕ → Alg ι) (k : ℂ) (m : Mult (c0Sum D)) :
    multCoordinates D (k • m) = k • multCoordinates D m := by
  apply lp.ext
  funext n
  have h : sumCoordinates D (k • m.fst (blockUnit D n)) n =
      k • sumCoordinates D (m.fst (blockUnit D n)) n := by
    rw [sumCoordinates_smul, product_smul_eval]
  rw [product_smul_eval, multCoordinates_apply, multCoordinates_apply,
    DoubleCentralizer.smul_fst, smul_apply]
  exact h

private theorem multCoordinates_star (D : ℕ → Alg ι) (a : Mult (c0Sum D)) :
    multCoordinates D (star a) = star (multCoordinates D a) := by
  apply lp.ext
  funext n
  change sumCoordinates D ((star a).fst (blockUnit D n)) n = star (multCoordinates D a n)
  rw [DoubleCentralizer.star_fst, blockUnit_star, sumCoordinates_star]
  change star (sumCoordinates D (a.snd (blockUnit D n)) n) = _
  rw [multCoordinates_snd, blockUnit_eval, one_mul]

private def multProductEquiv (D : ℕ → Alg ι) :
    @StarAlgEquiv ℂ (Mult (c0Sum D)) (BoundedProduct D) _ _ _ _ _ (productSMul D) _ _ where
  toFun := multCoordinates D
  invFun := productMultiplier D
  left_inv := productMultiplier_inverse D
  right_inv := multCoordinates_inverse D
  map_add' := multCoordinates_add D
  map_mul' := multCoordinates_mul D
  map_smul' := multCoordinates_smul D
  map_star' := multCoordinates_star D

theorem multiplier_product (D : ℕ → Alg ι) :
    ∃ Φ : @StarAlgEquiv ℂ (Mult (c0Sum D)) (BoundedProduct D) _ _ _ _ _ (productSMul D) _ _, ∀ (x : (c0Sum D).Elem) n i j,
      ((Φ (embedMult _ x)) n).val (delta i) j = x.val (delta (n,i)) (n,j) := by
  refine ⟨multProductEquiv D, fun x n i j => ?_⟩
  have he : (multProductEquiv D) (embedMult _ x) = multCoordinates D (embedMult _ x) := rfl
  rw [he]
  change (sumCoordinates D ((embedMult _ x).fst (blockUnit D n)) n).val (delta i) j = _
  change (sumCoordinates D (x * blockUnit D n) n).val (delta i) j = _
  rw [sumCoordinates_mul, ← sumCoordinates_spec D x]
  change ((sumCoordinates D x n * sumCoordinates D (blockUnit D n) n).val (delta i) j) = _
  rw [blockUnit_eval, mul_one, blockProduct_coeff, ite_eq_left rfl]
private theorem sumCoordinates_isometry (D : ℕ → Alg ι) : Isometry (sumCoordinates D) := by
  intro x y
  rw [← (blockProduct_isometry D).edist_eq, sumCoordinates_spec, sumCoordinates_spec]
  rfl


private def finitePrefix (D : ℕ → Alg ι) (N : ℕ) (x : ∀ i : Fin N, (D i).Elem) :
    BoundedProduct D :=
  ⟨fun n => if h : n < N then x ⟨n, h⟩ else 0, memℓp_infty ⟨‖x‖, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    split
    · exact norm_le_pi_norm x _
    · rw [norm_zero]
      exact norm_nonneg x⟩⟩

private theorem finitePrefix_vanishes (D : ℕ → Alg ι) (N : ℕ) (x : ∀ i : Fin N, (D i).Elem) :
    vanishes D (finitePrefix D N x) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  change 0 = ‖if h : n < N then x ⟨n, h⟩ else (0 : (D n).Elem)‖
  rw [dite_eq_right (not_lt_of_ge hn), norm_zero]

private def finitePrefixSum (D : ℕ → Alg ι) (N : ℕ) (x : ∀ i : Fin N, (D i).Elem) :
    (c0Sum D).Elem :=
  asSum D (finitePrefix D N x) (finitePrefix_vanishes D N x)

private theorem finitePrefixSum_continuous (D : ℕ → Alg ι) (N : ℕ) :
    Continuous (finitePrefixSum D N) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (blockProduct D (finitePrefix D N x)) (blockProduct D (finitePrefix D N y)) ≤ _
  rw [(blockProduct_isometry D).dist_eq, dist_eq_norm, dist_eq_norm]
  simp only [NNReal.coe_one, one_mul]
  apply lp.norm_le_of_forall_le (norm_nonneg _)
  intro n
  change ‖(if h : n < N then x ⟨n, h⟩ else (0 : (D n).Elem)) -
    (if h : n < N then y ⟨n, h⟩ else (0 : (D n).Elem))‖ ≤ ‖x-y‖
  by_cases h : n < N
  · simp only [dite_eq_left h]
    exact norm_le_pi_norm (x - y) (⟨n, h⟩ : Fin N)
  · simp only [dite_eq_right h, sub_self, norm_zero, norm_nonneg]

/-- A countable \(c_0\)-sum of separable blocks is separable. -/
theorem separable_c0Sum (D : ℕ → Alg ι)
    (hD : ∀ n, TopologicalSpace.SeparableSpace (D n).Elem) :
    TopologicalSpace.SeparableSpace (c0Sum D).Elem := by
  let (n : ℕ) : TopologicalSpace.SeparableSpace (D n).Elem := hD n
  let f : (Σ N, ∀ i : Fin N, (D i).Elem) → (c0Sum D).Elem :=
    fun x => finitePrefixSum D x.1 x.2
  have hc : Continuous f := continuous_sigma_iff.mpr fun N => finitePrefixSum_continuous D N
  apply DenseRange.separableSpace (f := f) _ hc
  intro y
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (sumCoordinates_vanishes D y) (ε / 2) (by positivity))
  let x (i : Fin N) := sumCoordinates D y i
  refine ⟨f ⟨N, x⟩, Set.mem_range_self _, ?_⟩
  rw [← (sumCoordinates_isometry D).dist_eq, dist_eq_norm]
  have h : sumCoordinates D (f ⟨N, x⟩) = finitePrefix D N x := coordinates_asSum D _ _
  rw [h]
  refine (lp.norm_le_of_forall_le (show 0 ≤ ε / 2 by positivity) (fun n => ?_)).trans_lt (by linarith)
  change ‖sumCoordinates D y n - (if h : n < N then x ⟨n, h⟩ else 0)‖ ≤ ε / 2
  by_cases hn : n < N
  · simp only [dite_eq_left hn, x, sub_self, norm_zero]
    positivity
  · simp only [dite_eq_right hn, sub_zero]
    have hb := hN n (Nat.le_of_not_gt hn)
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hb
    exact hb.le



private def selectedProductCoordinates (D : ℕ → Alg ι) (m : Mult (c0Sum D)) := (multiplier_product D).choose m

private theorem chosen_embed (D : ℕ → Alg ι) (x : (c0Sum D).Elem) :
    selectedProductCoordinates D (embedMult _ x) = sumCoordinates D x := by
  classical
  apply lp.ext
  funext n
  apply Subtype.ext
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  intro i
  ext1
  apply lp.ext
  funext j
  have hi : lp.single (E := fun _ : ι => ℂ) 2 i 1 = delta i := by
    apply lp.ext
    funext k
    by_cases hk : k = i
    · subst k
      simp only [delta, lp.single_apply_self]
    · rw [lp.single_apply_ne _ _ _ hk]
      unfold delta
      exact (@lp.single_apply_ne ι (fun _ => ℂ) _ (Classical.decEq _) 2 i 1 k hk).symm
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply, hi]
  have h := (multiplier_product D).choose_spec x n i j
  change ((selectedProductCoordinates D (embedMult _ x) n).val (delta i)) j = _ at h
  rw [h, ← sumCoordinates_spec D x, blockProduct_coeff, ite_eq_left rfl]

set_option maxHeartbeats 500000 in
private theorem chosen_coordinates (D : ℕ → Alg ι) (m : Mult (c0Sum D)) :
    selectedProductCoordinates D m = multCoordinates D m := by
  have embed_left (x : (c0Sum D).Elem) : m * embedMult _ x = embedMult _ (m.fst x) := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [← DoubleCentralizer.norm_snd]
    have h : (m * embedMult _ x - embedMult _ (m.fst x)).snd = 0 := by
      apply ContinuousLinearMap.ext
      intro y
      change m.snd y * x - y * m.fst x = 0
      rw [m.central, sub_self]
    rw [h, norm_zero]
  apply lp.ext
  funext n
  let x := blockUnit D n
  have h := (multiplier_product D).choose.map_mul m (embedMult _ x)
  have hn := congrArg (fun v : BoundedProduct D => v n) h
  change selectedProductCoordinates D (m * embedMult _ x) n =
    selectedProductCoordinates D m n * selectedProductCoordinates D (embedMult _ x) n at hn
  rw [embed_left, chosen_embed, chosen_embed] at hn
  change sumCoordinates D (m.fst x) n = selectedProductCoordinates D m n * sumCoordinates D x n at hn
  rw [show sumCoordinates D x n = 1 from blockUnit_eval D n, mul_one] at hn
  exact hn.symm

private theorem continuous_sum_eval (D : ℕ → Alg ι) (n : ℕ) :
    Continuous (fun x : (c0Sum D).Elem => sumCoordinates D x n) := by
  have h : Continuous (fun y : BoundedProduct D => y n) :=
    (lp.lipschitzWith_one_eval ∞ n).continuous
  exact h.comp (sumCoordinates_isometry D).continuous

private theorem multCoordinates_le (D : ℕ → Alg ι) (m : Mult (c0Sum D)) (n : ℕ) :
    ‖multCoordinates D m n‖ ≤ ‖m‖ := by
  change ‖sumCoordinates D (m.fst (blockUnit D n)) n‖ ≤ ‖m‖
  refine (lp.norm_apply_le_norm ENNReal.top_ne_zero _ n).trans ?_
  rw [sumCoordinates_norm]
  refine (m.fst.le_opNorm _).trans ?_
  rw [DoubleCentralizer.norm_fst]
  exact mul_le_of_le_one_right (norm_nonneg _) (blockUnit_norm D n)

@[instance_reducible]
private def coordTopology (D : ℕ → Alg ι) : TopologicalSpace (MultBall (c0Sum D)) :=
  ⨅ n, TopologicalSpace.induced (fun m : MultBall (c0Sum D) => multCoordinates D m.val n) inferInstance

private theorem continuous_coord (D : ℕ → Alg ι) (n : ℕ) :
    @Continuous _ (D n).Elem (coordTopology D) _ (fun m => multCoordinates D m.val n) :=
  continuous_iff_le_induced.mpr (iInf_le _ n)

private theorem coordinate_actions_continuous (D : ℕ → Alg ι) (x : (c0Sum D).Elem) :
    @Continuous _ _ (coordTopology D) _
      (fun m : MultBall (c0Sum D) => (m.val.fst x, m.val.snd x)) := by
  let : TopologicalSpace (MultBall (c0Sum D)) := coordTopology D
  have key (F : MultBall (c0Sum D) → (c0Sum D).Elem)
      (hc : ∀ n, Continuous (fun m => sumCoordinates D (F m) n))
      (hb : ∀ m m' n, ‖sumCoordinates D (F m) n - sumCoordinates D (F m') n‖ ≤
        2 * ‖sumCoordinates D x n‖) : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro m
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (Metric.tendsto_nhds.mp (sumCoordinates_vanishes D x) (ε / 4) (by positivity))
    have hn (n : ℕ) : ∀ᶠ m' in nhds m,
        dist (sumCoordinates D (F m') n) (sumCoordinates D (F m) n) < ε / 2 :=
      Metric.tendsto_nhds.mp (hc n).continuousAt (ε / 2) (by positivity)
    filter_upwards [(Finset.range N).eventually_all.mpr (fun n _ => hn n)] with m' hm'
    rw [← (sumCoordinates_isometry D).dist_eq, dist_eq_norm]
    have hball : ‖sumCoordinates D (F m') - sumCoordinates D (F m)‖ ≤ ε / 2 := by
      apply lp.norm_le_of_forall_le (show 0 ≤ ε / 2 by positivity)
      intro n
      change ‖sumCoordinates D (F m') n - sumCoordinates D (F m) n‖ ≤ ε / 2
      by_cases h : n < N
      · have hd := hm' n (Finset.mem_range.mpr h)
        rw [dist_eq_norm] at hd
        exact hd.le
      · have ht := hN n (Nat.le_of_not_gt h)
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at ht
        exact (hb m' m n).trans (by linarith)
    exact hball.trans_lt (by linarith)
  have diff (m m' : MultBall (c0Sum D)) (n : ℕ) :
      ‖multCoordinates D m.val n - multCoordinates D m'.val n‖ ≤ 2 := by
    have h := norm_sub_le (multCoordinates D m.val n) (multCoordinates D m'.val n)
    linarith [(multCoordinates_le D m.val n).trans m.property,
      (multCoordinates_le D m'.val n).trans m'.property]
  apply Continuous.prodMk
  · refine key (fun m => m.val.fst x) (fun n => ?_) (fun m m' n => ?_)
    · simp only [multCoordinates_fst]
      exact (continuous_coord D n).mul continuous_const
    · rw [multCoordinates_fst, multCoordinates_fst, ← sub_mul]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (diff m m' n) (norm_nonneg _))
  · refine key (fun m => m.val.snd x) (fun n => ?_) (fun m m' n => ?_)
    · simp only [multCoordinates_snd]
      exact continuous_const.mul (continuous_coord D n)
    · rw [multCoordinates_snd, multCoordinates_snd, ← mul_sub]
      exact ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (diff m m' n) (norm_nonneg _))).trans_eq (mul_comm _ _)

theorem strictBall_eq_product (D : ℕ → Alg ι) :
    strictBall (c0Sum D) = ⨅ n, TopologicalSpace.induced
            (fun m : MultBall (c0Sum D) => ((multiplier_product D).choose m.val) n) inferInstance := by
  change strictBall (c0Sum D) = ⨅ n, TopologicalSpace.induced
    (fun m : MultBall (c0Sum D) => (selectedProductCoordinates D m.val) n) inferInstance
  simp only [chosen_coordinates]
  change strictBall (c0Sum D) = coordTopology D
  have hs : strictBall (c0Sum D) = ⨅ x : (c0Sum D).Elem, TopologicalSpace.induced
      (fun m : MultBall (c0Sum D) => (m.val.fst x, m.val.snd x)) inferInstance := by
    unfold strictBall strictTopology MultBall
    simp only [induced_iInf, induced_compose, Function.comp_def]
  apply le_antisymm
  · let : TopologicalSpace (MultBall (c0Sum D)) := strictBall (c0Sum D)
    apply le_iInf
    intro n
    apply continuous_iff_le_induced.mp
    have h : Continuous (fun m : MultBall (c0Sum D) =>
        (m.val.fst (blockUnit D n), m.val.snd (blockUnit D n))) :=
      continuous_iff_le_induced.mpr (hs.le.trans (iInf_le _ _))
    exact (continuous_sum_eval D n).comp h.fst
  · rw [hs]
    exact le_iInf (fun x => continuous_iff_le_induced.mp (coordinate_actions_continuous D x))




private def ambientProduct (ι : Type) : StarSubalgebra ℂ (ℕ → B ι) where
  carrier := {x | ∃ C : ℝ, ∀ n, ‖x n‖ ≤ C}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, fun _ => ContinuousLinearMap.norm_id_le⟩
  add_mem' := by
    rintro x y ⟨C, hC⟩ ⟨E, hE⟩
    exact ⟨C + E, fun n => (norm_add_le (x n) (y n)).trans (add_le_add (hC n) (hE n))⟩
  mul_mem' := by
    rintro x y ⟨C, hC⟩ ⟨E, hE⟩
    exact ⟨C * E, fun n => (norm_mul_le (x n) (y n)).trans
      (mul_le_mul (hC n) (hE n) (norm_nonneg _) ((norm_nonneg (x n)).trans (hC n)))⟩
  algebraMap_mem' := fun r => ⟨‖r‖, fun n => by
    change ‖algebraMap ℂ (B ι) r‖ ≤ ‖r‖
    rw [Algebra.algebraMap_eq_smul_one, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le⟩
  star_mem' := by
    rintro x ⟨C, hC⟩
    refine ⟨C, fun n => ?_⟩
    change ‖star (x n)‖ ≤ C
    exact (ContinuousLinearMap.adjoint.norm_map (x n)).trans_le (hC n)


private def ambientCon (ι : Type) : RingCon (ambientProduct ι) where
  r x y := Tendsto (fun n => ‖x.val n - y.val n‖) atTop (nhds 0)
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      simp only [sub_self, norm_zero, tendsto_const_nhds]
    · intro x y h
      exact h.congr (fun n => norm_sub_rev (x.val n) (y.val n))
    · intro x y z h₁ h₂
      have h := h₁.add h₂
      rw [add_zero] at h
      exact squeeze_zero (fun _ => norm_nonneg _)
        (fun n => norm_sub_le_norm_sub_add_norm_sub (x.val n) (y.val n) (z.val n)) h
  add' {x y z w} h₁ h₂ := by
    have h := h₁.add h₂
    rw [add_zero] at h
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
    change ‖(x.val n + z.val n) - (y.val n + w.val n)‖ ≤ _
    have he : (x.val n + z.val n) - (y.val n + w.val n) =
        (x.val n - y.val n) + (z.val n - w.val n) := by abel
    rw [he]
    exact norm_add_le _ _
  mul' {x y z w} h₁ h₂ := by
    obtain ⟨C, hC⟩ := z.property
    obtain ⟨E, hE⟩ := y.property
    have h := (h₁.mul (tendsto_const_nhds (x := C))).add
      ((tendsto_const_nhds (x := E)).mul h₂)
    rw [zero_mul, mul_zero, add_zero] at h
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h
    change ‖x.val n * z.val n - y.val n * w.val n‖ ≤ _
    have he : x.val n * z.val n - y.val n * w.val n =
        (x.val n - y.val n) * z.val n + y.val n * (z.val n - w.val n) := by
      rw [sub_mul, mul_sub]
      abel
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _))
    · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hE n) (norm_nonneg _))

private abbrev ambientQuotient (ι : Type) := (ambientCon ι).Quotient

private theorem ambientCon_iff {ι : Type} (x y : ambientProduct ι) :
    ambientCon ι x y ↔ Tendsto (fun n => ‖x.val n - y.val n‖) atTop (nhds 0) :=
  Iff.rfl

private instance (ι : Type) : Star (ambientQuotient ι) where
  star := Quotient.map' star (fun x y h => by
    apply (ambientCon_iff (star x) (star y)).mpr
    refine ((ambientCon_iff x y).mp h).congr (fun n => ?_)
    change ‖x.val n - y.val n‖ = ‖star (x.val n) - star (y.val n)‖
    have hs := star_sub (x.val n) (y.val n)
    rw [← hs]
    exact (ContinuousLinearMap.adjoint.norm_map (x.val n - y.val n)).symm)


private instance (ι : Type) : StarRing (ambientQuotient ι) where
  star_involutive x := by
    induction x using Quotient.inductionOn' with
    | h x =>
      change (↑(star (star x)) : ambientQuotient ι) = ↑x
      rw [star_star]
  star_add x y := by
    induction x using Quotient.inductionOn' with
    | h x =>
      induction y using Quotient.inductionOn' with
      | h y =>
        change (↑(star (x + y)) : ambientQuotient ι) = ↑(star x + star y)
        rw [star_add]
  star_mul x y := by
    induction x using Quotient.inductionOn' with
    | h x =>
      induction y using Quotient.inductionOn' with
      | h y =>
        change (↑(star (x * y)) : ambientQuotient ι) = ↑(star y * star x)
        rw [star_mul]


private instance (ι : Type) : StarModule ℂ (ambientQuotient ι) where
  star_smul c x := by
    induction x using Quotient.inductionOn' with
    | h x =>
      change (↑(star (c • x)) : ambientQuotient ι) = ↑(star c • star x)
      rw [star_smul]


private theorem multCoordinates_zero (D : ℕ → Alg ι) :
    multCoordinates D 0 = 0 := by
  have h := multCoordinates_add D 0 0
  rw [zero_add] at h
  apply lp.ext
  funext n
  have hn := congrArg (fun v : BoundedProduct D => v n) h
  change multCoordinates D 0 n = multCoordinates D 0 n + multCoordinates D 0 n at hn
  exact (add_left_cancel ((add_zero _).trans hn)).symm

private theorem multCoordinates_sub (D : ℕ → Alg ι) (x y : Mult (c0Sum D)) :
    multCoordinates D (x - y) = multCoordinates D x - multCoordinates D y := by
  have h := multCoordinates_add D (x - y) y
  rw [sub_add_cancel] at h
  apply lp.ext
  funext n
  have hn := congrArg (fun v : BoundedProduct D => v n) h
  change multCoordinates D x n = multCoordinates D (x-y) n + multCoordinates D y n at hn
  exact (eq_sub_iff_add_eq).mpr hn.symm

private def toAmbient (D : ℕ → Alg ι) :
    Mult (c0Sum D) →⋆ₐ[ℂ] ambientProduct ι where
  toFun m := ⟨fun n => (multCoordinates D m n).val, ‖m‖, multCoordinates_le D m⟩
  map_zero' := by
    apply Subtype.ext
    funext n
    exact congrArg (fun v : BoundedProduct D => (v n).val) (multCoordinates_zero D)
  map_one' := by
    apply Subtype.ext
    funext n
    exact congrArg Subtype.val (blockUnit_eval D n)
  map_mul' m m' := by
    apply Subtype.ext
    funext n
    exact congrArg (fun v : BoundedProduct D => (v n).val) ((multProductEquiv D).map_mul m m')
  map_add' m m' := by
    apply Subtype.ext
    funext n
    exact congrArg (fun v : BoundedProduct D => (v n).val) ((multProductEquiv D).map_add m m')
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    apply Subtype.ext
    funext n
    have hs := congrArg (fun v : BoundedProduct D => (v n).val)
      (multCoordinates_smul D c 1)
    change (multCoordinates D (c • (1 : Mult (c0Sum D))) n).val =
      c • (1 : B ι)
    exact hs.trans (congrArg (fun v : (D n).Elem => c • v.val) (blockUnit_eval D n))
  map_star' m := by
    apply Subtype.ext
    funext n
    exact congrArg (fun v : BoundedProduct D => (v n).val) (multCoordinates_star D m)

private def reducedMap (D : ℕ → Alg ι) :
    Mult (c0Sum D) →ₐ[ℂ] ambientQuotient ι :=
  ((ambientCon ι).mkₐ ℂ).comp (toAmbient D).toAlgHom

private theorem reducedMap_eq (A D : ℕ → Alg ι) (x : Mult (c0Sum A)) (y : Mult (c0Sum D)) :
    reducedMap A x = reducedMap D y ↔ Tendsto (fun n =>
      ‖(multCoordinates A x n).val - (multCoordinates D y n).val‖) atTop (nhds 0) := by
  change (↑(toAmbient A x) : ambientQuotient ι) = ↑(toAmbient D y) ↔ _
  rw [RingCon.eq]
  exact ambientCon_iff _ _

private theorem embedded_iff_vanishes (D : ℕ → Alg ι) (m : Mult (c0Sum D)) :
    m ∈ Set.range (embedMult (c0Sum D)) ↔ vanishes D (multCoordinates D m) := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [← chosen_coordinates, chosen_embed]
    exact sumCoordinates_vanishes D x
  · intro h
    refine ⟨asSum D (multCoordinates D m) h, ?_⟩
    apply (multProductEquiv D).injective
    change multCoordinates D (embedMult _ (asSum D (multCoordinates D m) h)) = _
    rw [← chosen_coordinates D (embedMult _ _), chosen_embed, coordinates_asSum]
    rfl

private theorem reducedMap_ker (D : ℕ → Alg ι) :
    (coronaCon (c0Sum D)) = RingCon.ker (reducedMap D).toRingHom := by
  ext x y
  change (coronaCon (c0Sum D)) x y ↔ reducedMap D x = reducedMap D y
  rw [← RingCon.eq, ← show dot (c0Sum D) x = dot (c0Sum D) y ↔
    (x : Corona (c0Sum D)) = (y : Corona (c0Sum D)) from Iff.rfl,
    dot_eq, embedded_iff_vanishes, reducedMap_eq]
  have hs : multCoordinates D (x - y) = multCoordinates D x - multCoordinates D y :=
    multCoordinates_sub D x y
  rw [hs]
  rfl

private def coronaToCommon (D : ℕ → Alg ι) : Corona (c0Sum D) →⋆ₐ[ℂ] ambientQuotient ι where
  toAlgHom := (coronaCon _).liftₐ (reducedMap D) (reducedMap_ker D).le
  map_star' x := by
    obtain ⟨m, rfl⟩ := (coronaCon (c0Sum D)).mkₐ_surjective (α := ℂ) x
    change reducedMap D (star m) = star (reducedMap D m)
    exact congrArg (fun x : ambientProduct ι => (x : ambientQuotient ι)) (map_star (toAmbient D) m)

private theorem coronaToCommon_injective (D : ℕ → Alg ι) :
    Function.Injective (coronaToCommon D) :=
  (RingCon.lift_injective_iff).mpr (reducedMap_ker D)

private theorem common_nearby (A D : ℕ → Alg ι)
    (hlim : Tendsto (fun n => dKK (A n).set (D n).set) atTop (nhds 0))
    (x : Mult (c0Sum A)) :
    ∃ y : Mult (c0Sum D), reducedMap A x = reducedMap D y := by
  classical
  let R := max ‖x‖ 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  let p (n : ℕ) : B ι := ((↑R⁻¹ : ℂ)) • (multCoordinates A x n).val
  have hp (n : ℕ) : p n ∈ (A n).set ∩ Metric.closedBall 0 1 := by
    refine ⟨(A n).alg.smul_mem (multCoordinates A x n).property _, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖((↑R⁻¹ : ℂ)) • (multCoordinates A x n).val‖ ≤ 1
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact (mul_le_mul_of_nonneg_left ((multCoordinates_le A x n).trans (le_max_left _ _))
      (inv_nonneg.mpr hR.le)).trans_eq (inv_mul_cancel₀ hR.ne')
  let r (n : ℕ) := dKK (A n).set (D n).set + 1 / ((n : ℝ) + 1)
  have hnear (n : ℕ) : ∃ z : (D n).Elem, ‖z‖ ≤ 1 ∧ ‖p n - z.val‖ < r n := by
    have hx : ((A n).set ∩ Metric.closedBall 0 1).Nonempty := ⟨p n, hp n⟩
    have hy : ((D n).set ∩ Metric.closedBall 0 1).Nonempty := ⟨0, (D n).alg.zero_mem, by simp⟩
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hx hy
      (Metric.isBounded_closedBall.subset Set.inter_subset_right)
      (Metric.isBounded_closedBall.subset Set.inter_subset_right)
    have hr : dKK (A n).set (D n).set < r n := lt_add_of_pos_right _ (by positivity)
    obtain ⟨z, hz, hdist⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt (hp n) hr hfin
    refine ⟨⟨z, hz.1⟩, ?_, by simpa only [dist_eq_norm] using hdist⟩
    change ‖z‖ ≤ 1
    have h := Metric.mem_closedBall.mp hz.2
    rw [dist_zero_right] at h
    exact h
  choose z hz hdist using hnear
  let w (n : ℕ) : (D n).Elem := ⟨(↑R : ℂ) • (z n).val, (D n).alg.smul_mem (z n).property _⟩
  have hw (n : ℕ) : ‖w n‖ ≤ R := by
    change ‖(↑R : ℂ) • (z n).val‖ ≤ R
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    exact mul_le_of_le_one_right hR.le (hz n)
  let W : BoundedProduct D := ⟨w, memℓp_infty ⟨R, Set.forall_mem_range.mpr hw⟩⟩
  refine ⟨productMultiplier D W, (reducedMap_eq A D _ _).mpr ?_⟩
  rw [multCoordinates_inverse]
  have hr := hlim.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at hr
  have hRr := (tendsto_const_nhds (x := R)).mul hr
  rw [mul_zero] at hRr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hRr
  have hs : (↑R : ℂ) • p n = (multCoordinates A x n).val := by
    change (↑R : ℂ) • ((↑R⁻¹ : ℂ) • (multCoordinates A x n).val) = _
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hR.ne', Complex.ofReal_one, one_smul]
  change ‖(multCoordinates A x n).val - (↑R : ℂ) • (z n).val‖ ≤ R * r n
  have he : (↑R : ℂ) • (p n - (z n).val) = (↑R : ℂ) • p n - (↑R : ℂ) • (z n).val :=
    smul_sub _ _ _
  rw [← hs, ← he, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  exact mul_le_mul_of_nonneg_left (hdist n).le hR.le


private theorem equiv_of_commonRange {X Y R : Type} [Ring X] [Ring Y] [Ring R]
    [StarRing X] [StarRing Y] [StarRing R] [Algebra ℂ X] [Algebra ℂ Y] [Algebra ℂ R]
    [StarModule ℂ R] (i : X →⋆ₐ[ℂ] R) (j : Y →⋆ₐ[ℂ] R)
    (hi : Function.Injective i) (hj : Function.Injective j) (hr : i.range = j.range) :
    ∃ e : X ≃⋆ₐ[ℂ] Y, ∀ x, j (e x) = i x := by
  let e := StarAlgEquiv.ofInjective i hi
  let f := StarAlgEquiv.ofInjective j hj
  let g : i.range ≃⋆ₐ[ℂ] j.range :=
    { toFun := fun x => ⟨x.val, hr ▸ x.property⟩
      invFun := fun x => ⟨x.val, hr.symm ▸ x.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl
      map_star' := fun _ => Subtype.ext rfl }
  refine ⟨e.trans (g.trans f.symm), fun x => ?_⟩
  change (f (f.symm (g (e x)))).val = (e x).val
  exact congrArg Subtype.val (f.apply_symm_apply (g (e x)))

theorem equal_productImages_mod_c0 (A : Alg ι) (D : ℕ → Alg ι)
    (hlim : Tendsto (fun n => dKK A.set (D n).set) atTop (nhds 0)) :
    ∃ Ψ : CoronaIso (c0Sum (fun _ => A)) (c0Sum D), ∀ x y,
      Ψ (dot _ x) = dot _ y ↔ Tendsto (fun n =>
        ‖(((multiplier_product (fun _ => A)).choose x) n).val - (((multiplier_product D).choose y) n).val‖)
          atTop (nhds 0) := by
  let F : ℕ → Alg ι := fun _ => A
  have hr : (coronaToCommon F).range = (coronaToCommon D).range := by
    apply le_antisymm
    · rintro _ ⟨q, rfl⟩
      obtain ⟨x, rfl⟩ := (coronaCon (c0Sum F)).mkₐ_surjective (α := ℂ) q
      obtain ⟨y, hy⟩ := common_nearby F D hlim x
      exact ⟨dot _ y, hy.symm⟩
    · rintro _ ⟨q, rfl⟩
      obtain ⟨y, rfl⟩ := (coronaCon (c0Sum D)).mkₐ_surjective (α := ℂ) q
      have hs : Tendsto (fun n => dKK (D n).set (F n).set) atTop (nhds 0) := by
        simpa only [F, dKK, Metric.hausdorffDist_comm] using hlim
      obtain ⟨x, hx⟩ := common_nearby D F hs y
      exact ⟨dot _ x, hx.symm⟩
  obtain ⟨Ψ, hcomp⟩ := equiv_of_commonRange _ _ (coronaToCommon_injective F)
    (coronaToCommon_injective D) hr
  refine ⟨Ψ, fun x y => ?_⟩
  change Ψ (dot _ x) = dot _ y ↔ Tendsto (fun n =>
    ‖(selectedProductCoordinates F x n).val - (selectedProductCoordinates D y n).val‖) atTop (nhds 0)
  simp only [chosen_coordinates]
  rw [← reducedMap_eq]
  constructor
  · intro h
    exact (hcomp (dot _ x)).symm.trans (congrArg (coronaToCommon D) h)
  · intro h
    apply coronaToCommon_injective D
    exact (hcomp (dot _ x)).trans h


private theorem tendsto_distBorel (A : Alg ι) (D : ℕ → Alg ι) (Ψ : CoronaIso
    (c0Sum (fun _ => A)) (c0Sum D))
    (hΨ : ∀ x y, Ψ (dot _ x) = dot _ y ↔ Tendsto (fun n =>
      ‖(selectedProductCoordinates (fun _ => A) x n).val - (selectedProductCoordinates D y n).val‖)
        atTop (nhds 0)) :
    IsTopologicallyTrivial Ψ := by
  let U := c0Sum (fun _ => A)
  let V := c0Sum D
  let : TopologicalSpace (MultBall U) := strictBall U
  let : TopologicalSpace (MultBall V) := strictBall V
  let : MeasurableSpace (MultBall U × MultBall V) := borel _
  let : BorelSpace (MultBall U × MultBall V) := ⟨rfl⟩
  let d (n : ℕ) (p : MultBall U × MultBall V) : ℝ :=
    ‖(selectedProductCoordinates (fun _ => A) p.1.val n).val - (selectedProductCoordinates D p.2.val n).val‖
  have hcont (E : ℕ → Alg ι) (n : ℕ) :
      @Continuous (MultBall (c0Sum E)) (E n).Elem (strictBall (c0Sum E)) _
        (fun m => selectedProductCoordinates E m.val n) :=
    continuous_iff_le_induced.mpr ((strictBall_eq_product E).le.trans (iInf_le _ n))
  have hc (n : ℕ) : Continuous (d n) :=
    (((continuous_subtype_val.comp (hcont (fun _ => A) n)).comp continuous_fst).sub
      ((continuous_subtype_val.comp (hcont D n)).comp continuous_snd)).norm
  let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hr : Tendsto r atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hset : {p : MultBall U × MultBall V | Ψ (dot _ p.1.val) = dot _ p.2.val} =
      ⋂ k : ℕ, ⋃ j : ℕ, ⋂ n : ℕ, ⋂ (_ : j ≤ n), {p | d n p ≤ r k} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    rw [show Ψ (dot U p.1.val) = dot V p.2.val ↔ _ from hΨ p.1.val p.2.val]
    change Tendsto (fun n => d n p) atTop (nhds 0) ↔ ∀ k, ∃ j, ∀ n, j ≤ n → d n p ≤ r k
    have hrpos (k : ℕ) : 0 < r k := by dsimp [r]; positivity
    have hn (n : ℕ) : dist (d n p) 0 = d n p := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ d n p from norm_nonneg _)]
    rw [Metric.tendsto_nhds]
    simp only [hn]
    constructor
    · intro h k
      exact eventually_atTop.mp ((h (r k) (hrpos k)).mono fun n hlt => hlt.le)
    · intro h ε hε
      have hev := Metric.tendsto_nhds.mp hr ε hε
      obtain ⟨k, hk⟩ := hev.exists
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (hrpos k)] at hk
      obtain ⟨j, hj⟩ := h k
      exact eventually_atTop.mpr ⟨j, fun n hn => (hj n hn).trans_lt hk⟩
  change MeasurableSet {p : MultBall U × MultBall V | Ψ (dot _ p.1.val) = dot _ p.2.val}
  rw [hset]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun j =>
    MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      (isClosed_le (hc n) continuous_const).measurableSet


private theorem productMultiplier_norm_le (D : ℕ → Alg ι) (v : BoundedProduct D) :
    ‖productMultiplier D v‖ ≤ ‖v‖ := by
  rw [← DoubleCentralizer.norm_fst]
  change ‖productLeft D v‖ ≤ ‖v‖
  unfold productLeft
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

private theorem multCoordinates_norm (D : ℕ → Alg ι) (m : Mult (c0Sum D)) :
    ‖multCoordinates D m‖ = ‖m‖ := by
  refine le_antisymm (lp.norm_le_of_forall_le (norm_nonneg _) (multCoordinates_le D m)) ?_
  have h := productMultiplier_norm_le D (multCoordinates D m)
  rw [productMultiplier_inverse] at h
  exact h

private theorem multCoordinates_isometry (D : ℕ → Alg ι) : Isometry (multCoordinates D) :=
  AddMonoidHomClass.isometry_of_norm
    (show Mult (c0Sum D) →+ BoundedProduct D from
      { toFun := multCoordinates D, map_zero' := multCoordinates_zero D, map_add' := multCoordinates_add D })
    (multCoordinates_norm D)

private def coordinateHom (D : ℕ → Alg ι) (n : ℕ) : Mult (c0Sum D) →⋆ₙₐ[ℂ] (D n).Elem where
  toFun m := multCoordinates D m n
  map_zero' := by
    have h := multCoordinates_zero D
    exact congrArg (fun v : BoundedProduct D => v n) h
  map_add' m m' := by
    have h := multCoordinates_add D m m'
    exact congrArg (fun v : BoundedProduct D => v n) h
  map_mul' m m' := by
    have h := multCoordinates_mul D m m'
    exact congrArg (fun v : BoundedProduct D => v n) h
  map_smul' c m := by
    have h := multCoordinates_smul D c m
    exact congrArg (fun v : BoundedProduct D => v n) h
  map_star' m := by
    have h := multCoordinates_star D m
    exact congrArg (fun v : BoundedProduct D => v n) h

private def coordinateToOperator (D : ℕ → Alg ι) (n : ℕ) :
    Mult (c0Sum D) →⋆ₙₐ[ℂ] B ι :=
  (D n).alg.subtype.toNonUnitalStarAlgHom.comp (coordinateHom D n)

private theorem coordinateToOperator_continuous (D : ℕ → Alg ι) (n : ℕ) :
    Continuous (coordinateToOperator D n) := by
  have h : Continuous (fun y : BoundedProduct D => y n) :=
    (lp.lipschitzWith_one_eval ∞ n).continuous
  have hc : Continuous (fun m : Mult (c0Sum D) => multCoordinates D m n) :=
    h.comp (f := multCoordinates D) (multCoordinates_isometry D).continuous
  exact continuous_subtype_val.comp hc

private def coordinateCut (D : ℕ → Alg ι) (a : Mult (c0Sum D)) (n : ℕ) :=
  nonUnitalGen ((fun x => (coordinateToOperator D n a) * x * (coordinateToOperator D n a)) '' (D n).set)

private theorem mem_cut_of_mem_small (D : ℕ → Alg ι) (a x : Mult (c0Sum D)) (n : ℕ)
    (hx : x ∈ smallHereditary (c0Sum D) a) :
    coordinateToOperator D n x ∈ (coordinateCut D a n).set := by
  let H := (coordinateCut D a n).alg.comap (coordinateToOperator D n)
  have hc : IsClosed (H : Set (Mult (c0Sum D))) :=
    (coordinateCut D a n).closed.preimage (coordinateToOperator_continuous D n)
  apply NonUnitalStarSubalgebra.topologicalClosure_minimal _ _ hc hx
  apply NonUnitalStarAlgebra.adjoin_le_iff.mpr
  rintro _ ⟨y, -, rfl⟩
  change coordinateToOperator D n (a * y * a) ∈ (coordinateCut D a n).set
  rw [map_mul, map_mul]
  exact (NonUnitalStarSubalgebra.le_topologicalClosure _)
    (NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨_, (multCoordinates D y n).property, rfl⟩)

private theorem coordinateCut_le (D : ℕ → Alg ι) (a : Mult (c0Sum D)) (n : ℕ) :
    (coordinateCut D a n).set ⊆ (D n).set := by
  refine NonUnitalStarSubalgebra.topologicalClosure_minimal _
    (t := (D n).alg.toNonUnitalStarSubalgebra) ?_ (D n).closed
  apply NonUnitalStarAlgebra.adjoin_le_iff.mpr
  rintro _ ⟨y, hy, rfl⟩
  have h := (multCoordinates D a n).property
  exact (D n).alg.mul_mem ((D n).alg.mul_mem h hy) h

private theorem eventually_isUnit_coordinates (D : ℕ → Alg ι) (a : Mult (c0Sum D))
    (ha : 1 - a ∈ Set.range (embedMult (c0Sum D))) :
    ∀ᶠ n in atTop, IsUnit (multCoordinates D a n) := by
  have hv := (embedded_iff_vanishes D (1 - a)).mp ha
  have h (n : ℕ) : multCoordinates D (1 - a) n = 1 - multCoordinates D a n := by
    have hs : multCoordinates D (1 - a) = multCoordinates D 1 - multCoordinates D a :=
      multCoordinates_sub D 1 a
    rw [hs]
    change sumCoordinates D (blockUnit D n) n - multCoordinates D a n = _
    rw [blockUnit_eval]
  filter_upwards [Metric.tendsto_nhds.mp hv 1 zero_lt_one] with n hn
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), h n] at hn
  have hi := isUnit_one_sub_of_norm_lt_one hn
  simpa only [sub_sub_cancel] using hi


private def singleProduct (D : ℕ → Alg ι) (n : ℕ) (x : (D n).Elem) : BoundedProduct D :=
  lp.single ∞ n x

private theorem singleProduct_self (D : ℕ → Alg ι) (n : ℕ) (x : (D n).Elem) :
    singleProduct D n x n = x := lp.single_apply_self (E := fun n => (D n).Elem) ∞ n x

private theorem singleProduct_other (D : ℕ → Alg ι) {n k : ℕ} (x : (D n).Elem) (h : k ≠ n) :
    singleProduct D n x k = 0 := lp.single_apply_ne (E := fun n => (D n).Elem) ∞ n x h

private theorem singleProduct_vanishes (D : ℕ → Alg ι) (n : ℕ) (x : (D n).Elem) :
    vanishes D (singleProduct D n x) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop n] with k hk
  change 0 = ‖singleProduct D n x k‖
  rw [singleProduct_other D x hk.ne', norm_zero]

private def singleMultiplier (D : ℕ → Alg ι) (n : ℕ) (x : (D n).Elem) : Mult (c0Sum D) :=
  productMultiplier D (singleProduct D n x)

private theorem multCoordinates_single (D : ℕ → Alg ι) (n : ℕ) (x : (D n).Elem) :
    multCoordinates D (singleMultiplier D n x) = singleProduct D n x :=
  multCoordinates_inverse D _


private theorem operator_smul_zero (c : ℂ) : c • (0 : B ι) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext k
  change c * (0 : L2 ι) k = 0
  simp only [lp.coeFn_zero, Pi.zero_apply, mul_zero]

open scoped CStarAlgebra in
private theorem cstarHom_continuous {X Y : Type} [NonUnitalCStarAlgebra X]
    [NonUnitalCStarAlgebra Y] (f : X →⋆ₙₐ[ℂ] Y) : Continuous f :=
  map_continuous f

set_option maxHeartbeats 500000 in
private def singleHom (D : ℕ → Alg ι) (n : ℕ) : (D n).Elem →⋆ₙₐ[ℂ] Mult (c0Sum D) where
  toFun := singleMultiplier D n
  map_zero' := by
    apply (multProductEquiv D).injective
    change multCoordinates D (singleMultiplier D n 0) = multCoordinates D 0
    rw [multCoordinates_single, show multCoordinates D 0 = 0 from multCoordinates_zero D]
    apply lp.ext
    funext k
    change singleProduct D n 0 k = 0
    by_cases h : k = n
    · subst k
      exact singleProduct_self D n 0
    · exact singleProduct_other D 0 h
  map_add' a b := by
    apply (multProductEquiv D).injective
    change multCoordinates D (singleMultiplier D n (a + b)) =
      multCoordinates D (singleMultiplier D n a + singleMultiplier D n b)
    rw [multCoordinates_add, multCoordinates_single, multCoordinates_single, multCoordinates_single]
    apply lp.ext
    funext k
    change singleProduct D n (a + b) k = singleProduct D n a k + singleProduct D n b k
    by_cases h : k = n
    · subst k
      simp only [singleProduct_self]
    · simp only [singleProduct_other D _ h, add_zero]
  map_mul' a b := by
    apply (multProductEquiv D).injective
    change multCoordinates D (singleMultiplier D n (a * b)) =
      multCoordinates D (singleMultiplier D n a * singleMultiplier D n b)
    rw [multCoordinates_mul, multCoordinates_single, multCoordinates_single, multCoordinates_single]
    apply lp.ext
    funext k
    change singleProduct D n (a * b) k = singleProduct D n a k * singleProduct D n b k
    by_cases h : k = n
    · subst k
      simp only [singleProduct_self]
    · simp only [singleProduct_other D _ h, mul_zero]
  map_smul' c a := by
    apply (multProductEquiv D).injective
    change multCoordinates D (singleMultiplier D n (c • a)) = multCoordinates D (c • singleMultiplier D n a)
    rw [multCoordinates_smul, multCoordinates_single, multCoordinates_single]
    apply lp.ext
    funext k
    change singleProduct D n (c • a) k = c • singleProduct D n a k
    by_cases h : k = n
    · subst k
      simp only [singleProduct_self]
    · rw [singleProduct_other D _ h, singleProduct_other D _ h]
      exact Subtype.ext (operator_smul_zero (ι := ι) c).symm
  map_star' a := by
    apply (multProductEquiv D).injective
    change multCoordinates D (singleMultiplier D n (star a)) = multCoordinates D (star (singleMultiplier D n a))
    rw [multCoordinates_star, multCoordinates_single, multCoordinates_single]
    apply lp.ext
    funext k
    change singleProduct D n (star a) k = star (singleProduct D n a k)
    by_cases h : k = n
    · subst k
      simp only [singleProduct_self]
    · simp only [singleProduct_other D _ h, star_zero]

private theorem singleHom_continuous (D : ℕ → Alg ι) (n : ℕ) :
    Continuous (singleHom D n) := by
  apply (AddMonoidHomClass.isometry_of_norm (singleHom D n) (fun x => ?_)).continuous
  change ‖singleMultiplier D n x‖ = ‖x‖
  rw [← multCoordinates_norm D _, multCoordinates_single]
  exact lp.norm_single (E := fun n => (D n).Elem) (by simp : (0 : ℝ≥0∞) < ∞) n x

private theorem singleHom_sandwich (D : ℕ → Alg ι) (a : Mult (c0Sum D)) (n : ℕ) (b : (D n).Elem) :
    singleHom D n (multCoordinates D a n * b * multCoordinates D a n) =
      a * singleHom D n b * a := by
  apply (multProductEquiv D).injective
  change multCoordinates D (singleMultiplier D n _) = multCoordinates D (a * singleMultiplier D n b * a)
  rw [multCoordinates_mul, multCoordinates_mul, multCoordinates_single, multCoordinates_single]
  apply lp.ext
  funext k
  change singleProduct D n (multCoordinates D a n * b * multCoordinates D a n) k =
    multCoordinates D a k * singleProduct D n b k * multCoordinates D a k
  by_cases h : k = n
  · subst k
    simp only [singleProduct_self]
  · simp only [singleProduct_other D _ h, mul_zero, zero_mul]

private theorem single_from_coordinateCut (D : ℕ → Alg ι) (a : Mult (c0Sum D)) (n : ℕ)
    (x : (D n).Elem) (hx : x.val ∈ (coordinateCut D a n).set) :
    singleHom D n x ∈ smallHereditary (c0Sum D) a := by
  let H := smallHereditary (c0Sum D) a
  let K := H.comap (singleHom D n)
  let e := (D n).alg.subtype.toNonUnitalStarAlgHom
  let C := K.map e
  have hK : IsClosed (K : Set (D n).Elem) := isClosed_closure.preimage (singleHom_continuous D n)
  have he : Topology.IsClosedEmbedding (fun z : (D n).Elem => z.val) :=
    (D n).closed.isClosedEmbedding_subtypeVal
  have hC : IsClosed (C : Set (B ι)) := he.isClosedMap _ hK
  have hle : (coordinateCut D a n).alg ≤ C := by
    refine NonUnitalStarSubalgebra.topologicalClosure_minimal _ ?_ hC
    apply NonUnitalStarAlgebra.adjoin_le_iff.mpr
    rintro _ ⟨y, hy, rfl⟩
    let z : (D n).Elem := ⟨y, hy⟩
    refine ⟨multCoordinates D a n * z * multCoordinates D a n, ?_, rfl⟩
    change singleHom D n (multCoordinates D a n * z * multCoordinates D a n) ∈ H
    rw [singleHom_sandwich]
    apply NonUnitalStarSubalgebra.le_topologicalClosure
    apply NonUnitalStarAlgebra.subset_adjoin
    refine ⟨singleHom D n z, (embedded_iff_vanishes D _).mpr ?_, rfl⟩
    change vanishes D (multCoordinates D (singleMultiplier D n z))
    rw [multCoordinates_single]
    exact singleProduct_vanishes D n z
  obtain ⟨y, hy, heq⟩ := hle hx
  have hyx : y = x := Subtype.ext heq
  exact hyx ▸ hy

private theorem coordinateCut_of_unit (D : ℕ → Alg ι) (a : Mult (c0Sum D)) (n : ℕ)
    (ha : IsUnit (multCoordinates D a n)) : (coordinateCut D a n).set = (D n).set := by
  apply Set.Subset.antisymm (coordinateCut_le D a n)
  intro x hx
  obtain ⟨u, hu⟩ := ha
  let y : (D n).Elem := (↑u⁻¹ : (D n).Elem) * ⟨x, hx⟩ * ↑u⁻¹
  apply NonUnitalStarSubalgebra.le_topologicalClosure
  apply NonUnitalStarAlgebra.subset_adjoin
  refine ⟨y.val, y.property, ?_⟩
  have h : multCoordinates D a n * y * multCoordinates D a n = ⟨x, hx⟩ := by
    rw [← hu]
    calc
      _ = (↑u * (↑u⁻¹ : (D n).Elem)) * ⟨x, hx⟩ * (↑u⁻¹ * ↑u) := by
        simp only [y, mul_assoc]
      _ = _ := by rw [Units.mul_inv, Units.inv_mul, one_mul, mul_one]
  exact congrArg Subtype.val h


private theorem cut_projection_is_unit (D : ℕ → Alg ι) (a : Mult (c0Sum D)) (n : ℕ)
    (hD : IsSimple (D n).set) (ha : ∃ b, a = star b * b)
    (p : Mult (c0Sum D)) (hp : p ∈ smallHereditary (c0Sum D) a)
    (hpp : p * p = p)
    (hc : ∀ x ∈ smallHereditary (c0Sum D) a, p * x = x * p)
    (hn : multCoordinates D p n ≠ 0) :
    ∀ x ∈ (coordinateCut D a n).set,
      coordinateToOperator D n p * x = x := by
  let C := coordinateCut D a n
  let q := coordinateToOperator D n p
  have hq : q ∈ C.set := mem_cut_of_mem_small D a p n hp
  have hqn : q ≠ 0 := fun h => hn (Subtype.ext h)
  have hqq : q * q = q := by
    change coordinateToOperator D n p * coordinateToOperator D n p = coordinateToOperator D n p
    rw [← map_mul, hpp]
  have hcentral (x : B ι) (hx : x ∈ C.set) : q * x = x * q := by
    let y : (D n).Elem := ⟨x, coordinateCut_le D a n hx⟩
    have heq := congrArg (coordinateToOperator D n) (hc _ (single_from_coordinateCut D a n y hx))
    rw [map_mul, map_mul] at heq
    have hy : coordinateToOperator D n (singleHom D n y) = x := by
      change (multCoordinates D (singleMultiplier D n y) n).val = _
      rw [multCoordinates_single, singleProduct_self]
    rwa [hy] at heq
  have ha' : ∃ b : (D n).Elem, multCoordinates D a n = star b * b := by
    obtain ⟨b, rfl⟩ := ha
    refine ⟨multCoordinates D b n, ?_⟩
    rw [multCoordinates_mul, multCoordinates_star]
    rfl
  have ha_ne : multCoordinates D a n ≠ 0 := by
    intro hz
    have hC : C.alg ≤ ⊥ := by
      refine NonUnitalStarSubalgebra.topologicalClosure_minimal _ ?_ ?_
      · apply NonUnitalStarAlgebra.adjoin_le_iff.mpr
        rintro _ ⟨x, hx, rfl⟩
        have eq : coordinateToOperator D n a = 0 := congrArg Subtype.val hz
        simp only [eq, zero_mul]
        exact NonUnitalStarAlgebra.mem_bot.mpr rfl
      · simpa only [NonUnitalStarAlgebra.coe_bot] using isClosed_singleton (x := (0 : B ι))
    exact hqn (NonUnitalStarAlgebra.mem_bot.mp (hC hq))
  have hC : IsSimple C.set := hereditary_simple (D n) hD (multCoordinates D a n) ha' ha_ne
  let J := {x ∈ C.set | x * q = x}
  have hJ : IsClosedIdealOf C.set J := by
    refine ⟨C.closed.inter (isClosed_eq (continuous_id.mul continuous_const) continuous_id),
      fun _ h => h.1, ⟨C.alg.zero_mem, zero_mul q⟩, ?_, ?_, ?_⟩
    · intro x hx y hy
      exact ⟨C.alg.add_mem hx.1 hy.1, by rw [add_mul, hx.2, hy.2]⟩
    · intro c x hx
      exact ⟨C.alg.smul_mem c hx.1, by rw [smul_mul_assoc, hx.2]⟩
    · intro x hx y hy
      refine ⟨⟨C.alg.mul_mem hx hy.1, ?_⟩, ⟨C.alg.mul_mem hy.1 hx, ?_⟩⟩
      · rw [mul_assoc, hy.2]
      · rw [mul_assoc, ← hcentral x hx, ← mul_assoc, hy.2]
  have hfull : J = C.set := (hC.2 J hJ).resolve_left
    (fun h => hqn (Set.mem_singleton_iff.mp (h ▸ (show q ∈ J from ⟨hq, hqq⟩))))
  intro x hx
  have hxJ : x ∈ J := hfull ▸ hx
  exact (hcentral x hx).trans hxJ.2

set_option maxHeartbeats 500000 in
set_option synthInstance.maxHeartbeats 60000 in
private theorem isolatedCoordinate_iso {P Q : Alg ι}
    (hP : IsSimple P.set) (hQ : IsSimple Q.set)
    (f : P.Elem →⋆ₙₐ[ℂ] Q.Elem) (hf : Function.Surjective f) :
    IsIso P Q := by
  let K : Set P.Elem := {x | f x = 0}
  let J := Subtype.val '' K
  have hc : IsClosed J := P.closed.isClosedEmbedding_subtypeVal.isClosedMap _
    (isClosed_eq (cstarHom_continuous f) continuous_const)
  have hJ : IsClosedIdealOf P.set J := by
    refine ⟨hc, fun x ⟨u, _, hu⟩ => hu ▸ u.property, ⟨0, map_zero f, rfl⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have h : f (x + y) = f x + f y := f.map_add x y
      change f x = 0 at hx
      change f y = 0 at hy
      exact ⟨x + y, h.trans (by rw [hx, hy, add_zero]), rfl⟩
    · rintro r _ ⟨x, hx, rfl⟩
      have h : f (r • x) = r • f x := f.map_smul' r x
      change f x = 0 at hx
      have hz : r • (0 : Q.Elem) = 0 := Subtype.ext (operator_smul_zero (ι := ι) r)
      exact ⟨r • x, h.trans (by rw [hx]; exact hz), rfl⟩
    · rintro x hx _ ⟨y, hy, rfl⟩
      let z : P.Elem := ⟨x, hx⟩
      exact ⟨⟨z * y, by change f (z * y) = 0; rw [map_mul, hy, mul_zero], rfl⟩,
        ⟨y * z, by change f (y * z) = 0; rw [map_mul, hy, zero_mul], rfl⟩⟩
  have hn : J ≠ P.set := by
    intro h
    apply hQ.1
    apply Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr Q.alg.zero_mem)
    intro y hy
    obtain ⟨x, hx⟩ := hf ⟨y, hy⟩
    obtain ⟨z, hz, heq⟩ := show x.val ∈ J from h ▸ x.property
    have eq : z = x := Subtype.ext heq
    exact Set.mem_singleton_iff.mpr (congrArg Subtype.val (hx.symm.trans (eq ▸ hz)))
  have h0 := (hP.2 J hJ).resolve_right hn
  have hinj : Function.Injective f := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply Subtype.ext
    have hdiff : (x - y).val ∈ J :=
      ⟨x - y, by change f (x - y) = 0; rw [map_sub, hxy, sub_self], rfl⟩
    exact Set.mem_singleton_iff.mp (h0 ▸ hdiff)
  have hone : f 1 = 1 := by
    obtain ⟨x, hx⟩ := hf 1
    calc
      f 1 = f 1 * f x := by rw [hx, mul_one]
      _ = f (1 * x) := (map_mul f _ _).symm
      _ = 1 := by rw [one_mul, hx]
  let g : P.Elem →⋆ₐ[ℂ] Q.Elem :=
    { toFun := f
      map_zero' := map_zero f
      map_one' := hone
      map_add' := map_add f
      map_mul' := map_mul f
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        change f (c • 1) = c • 1
        rw [map_smul, hone]
      map_star' := map_star f }
  exact ⟨StarAlgEquiv.ofBijective g ⟨hinj, hf⟩⟩


private def tailEmbedding (D : ℕ → Alg ι) (a : Mult (c0Sum D)) (n : ℕ)
    (ha : IsUnit (multCoordinates D a n)) :
    (D n).Elem →⋆ₙₐ[ℂ] smallHereditary (c0Sum D) a :=
  (singleHom D n).codRestrict _ (fun x => single_from_coordinateCut D a n x (by
    rw [coordinateCut_of_unit D a n ha]
    exact x.property))

private theorem single_one_central (D : ℕ → Alg ι) (n : ℕ) (x : Mult (c0Sum D)) :
    singleMultiplier D n 1 * x = x * singleMultiplier D n 1 := by
  apply (multProductEquiv D).injective
  change multCoordinates D (singleMultiplier D n 1 * x) =
    multCoordinates D (x * singleMultiplier D n 1)
  rw [multCoordinates_mul, multCoordinates_mul, multCoordinates_single]
  apply lp.ext
  funext k
  change singleProduct D n 1 k * multCoordinates D x k =
    multCoordinates D x k * singleProduct D n 1 k
  by_cases h : k = n
  · subst k
    rw [singleProduct_self, one_mul, mul_one]
  · rw [singleProduct_other D _ h, zero_mul, mul_zero]

private theorem single_one_orthogonal (D : ℕ → Alg ι) {m n : ℕ} (h : m ≠ n) :
    singleMultiplier D m 1 * singleMultiplier D n 1 = 0 := by
  apply (multProductEquiv D).injective
  change multCoordinates D (singleMultiplier D m 1 * singleMultiplier D n 1) = multCoordinates D 0
  rw [multCoordinates_mul, multCoordinates_single, multCoordinates_single,
    show multCoordinates D 0 = 0 from multCoordinates_zero D]
  apply lp.ext
  funext k
  change singleProduct D m 1 k * singleProduct D n 1 k = 0
  by_cases h' : k = m
  · subst k
    rw [singleProduct_other D _ h, mul_zero]
  · rw [singleProduct_other D _ h', zero_mul]


private theorem mul_single_of_coordinate_one (D : ℕ → Alg ι) (n : ℕ) (m : Mult (c0Sum D))
    (hm : multCoordinates D m n = 1) (x : (D n).Elem) :
    m * singleMultiplier D n x = singleMultiplier D n x := by
  apply (multProductEquiv D).injective
  change multCoordinates D (m * singleMultiplier D n x) =
    multCoordinates D (singleMultiplier D n x)
  rw [multCoordinates_mul, multCoordinates_single]
  apply lp.ext
  funext k
  change multCoordinates D m k * singleProduct D n x k = singleProduct D n x k
  by_cases h : k = n
  · subst k
    rw [hm, one_mul]
  · rw [singleProduct_other D _ h, mul_zero]

private theorem single_of_fixed (D : ℕ → Alg ι) (n : ℕ) (v : Mult (c0Sum D))
    (hv : singleMultiplier D n 1 * v = v) :
    singleMultiplier D n (multCoordinates D v n) = v := by
  apply (multProductEquiv D).injective
  change multCoordinates D (singleMultiplier D n (multCoordinates D v n)) = multCoordinates D v
  rw [multCoordinates_single]
  have h := congrArg (multCoordinates D) hv
  rw [multCoordinates_mul, multCoordinates_single] at h
  refine Eq.trans ?_ h
  apply lp.ext
  funext k
  change singleProduct D n (multCoordinates D v n) k = singleProduct D n 1 k * multCoordinates D v k
  by_cases hk : k = n
  · subst k
    rw [singleProduct_self, singleProduct_self, one_mul]
  · rw [singleProduct_other D _ hk, singleProduct_other D _ hk, zero_mul]

set_option maxHeartbeats 700000 in
set_option synthInstance.maxHeartbeats 60000 in
private theorem no_algebraic_c0_iso (A : Alg ι) (D : ℕ → Alg ι)
    (hA : IsSimple A.set) (hD : ∀ n, IsSimple (D n).set ∧ ¬ IsIso A (D n)) :
    ¬ AlgebraicallyIsomorphic (c0Sum (fun _ => A)) (c0Sum D) := by
  classical
  let F : ℕ → Alg ι := fun _ => A
  rintro ⟨_, a, b, ha, hb, hUa, hVb, θ, _, _⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_isUnit_coordinates F a hUa)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_isUnit_coordinates D b hVb)
  let Tail := {m : ℕ // M ≤ m}
  let E := smallHereditary (c0Sum F) a
  let G := smallHereditary (c0Sum D) b
  let e (m : Tail) : G := tailEmbedding D b m.val (hM _ m.property) 1
  let p (m : Tail) : E := θ.symm (e m)
  have hp_mem (m : Tail) : (p m).val ∈ E := (p m).property
  have hep (m : Tail) : e m * e m = e m := by
    change tailEmbedding D b m.val (hM _ m.property) 1 *
      tailEmbedding D b m.val (hM _ m.property) 1 = _
    rw [← map_mul, one_mul]
  have hpp (m : Tail) : (p m).val * (p m).val = (p m).val := by
    have h := congrArg θ.symm (hep m)
    rw [map_mul] at h
    exact congrArg Subtype.val h
  have hpcentral (m : Tail) (x : Mult (c0Sum F)) (hx : x ∈ E) :
      (p m).val * x = x * (p m).val := by
    have h : e m * θ ⟨x, hx⟩ = θ ⟨x, hx⟩ * e m :=
      Subtype.ext (single_one_central D m.val (θ ⟨x, hx⟩).val)
    have hh := congrArg θ.symm h
    simp only [map_mul, θ.symm_apply_apply] at hh
    exact congrArg Subtype.val hh
  have hporth {m m' : Tail} (hm : m ≠ m') :
      (p m).val * (p m').val = 0 := by
    have h : e m * e m' = 0 :=
      Subtype.ext (single_one_orthogonal D (fun h => hm (Subtype.ext h)))
    have hh := congrArg θ.symm h
    simp only [map_mul, map_zero] at hh
    exact congrArg Subtype.val hh
  have hex (m : Tail) : ∃ n, multCoordinates F (p m).val n ≠ 0 := by
    by_contra! h
    have hp0 : (p m).val = 0 := by
      apply (multProductEquiv F).injective
      change multCoordinates F (p m).val = multCoordinates F 0
      rw [show multCoordinates F 0 = 0 from multCoordinates_zero F]
      exact lp.ext (funext h)
    have he0 : e m = 0 := by
      have hp' : p m = 0 := Subtype.ext hp0
      have h' := congrArg θ hp'
      simpa only [p, θ.apply_symm_apply, map_zero] using h'
    have hz := congrArg (fun x : G => multCoordinates D x.val m.val) he0
    change multCoordinates D (singleMultiplier D m.val 1) m.val = multCoordinates D 0 m.val at hz
    rw [multCoordinates_single, singleProduct_self,
      show multCoordinates D 0 = 0 from multCoordinates_zero D] at hz
    exact (hD m.val).1.1 (by
      apply Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (D m.val).alg.zero_mem)
      intro x hx
      have hzero : (1 : (D m.val).Elem) = 0 := hz
      have hxx : (⟨x, hx⟩ : (D m.val).Elem) = 0 := by
        rw [← one_mul (⟨x, hx⟩ : (D m.val).Elem), hzero, zero_mul]
      exact Set.mem_singleton_iff.mpr (congrArg Subtype.val hxx))
  choose index hindex using hex
  have hinj : Function.Injective index := by
    intro m m' h
    by_contra hm
    let n := index m
    have hq := mem_cut_of_mem_small F a (p m').val n (hp_mem m')
    have hqnonzero : multCoordinates F (p m').val n ≠ 0 := by
      change multCoordinates F (p m').val (index m) ≠ 0
      rw [h]
      exact hindex m'
    have hx := cut_projection_is_unit F a n hA ha (p m).val (hp_mem m)
      (hpp m) (hpcentral m) (hindex m) _ hq
    have hzero := congrArg (coordinateToOperator F n) (hporth hm)
    rw [map_mul, map_zero, hx] at hzero
    exact hqnonzero (Subtype.ext hzero)
  have hearly : ∃ m : Tail, N ≤ index m := by
    by_contra! h
    let t : Tail → Fin N := fun m => ⟨index m, h m⟩
    have hi : Function.Injective t := fun _ _ eq => hinj (congrArg Fin.val eq)
    have : Finite Tail := Finite.of_injective t hi
    let u : ℕ → Tail := fun k => ⟨M + k, Nat.le_add_right M k⟩
    have : Infinite Tail := Infinite.of_injective u (fun _ _ eq => Nat.add_left_cancel (congrArg Subtype.val eq))
    exact not_finite Tail
  obtain ⟨m, hm⟩ := hearly
  let n := index m
  have hn := hN n hm
  have hpone : multCoordinates F (p m).val n = 1 := by
    apply Subtype.ext
    have h1 : (1 : B ι) ∈ (coordinateCut F a n).set := by
      rw [coordinateCut_of_unit F a n hn]
      exact A.alg.one_mem
    have h := cut_projection_is_unit F a n hA ha (p m).val (hp_mem m)
      (hpp m) (hpcentral m) (hindex m) 1 h1
    rwa [mul_one] at h
  let f : (D m.val).Elem →⋆ₙₐ[ℂ] A.Elem :=
    (coordinateHom F n).comp ((NonUnitalStarSubalgebraClass.subtype E).comp
      (θ.symm.toNonUnitalStarAlgHom.comp (tailEmbedding D b m.val (hM _ m.property))))

  have feval (y : (D m.val).Elem) :
      f y = multCoordinates F (θ.symm (tailEmbedding D b m.val (hM _ m.property) y)).val n :=
    rfl
  have hsurj : Function.Surjective f := by
    intro x
    let x' := tailEmbedding F a n hn x
    have hpx : p m * x' = x' :=
      Subtype.ext (mul_single_of_coordinate_one F n (p m).val hpone x)
    let y := multCoordinates D (θ x').val m.val
    have hy : tailEmbedding D b m.val (hM _ m.property) y = θ x' := by
      have h := congrArg θ hpx
      rw [map_mul] at h
      simp only [p, θ.apply_symm_apply] at h
      have hv : singleMultiplier D m.val 1 * (θ x').val = (θ x').val :=
        congrArg Subtype.val h
      exact Subtype.ext (single_of_fixed D m.val (θ x').val hv)
    refine ⟨y, ?_⟩
    rw [feval, hy, θ.symm_apply_apply]
    change multCoordinates F (singleMultiplier F n x) n = x
    rw [multCoordinates_single, singleProduct_self]

  obtain ⟨g⟩ := isolatedCoordinate_iso (hD m.val).1 hA f hsurj
  exact (hD m.val).2 ⟨g.symm⟩


def CoronaConclusion (A : Alg ι) (D : ℕ → Alg ι) :=
  let U := c0Sum (fun _ => A)
  let V := c0Sum D
  (∃ Ψ : CoronaIso U V, IsTopologicallyTrivial Ψ) ∧ ¬ AlgebraicallyIsomorphic U V
/-- Corollary 1.2, general form for simple blocks at vanishing KK distance. -/
theorem corona_general [Countable ι] (A : Alg ι) (D : ℕ → Alg ι)
    (hA : IsSimple A.set) (hD : ∀ n, IsSimple (D n).set ∧ ¬ IsIso A (D n))
    (hlim : Tendsto (fun n => dKK A.set (D n).set) atTop (nhds 0)) :
    CoronaConclusion A D := by
  obtain ⟨Ψ, hΨ⟩ := equal_productImages_mod_c0 A D hlim
  exact ⟨⟨Ψ, tendsto_distBorel A D Ψ hΨ⟩, no_algebraic_c0_iso A D hA hD⟩
/-- Corollary 1.2, instantiated with the witness of Theorem 1.1. -/
theorem corona_instantiated [Countable ι] (A : Alg ι) (hA : SimpleExact A)
    (hN : ContinuumNeighbours A) :
    (∃ D : ℕ → Alg ι, (∀ n, SimpleExact (D n) ∧ ¬ IsIso A (D n)) ∧
      Tendsto (fun n => dKKcb A.set (D n).set) atTop (nhds 0)) ∧
    ∀ D : ℕ → Alg ι, (∀ n, SimpleExact (D n) ∧ ¬ IsIso A (D n)) →
      Tendsto (fun n => dKKcb A.set (D n).set) atTop (nhds 0) → CoronaConclusion A D := by
  classical
  have near (ε : ℝ) (hε : 0 < ε) :
      ∃ C : Alg ι, (SimpleExact C ∧ ¬ IsIso A C) ∧ dKKcb A.set C.set < ε := by
    obtain ⟨F, hF, hinj⟩ := hN ε hε
    by_cases h₀ : IsIso A (F (fun _ => false))
    · refine ⟨F (fun _ => true), ⟨(hF _).1, ?_⟩, (hF _).2⟩
      intro h₁
      obtain ⟨e₀⟩ := h₀
      obtain ⟨e₁⟩ := h₁
      exact Bool.false_ne_true (congrFun (hinj _ _ ⟨e₀.symm.trans e₁⟩) 0)
    · exact ⟨F (fun _ => false), ⟨(hF _).1, h₀⟩, (hF _).2⟩
  refine ⟨?_, fun D hD hd => ?_⟩
  · choose D hD hd using fun n : ℕ => near (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨D, hD, squeeze_zero (fun n => ?_) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat⟩
    exact (Metric.hausdorffDist_nonneg : 0 ≤ dKK A.set (D n).set).trans (dKK_le_dKKcb _ _)
  · exact corona_general A D hA.2.1 (fun n => ⟨(hD n).1.2.1, (hD n).2⟩)
      (squeeze_zero (fun _ => Metric.hausdorffDist_nonneg)
        (fun n => dKK_le_dKKcb A.set (D n).set) hd)

end CloseCStarAlgebras
