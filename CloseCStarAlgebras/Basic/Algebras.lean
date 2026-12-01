module

public import CloseCStarAlgebras.Basic.Operators

/-! # Concrete C*-algebras

C*-algebras are norm-closed *-subalgebras of `B ι`, unital (`Alg`) or not necessarily unital
(`NAlg`). Generated algebras, isomorphisms, closed ideals, simplicity, commutants and centers, the
compact operators and the spatial tensor product.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

open scoped InnerProductSpace ENNReal Topology
open Filter

variable {ι κ μ : Type*}
def IsCStar (A : StarSubalgebra ℂ (B ι)) := IsClosed (A : Set (B ι))
structure Alg (ι : Type*) where
  alg : StarSubalgebra ℂ (B ι)
  closed : IsCStar alg
structure NAlg (ι : Type*) where
  alg : NonUnitalStarSubalgebra ℂ (B ι)
  closed : IsClosed (alg : Set (B ι))
abbrev Alg.set (A : Alg ι) : Set (B ι) := A.alg
abbrev NAlg.set (A : NAlg ι) : Set (B ι) := A.alg
abbrev Alg.Elem (A : Alg ι) := ↥A.alg
abbrev NAlg.Elem (A : NAlg ι) := ↥A.alg
instance (A : Alg ι) : CStarAlgebra A.Elem := StarSubalgebra.cstarAlgebra A.alg (h_closed := A.closed)
instance (A : NAlg ι) : NonUnitalCStarAlgebra A.Elem :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra A.alg (h_closed := A.closed)
def Alg.forget (A : Alg ι) : NAlg ι := ⟨A.alg.toNonUnitalStarSubalgebra, A.closed⟩
def cstarGen (s : Set (B ι)) : Alg ι :=
  ⟨(StarAlgebra.adjoin ℂ s).topologicalClosure, isClosed_closure⟩
def nonUnitalGen (s : Set (B ι)) : NAlg ι :=
  ⟨(NonUnitalStarAlgebra.adjoin ℂ s).topologicalClosure, isClosed_closure⟩
def IsIso (A : Alg ι) (C : Alg κ) := Nonempty (A.Elem ≃⋆ₐ[ℂ] C.Elem)
def IsNIso (A : NAlg ι) (C : NAlg κ) : Prop :=
  letI : SMul ℂ A.Elem := A.alg.instModule.toSMul
  letI : SMul ℂ C.Elem := C.alg.instModule.toSMul
  Nonempty (A.Elem ≃⋆ₐ[ℂ] C.Elem)
def IsClosedIdealOf (A J : Set (B ι)) : Prop :=
  IsClosed J ∧ J ⊆ A ∧ 0 ∈ J ∧ (∀ x ∈ J, ∀ y ∈ J, x+y ∈ J) ∧
  (∀ (c : ℂ), ∀ x ∈ J, c • x ∈ J) ∧
  ∀ x ∈ A, ∀ y ∈ J, x*y ∈ J ∧ y*x ∈ J
def IsSimple (A : Set (B ι)) := A ≠ {0} ∧ ∀ J, IsClosedIdealOf A J → J = {0} ∨ J = A
def commutant (S : Set (B ι)) := Set.centralizer S
def center (A : Alg ι) := A.set ∩ commutant A.set
def compactOps (ι : Type*) := nonUnitalGen {x : B ι | IsCompactOperator x}
private theorem compact_star {T : B ι} (hT : IsCompactOperator T) :
    IsCompactOperator (star T : B ι) := by
  classical
  let K := Metric.closedBall (0 : L2 ι) 1
  let S := T * star T
  have hS : IsCompactOperator S := hT.comp_clm (star T : B ι)
  have ht : TotallyBounded (S '' K) :=
    (hS.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (star T : B ι).toLinearMap zero_lt_one).mpr ?_
  change IsCompact (closure ((star T : B ι) '' K))
  apply isCompact_iff_totallyBounded_isComplete.mpr
  refine ⟨?_, isClosed_closure.isComplete⟩
  apply TotallyBounded.closure
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨centers, hcenters, hfinite, hcover⟩ :=
    (totallyBounded_iff_subset.mp ht) {p | dist p.1 p.2 < ε ^ 2 / 2}
      (Metric.dist_mem_uniformity (by positivity))
  have hpre (z : centers) : ∃ y ∈ K, S y = z.val := hcenters z.property
  choose y hy hyS using hpre
  let : Finite centers := hfinite.to_subtype
  refine ⟨Set.range (fun z => star T (y z)), Set.finite_range _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxc := hcover (Set.mem_image_of_mem S hx)
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hxc
  obtain ⟨z, hz, hdz⟩ := hxc
  let c : centers := ⟨z,hz⟩
  refine Set.mem_iUnion₂.mpr ⟨star T (y c), ⟨c,rfl⟩, Metric.mem_ball.mpr ?_⟩
  have hr : ‖x - y c‖ ≤ 2 := by
    have hx' : ‖x‖ ≤ 1 := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hx
    have hy' : ‖y c‖ ≤ 1 := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hy c
    exact (norm_sub_le _ _).trans (by linarith)
  have hlt : ‖S (x - y c)‖ < ε ^ 2 / 2 := by
    simpa only [map_sub, hyS c, dist_eq_norm] using hdz
  have hsq : ‖star T (x - y c)‖ ^ 2 ≤ ‖x - y c‖ * ‖S (x - y c)‖ := by
    have hinner := re_inner_le_norm (𝕜 := ℂ) (x - y c) (S (x - y c))
    change RCLike.re ⟪x - y c, T (star T (x - y c))⟫_ℂ ≤ _ at hinner
    rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_left,
      ← norm_sq_eq_re_inner (𝕜 := ℂ)] at hinner
    exact hinner
  rw [dist_eq_norm, ← map_sub]
  nlinarith [mul_le_mul_of_nonneg_right hr (norm_nonneg (S (x - y c))),
    norm_nonneg (star T (x - y c))]

private def compactSubalgebra : NonUnitalStarSubalgebra ℂ (B ι) where
  carrier := {T | IsCompactOperator T}
  zero_mem' := isCompactOperator_zero
  add_mem' := fun hT hS => hT.add hS
  smul_mem' := fun c _ hT => hT.smul c
  mul_mem' := fun hT _ => hT.comp_clm _
  star_mem' := compact_star

theorem mem_compactOps (x : B ι) : x ∈ (compactOps ι).set ↔ IsCompactOperator x := by
  change x ∈ closure ((NonUnitalStarAlgebra.adjoin ℂ
    ((compactSubalgebra : NonUnitalStarSubalgebra ℂ (B ι)) : Set (B ι))) : Set (B ι)) ↔ _
  rw [NonUnitalStarAlgebra.adjoin_eq]
  change x ∈ closure {T : B ι | IsCompactOperator T} ↔ _
  rw [isClosed_setOfPred_isCompactOperator.closure_eq]
  rfl
theorem compactOps_ideal : IsClosedIdealOf Set.univ (compactOps ι).set := by
  let K := compactOps ι
  refine ⟨K.closed, Set.subset_univ _, K.alg.zero_mem,
    fun x hx y hy => K.alg.add_mem hx hy, fun c x hx => K.alg.smul_mem c hx, ?_⟩
  intro x _ y hy
  have h := (mem_compactOps y).mp hy
  exact ⟨(mem_compactOps _).mpr (h.clm_comp x), (mem_compactOps _).mpr (h.comp_clm x)⟩

def tensors (s : Set (B ι)) (t : Set (B κ)) :=
  {x | ∃ a ∈ s, ∃ b ∈ t, x = a ⊗ₒ b}
def spatial (A : Alg ι) (C : Alg κ) := cstarGen (tensors A.set C.set)
scoped infixr:70 " ⊗ₛ " => spatial
def spatialIdeal (A : Set (B ι)) (J : NAlg κ) := nonUnitalGen (tensors A J.set)
private theorem coordinate_norm_sq (x : L2 ι) : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x

private theorem coordinate_summable (x : L2 ι) : Summable (fun i => ‖x i‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
    (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

private theorem mem_l2_of_summable_sq {f : ι → ℂ} (h : Summable (fun i => ‖f i‖ ^ 2)) :
    Memℓp f 2 := by
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using h

private def restrictCoordsAux (e : ι ↪ κ) :
    {R : L2 κ →L[ℂ] L2 ι // ‖R‖ ≤ 1} := by
  let R (x : L2 κ) : L2 ι :=
    ⟨fun i => x (e i), mem_l2_of_summable_sq ((coordinate_summable x).comp_injective e.injective)⟩
  let f : L2 κ →ₗ[ℂ] L2 ι :=
    { toFun := R
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h (x : L2 κ) : ‖f x‖ ≤ 1 * ‖x‖ := by
    change ‖R x‖ ≤ 1 * ‖x‖
    rw [one_mul]
    have hs : ‖R x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [coordinate_norm_sq, coordinate_norm_sq]
      exact Summable.tsum_le_tsum_of_inj e e.injective (fun _ _ => sq_nonneg _)
        (fun _ => le_rfl) (coordinate_summable (R x)) (coordinate_summable x)
    nlinarith [norm_nonneg (R x), norm_nonneg x]
  exact ⟨f.mkContinuous 1 h, f.mkContinuous_norm_le zero_le_one h⟩

private abbrev restrictCoords (e : ι ↪ κ) : L2 κ →L[ℂ] L2 ι :=
  (restrictCoordsAux e).val

private theorem restrictCoords_apply (e : ι ↪ κ) (x : L2 κ) (i : ι) :
    restrictCoords e x i = x (e i) := rfl

private theorem extend_sq (e : ι ↪ κ) (x : L2 ι) (j : κ) :
    ‖Function.extend e (fun i => x i) 0 j‖ ^ 2 =
      Function.extend e (fun i => ‖x i‖ ^ 2) 0 j := by
  by_cases h : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := h
    rw [e.injective.extend_apply, e.injective.extend_apply]
  · simp [Function.extend_apply' _ _ _ h]

private def extendCoordsAux (e : ι ↪ κ) : {E : L2 ι →L[ℂ] L2 κ // ‖E‖ ≤ 1} := by
  let E (x : L2 ι) : L2 κ :=
    ⟨Function.extend e (fun i => x i) 0, mem_l2_of_summable_sq <| by
      simp only [extend_sq]
      exact (summable_extend_zero e.injective).mpr (coordinate_summable x)⟩
  let f : L2 ι →ₗ[ℂ] L2 κ := by
    refine { toFun := E, map_add' := ?_, map_smul' := ?_ }
    · intro x y
      apply lp.ext
      funext j
      change Function.extend e (fun i => (x + y) i) 0 j =
        Function.extend e (fun i => x i) 0 j + Function.extend e (fun i => y i) 0 j
      by_cases h : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := h
        simp only [e.injective.extend_apply, lp.coeFn_add, Pi.add_apply]
      · simp [Function.extend_apply' _ _ _ h]
    · intro c x
      apply lp.ext
      funext j
      change Function.extend e (fun i => (c • x) i) 0 j =
        c • Function.extend e (fun i => x i) 0 j
      by_cases h : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := h
        simp only [e.injective.extend_apply]
        rfl
      · simp [Function.extend_apply' _ _ _ h]
  have h (x : L2 ι) : ‖f x‖ ≤ 1 * ‖x‖ := by
    change ‖E x‖ ≤ 1 * ‖x‖
    rw [one_mul]
    have hs : ‖E x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [coordinate_norm_sq, coordinate_norm_sq]
      change (∑' j, ‖Function.extend e (fun i => x i) 0 j‖ ^ 2) = _
      simp only [extend_sq, tsum_extend_zero e.injective]
    nlinarith [norm_nonneg (E x), norm_nonneg x]
  exact ⟨f.mkContinuous 1 h, f.mkContinuous_norm_le zero_le_one h⟩

private abbrev extendCoords (e : ι ↪ κ) : L2 ι →L[ℂ] L2 κ :=
  (extendCoordsAux e).val

private theorem extendCoords_apply (e : ι ↪ κ) (x : L2 ι) (i : ι) :
    extendCoords e x (e i) = x i :=
  e.injective.extend_apply _ _ _

private theorem extendCoords_apply_off (e : ι ↪ κ) (x : L2 ι) (j : κ)
    (h : ¬∃ i, e i = j) : extendCoords e x j = 0 :=
  Function.extend_apply' _ _ _ h

private theorem norm_restrictCoords_le (e : ι ↪ κ) : ‖restrictCoords e‖ ≤ 1 :=
  (restrictCoordsAux e).property

private theorem norm_extendCoords_le (e : ι ↪ κ) : ‖extendCoords e‖ ≤ 1 :=
  (extendCoordsAux e).property

private theorem coordinate_delta (i j : ι) (h : j ≠ i) : delta i j = 0 := by
  classical
  change lp.single (E := fun _ : ι => ℂ) 2 i 1 j = 0
  exact lp.single_apply_ne _ _ _ h

private theorem coordinate_delta_self (i : ι) : delta i i = 1 := by
  classical
  change lp.single (E := fun _ : ι => ℂ) 2 i 1 i = 1
  exact lp.single_apply_self _ _ _

private theorem extendCoords_delta (e : ι ↪ κ) (i : ι) :
    extendCoords e (delta i) = delta (e i) := by
  apply lp.ext
  funext j
  change extendCoords e (delta i) j = delta (e i) j
  by_cases h : ∃ k, e k = j
  · obtain ⟨k, rfl⟩ := h
    rw [extendCoords_apply]
    by_cases hk : k = i
    · subst k
      rw [coordinate_delta_self, coordinate_delta_self]
    · rw [coordinate_delta i k hk, coordinate_delta _ _ (fun h => hk (e.injective h))]
  · rw [extendCoords_apply_off _ _ _ h, coordinate_delta _ _ (fun hji => h ⟨i,hji.symm⟩)]

private def fiberIndex (α : Type*) (j : κ) : α ↪ α × κ :=
  ⟨fun i => (i,j), fun _ _ h => congrArg Prod.fst h⟩

open Classical in
private theorem restrict_fiber_extend (j k : κ) (x : L2 ι) :
    restrictCoords (fiberIndex ι j) (extendCoords (fiberIndex ι k) x) =
      if j = k then x else 0 := by
  classical
  apply lp.ext
  funext i
  rw [restrictCoords_apply]
  by_cases h : j = k
  · subst k
    simp only [ite_true]
    exact extendCoords_apply _ _ _
  · have hoff : ¬∃ l, fiberIndex ι k l = fiberIndex ι j i := by
      rintro ⟨l, hl⟩
      exact h (congrArg Prod.snd hl).symm
    simp [h, extendCoords_apply_off _ _ _ hoff]

private def matrixAction [Fintype κ] (M : CStarMatrix κ κ (B ι)) : B (ι × κ) :=
  ∑ j, ∑ k, extendCoords (fiberIndex ι j) ∘L M j k ∘L restrictCoords (fiberIndex ι k)

private theorem matrixAction_fiber [Fintype κ] (M : CStarMatrix κ κ (B ι))
    (x : L2 (ι × κ)) (j : κ) :
    restrictCoords (fiberIndex ι j) (matrixAction M x) =
      ∑ k, M j k (restrictCoords (fiberIndex ι k) x) := by
  classical
  simp only [matrixAction, sum_apply, ContinuousLinearMap.comp_apply,
    map_sum, restrict_fiber_extend]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

private theorem operator_ext_fiber {T S : B (ι × κ)}
    (h : ∀ x (j : κ), restrictCoords (fiberIndex ι j) (T x) =
      restrictCoords (fiberIndex ι j) (S x)) : T = S := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext p
  obtain ⟨i,j⟩ := p
  exact congrArg (fun y : L2 ι => y i) (h x j)

private theorem matrixAction_mul [Fintype κ] (M N : CStarMatrix κ κ (B ι)) :
    matrixAction (M * N) = matrixAction M * matrixAction N := by
  apply operator_ext_fiber
  intro x j
  simp only [mul_apply_eq_comp, matrixAction_fiber, map_sum, CStarMatrix.mul_apply,
    sum_apply]
  exact Finset.sum_comm

open Classical in
private theorem delta_as_single (i : ι) :
    delta i = lp.single (E := fun _ : ι => ℂ) 2 i 1 := by
  classical
  unfold delta
  rfl

private theorem operator_ext_basis {T S : B ι} (h : ∀ i, T (delta i) = S (delta i)) :
    T = S := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  intro i
  ext1
  simpa only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
    ← delta_as_single] using h i

private theorem matrixAction_delta_fiber [Fintype κ]
    (M : CStarMatrix κ κ (B ι)) (i : ι) (k j : κ) :
    restrictCoords (fiberIndex ι j) (matrixAction M (delta (i,k))) = M j k (delta i) := by
  classical
  have hd : extendCoords (fiberIndex ι k) (delta i) = delta (i,k) :=
    extendCoords_delta (fiberIndex ι k) i
  rw [← hd, matrixAction_fiber]
  simp only [restrict_fiber_extend]
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

private theorem matrixAction_coeff [Fintype κ]
    (M : CStarMatrix κ κ (B ι)) (i j : ι) (k l : κ) :
    matrixAction M (delta (i,k)) (j,l) = M l k (delta i) j :=
  congrArg (fun y : L2 ι => y j) (matrixAction_delta_fiber M i k l)

private theorem delta_inner_coord (i : ι) (x : L2 ι) : ⟪delta i, x⟫_ℂ = x i := by
  classical
  rw [delta_as_single, lp.inner_single_left]
  simp [RCLike.inner_apply]

private theorem star_basis_coeff (T : B ι) (i j : ι) :
    (star T) (delta i) j = star (T (delta j) i) := by
  rw [← delta_inner_coord, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, delta_inner_coord]
  rfl

private def matrixRepresentation (α κ : Type*) [Fintype κ] :
    CStarMatrix κ κ (B α) →⋆ₙₐ[ℂ] B (α × κ) where
  toFun := matrixAction
  map_zero' := by simp [matrixAction]
  map_add' M N := by
    apply operator_ext_fiber
    intro x j
    simp only [add_apply, map_add, matrixAction_fiber,
      CStarMatrix.add_apply, Finset.sum_add_distrib]
  map_smul' r M := by
    apply operator_ext_fiber
    intro x j
    simp only [smul_apply, map_smul, matrixAction_fiber,
      CStarMatrix.smul_apply, Finset.smul_sum, MonoidHom.id_apply]
  map_mul' := matrixAction_mul
  map_star' M := by
    apply operator_ext_basis
    rintro ⟨i,k⟩
    apply lp.ext
    funext p
    obtain ⟨j,l⟩ := p
    change matrixAction (star M) (delta (i,k)) (j,l) =
      (star (matrixAction M)) (delta (i,k)) (j,l)
    rw [matrixAction_coeff, CStarMatrix.star_apply, star_basis_coeff,
      star_basis_coeff, matrixAction_coeff]

private theorem matrixRepresentation_injective (α κ : Type*) [Fintype κ] :
    Function.Injective (matrixRepresentation α κ) := by
  intro M N h
  apply CStarMatrix.ext
  intro j k
  apply operator_ext_basis
  intro i
  exact (matrixAction_delta_fiber M i k j).symm.trans <|
    (congrArg (fun T : B (α × κ) => restrictCoords (fiberIndex α j)
      (T (delta (i,k)))) h).trans (matrixAction_delta_fiber N i k j)

private def sectionIndex (α : Type*) (F : Finset κ) : (α × F) ↪ (α × κ) :=
  ⟨fun p : α × F => (p.1, p.2.val), by
    intro p q h
    apply Prod.ext
    · exact congrArg (fun z : α × κ => z.1) h
    · exact Subtype.ext (congrArg (fun z : α × κ => z.2) h)⟩

private def compress (T : B (ι × κ)) (F : Finset κ) : B (ι × F) :=
  restrictCoords (sectionIndex ι F) ∘L T ∘L extendCoords (sectionIndex ι F)

private theorem norm_compress_le (T : B (ι × κ)) (F : Finset κ) : ‖compress T F‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let e := sectionIndex ι F
  change ‖restrictCoords e (T (extendCoords e x))‖ ≤ ‖T‖ * ‖x‖
  calc
    _ ≤ ‖T (extendCoords e x)‖ := by
      simpa only [one_mul] using
        (restrictCoords e).le_of_opNorm_le (norm_restrictCoords_le e) _
    _ ≤ ‖T‖ * ‖extendCoords e x‖ := T.le_opNorm _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [one_mul] using (extendCoords e).le_of_opNorm_le (norm_extendCoords_le e) x

private def truncate (F : Finset κ) : B (ι × κ) :=
  extendCoords (sectionIndex ι F) ∘L restrictCoords (sectionIndex ι F)

private theorem norm_truncate_le (F : Finset κ) : ‖(truncate F : B (ι × κ))‖ ≤ 1 := by
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  simpa only [one_mul] using mul_le_mul (norm_extendCoords_le (sectionIndex ι F))
    (norm_restrictCoords_le (sectionIndex ι F)) (norm_nonneg _) zero_le_one

private theorem truncate_delta (F : Finset κ) (p : ι × κ) (hp : p.2 ∈ F) :
    truncate F (delta p) = delta p := by
  let e := sectionIndex ι F
  have h (x : L2 (ι × F)) : restrictCoords e (extendCoords e x) = x := by
    apply lp.ext
    funext i
    rw [restrictCoords_apply, extendCoords_apply]
  obtain ⟨i,k⟩ := p
  have hd := extendCoords_delta e (i,⟨k,hp⟩)
  change extendCoords e (restrictCoords e (delta (i,k))) = delta (i,k)
  rw [← show extendCoords e (delta (i, (⟨k,hp⟩ : F))) = delta (i,k) from hd, h]

private theorem tendsto_truncate (x : L2 (ι × κ)) :
    Filter.Tendsto (fun F : Finset κ => truncate F x) Filter.atTop (𝓝 x) := by
  classical
  let : DecidableEq (ι × κ) := Classical.decEq _
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨s, hs⟩ := Metric.tendsto_atTop.mp
    (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x) (ε / 2) (by positivity)
  refine ⟨s.image Prod.snd, fun F hF => ?_⟩
  let y : L2 (ι × κ) := ∑ p ∈ s, lp.single 2 p (x p)
  have hy : dist y x < ε / 2 := hs s le_rfl
  have hx : ‖x - y‖ < ε / 2 := by rwa [dist_comm, dist_eq_norm] at hy
  have hfix : truncate F y = y := by
    unfold y
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hδ : lp.single (E := fun _ : ι × κ => ℂ) 2 p (x p) = x p • delta p := by
      rw [delta_as_single, ← lp.single_smul, smul_eq_mul, mul_one]
    rw [hδ, map_smul, truncate_delta F p (hF (Finset.mem_image_of_mem _ hp))]
  have hstep : ‖truncate F x - y‖ ≤ ‖x - y‖ := by
    calc
      _ = ‖truncate F (x - y)‖ := by rw [map_sub, hfix]
      _ ≤ _ := by
        simpa only [one_mul] using
          (truncate F : B (ι × κ)).le_of_opNorm_le (norm_truncate_le F) (x - y)
  calc
    dist (truncate F x) x ≤ dist (truncate F x) y + dist y x := dist_triangle _ _ _
    _ < ε := by rw [dist_eq_norm (truncate F x) y]; linarith

private theorem norm_le_of_compress (T : B (ι × κ)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ F, ‖compress T F‖ ≤ C) : ‖T‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  have hconst : Tendsto (fun _ : Finset κ => T x) atTop (𝓝 (T x)) := tendsto_const_nhds
  have hlim₂ := (T.continuous.tendsto x).comp (tendsto_truncate x)
  have he₁ : Filter.Tendsto (fun F : Finset κ => dist (T x) (truncate F (T x)))
      Filter.atTop (𝓝 0) := by
    simpa using hconst.dist (tendsto_truncate (T x))
  have he₂ : Filter.Tendsto (fun F : Finset κ => dist (T x) (T (truncate F x)))
      Filter.atTop (𝓝 0) := by
    simpa using hconst.dist hlim₂
  have hlim : Filter.Tendsto (fun F : Finset κ =>
      dist (T x) (truncate F (T x)) + dist (T x) (T (truncate F x)) + C * ‖x‖)
      Filter.atTop (𝓝 (C * ‖x‖)) := by
    simpa only [add_zero, zero_add] using (he₁.add he₂).add_const (C * ‖x‖)
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
  intro F
  have hstep : dist (truncate F (T x)) (truncate F (T (truncate F x))) ≤
      dist (T x) (T (truncate F x)) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    simpa only [one_mul] using (truncate F : B (ι × κ)).le_of_opNorm_le
      (norm_truncate_le F) (T x - T (truncate F x))
  have hcompressed : ‖truncate F (T (truncate F x))‖ ≤ C * ‖x‖ := by
    let e := sectionIndex ι F
    change ‖extendCoords e (compress T F (restrictCoords e x))‖ ≤ _
    calc
      _ ≤ ‖compress T F (restrictCoords e x)‖ := by
        simpa only [one_mul] using (extendCoords e).le_of_opNorm_le (norm_extendCoords_le e) _
      _ ≤ C * ‖restrictCoords e x‖ := (compress T F).le_of_opNorm_le (h F) _
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hC
        simpa only [one_mul] using (restrictCoords e).le_of_opNorm_le (norm_restrictCoords_le e) x
  calc
    ‖T x‖ = dist (T x) 0 := (dist_zero_right _).symm
    _ ≤ dist (T x) (truncate F (T x)) + dist (truncate F (T x)) 0 := dist_triangle _ _ _
    _ ≤ _ := by
      have htri := dist_triangle (truncate F (T x)) (truncate F (T (truncate F x))) 0
      simp only [dist_zero_right] at htri ⊢
      linarith

private theorem compress_tensor_sum {m : ℕ} (a : Fin m → B ι) (b : Fin m → B κ)
    (F : Finset κ) :
    compress (∑ r, a r ⊗ₒ b r) F =
      matrixRepresentation ι F (CStarMatrix.ofMatrix (fun l k : F =>
        ∑ r, b r (delta k.val) l.val • a r)) := by
  classical
  apply operator_ext_basis
  rintro ⟨i,k⟩
  apply lp.ext
  funext p
  obtain ⟨j,l⟩ := p
  change restrictCoords (sectionIndex ι F)
    ((∑ r, a r ⊗ₒ b r) (extendCoords (sectionIndex ι F) (delta (i,k)))) (j,l) =
      matrixAction _ (delta (i,k)) (j,l)
  rw [restrictCoords_apply, extendCoords_delta, matrixAction_coeff]
  change (∑ r, a r ⊗ₒ b r) (delta (i,k.val)) (j,l.val) =
    (∑ r, b r (delta k.val) l.val • a r) (delta i) j
  simp only [sum_apply, lp.coeFn_sum, Finset.sum_apply, tensor_coeff,
    smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    mul_comm]

private theorem norm_matrix_image {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (f : A →⋆ₙₐ[ℂ] B μ) (hf : Function.Injective f)
    {J : Type*} [Fintype J]
    (M : CStarMatrix J J A) :
    ‖matrixRepresentation μ J (CStarMatrix.mapₙₐ f M)‖ = ‖M‖ := by
  have hmap : Function.Injective (CStarMatrix.mapₙₐ (n := J) f) := by
    intro X Y hXY
    apply CStarMatrix.ext
    intro i j
    apply hf
    exact congrArg (fun Z : CStarMatrix J J (B μ) => Z i j) hXY
  let rep := (matrixRepresentation μ J).comp (CStarMatrix.mapₙₐ f)
  exact (NonUnitalStarAlgHom.isometry rep
    ((matrixRepresentation_injective μ J).comp hmap)).norm_map_of_map_zero
      (map_zero rep) M

private theorem norm_compress_tensor_sum (A : Alg ι)
    (β : A.Elem →⋆ₐ[ℂ] B μ) (hβ : Function.Injective β)
    {m : ℕ} (a : Fin m → A.Elem) (b : Fin m → B κ) (F : Finset κ) :
    ‖compress (∑ r, β (a r) ⊗ₒ b r) F‖ =
      ‖compress (∑ r, (a r).val ⊗ₒ b r) F‖ := by
  classical
  let : CStarAlgebra A.Elem := StarSubalgebra.cstarAlgebra A.alg (h_closed := A.closed)
  let : PartialOrder A.Elem := CStarAlgebra.spectralOrder _
  let : StarOrderedRing A.Elem := CStarAlgebra.spectralOrderedRing _
  let M : CStarMatrix F F A.Elem :=
    CStarMatrix.ofMatrix (fun l k : F => ∑ r, b r (delta k.val) l.val • a r)
  let f := β.toNonUnitalStarAlgHom
  let g := A.alg.subtype.toNonUnitalStarAlgHom
  have hentry (l k : F) (u : A.Elem →⋆ₙₐ[ℂ] B μ) :
      CStarMatrix.mapₙₐ u M l k = ∑ r, b r (delta k.val) l.val • u (a r) := by
    change u (∑ r, b r (delta k.val) l.val • a r) = _
    simp only [map_sum, map_smul]
  have hf : CStarMatrix.mapₙₐ f M =
      CStarMatrix.ofMatrix (fun l k : F => ∑ r, b r (delta k.val) l.val • β (a r)) :=
    CStarMatrix.ext fun l k => hentry l k f
  have hg : CStarMatrix.mapₙₐ g M =
      CStarMatrix.ofMatrix (fun l k : F => ∑ r, b r (delta k.val) l.val • (a r).val) := by
    apply CStarMatrix.ext
    intro l k
    change g (∑ r, b r (delta k.val) l.val • a r) = _
    simp only [map_sum, map_smul]
    rfl
  rw [compress_tensor_sum, compress_tensor_sum, ← hf, ← hg,
    norm_matrix_image f hβ, norm_matrix_image g Subtype.val_injective]

theorem spatial_rep_norm (A : Alg ι) (β : A.Elem →⋆ₐ[ℂ] B μ) (h : Function.Injective β)
    {m : ℕ} (a : Fin m → A.Elem) (b : Fin m → B κ) :
    ‖∑ i, β (a i) ⊗ₒ b i‖ = ‖∑ i, (a i).val ⊗ₒ b i‖ := by
  apply le_antisymm
  · apply norm_le_of_compress _ (norm_nonneg _)
    intro F
    rw [norm_compress_tensor_sum A β h a b F]
    exact norm_compress_le _ F
  · apply norm_le_of_compress _ (norm_nonneg _)
    intro F
    rw [← norm_compress_tensor_sum A β h a b F]
    exact norm_compress_le _ F

end CloseCStarAlgebras
