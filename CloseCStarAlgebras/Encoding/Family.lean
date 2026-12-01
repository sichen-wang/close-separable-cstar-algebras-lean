module

public import CloseCStarAlgebras.Encoding.Stars
public import CloseCStarAlgebras.Simple.Corner

/-! # Proof of Theorem 1.1

The encoded simple algebras, the countability of the fibres of the isomorphism relation, and
continuum many isomorphism classes near the algebra of the zero sequence (end of Section 5).
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

open scoped Cardinal ENNReal

private instance : Countable (EncIndex HIndex) := by
  have (n : ℕ) : Countable (Sites n) := (Set.countable_range (sample n)).to_subtype
  infer_instance

private instance : Nonempty (EncIndex HIndex) :=
  ⟨(⟨0, ⟨_, Set.mem_range_self ((0 : Fin 4), ⟨0, by norm_num⟩)⟩⟩, (1, 1, 0))⟩

open scoped InnerProductSpace ENNReal Topology
open Set Filter

private theorem one_not_compact {ι : Type} [Infinite ι] :
    ¬ IsCompactOperator (1 : B ι) := by
  classical
  intro h
  let : FiniteDimensional ℂ (L2 ι) := FiniteDimensional.of_isCompactOperator_id h
  have hn : Orthonormal ℂ (delta (ι := ι)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hc : ⟪delta i, delta j⟫_ℂ = delta j i := by
      rw [delta, lp.inner_single_left]
      simp [RCLike.inner_apply]
    rw [hc]
    by_cases hij : i = j
    · subst j
      simp [delta]
    · simp [delta, hij]
  let := hn.linearIndependent.finite
  exact not_finite ι

private theorem free_compacts_disjoint : A.set ∩ (compactOps G).set = {0} := by
  have hI : IsClosedIdealOf A.set (A.set ∩ (compactOps G).set) := by
    refine ⟨A.closed.inter (compactOps G).closed, inter_subset_left, ⟨A.alg.zero_mem,
      (compactOps G).alg.zero_mem⟩, ?_, ?_, ?_⟩
    · intro a ha b hb
      exact ⟨A.alg.add_mem ha.1 hb.1, (compactOps G).alg.add_mem ha.2 hb.2⟩
    · intro s a ha
      exact ⟨A.alg.smul_mem ha.1 s, (compactOps G).alg.smul_mem s ha.2⟩
    · intro a ha b hb
      have hc := (compactOps_ideal (ι := G)).2.2.2.2.2 a trivial b hb.2
      exact ⟨⟨A.alg.mul_mem ha hb.1, hc.1⟩, ⟨A.alg.mul_mem hb.1 ha, hc.2⟩⟩
  rcases powers.2 _ hI with h | h
  · exact h
  · let : Infinite G := Infinite.of_injective s FreeGroup.of_injective
    have hm : 1 ∈ A.set ∩ (compactOps G).set := h.symm ▸ A.alg.one_mem
    exact (one_not_compact ((mem_compactOps _).mp hm.2)).elim

private theorem encodingAmbient_exact : IsExact encodingAmbient := by
  apply exact_star_sum
  intro n
  exact exact_spatial A _ free_exact (exact_spatial _ _
    (exact_split_compacts A free_exact free_compacts_disjoint) (exact_unitized_compacts ℕ))

private theorem cstarGen_subset {ι : Type} {D : Alg ι} {X : Set (B ι)} (h : X ⊆ D.set) :
    (cstarGen X).set ⊆ D.set :=
  StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le h) D.closed

private theorem cstarGen_has {ι : Type} {X : Set (B ι)} {x : B ι} (h : x ∈ X) :
    x ∈ (cstarGen X).set :=
  subset_closure (StarAlgebra.subset_adjoin ℂ X h)

private theorem starSum_mono {ι : Type} {D E : ℕ → Alg ι}
    (h : ∀ n, (D n).set ⊆ (E n).set) : (starSum D).set ⊆ (starSum E).set := by
  apply cstarGen_subset
  rintro _ ⟨n, f, rfl⟩
  let g : C(StarSpace n, (E n).Elem) :=
    ⟨fun x => ⟨(f x).val, h n (f x).property⟩,
      (continuous_subtype_val.comp f.continuous).subtype_mk _⟩
  have he : sectionBlock f = sectionBlock g := by
    funext site
    unfold sectionBlock
    split <;> rfl
  have ho : sectionOp f = sectionOp g := by
    unfold sectionOp
    congr
  exact cstarGen_has ⟨n, g, ho⟩

open Classical in
private theorem delta_coord {ι : Type*} (i j : ι) :
    (delta i : L2 ι) j = if i = j then 1 else 0 := by
  classical
  simp [delta, lp.single_apply, Pi.single_apply, eq_comm]

private theorem op_ext_basis {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S T : L2 ι →L[ℂ] E}
    (h : ∀ i, S (delta i) = T (delta i)) : S = T := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  intro i
  ext1
  exact h i

private theorem rightLeg_one_split (ι κ : Type*) : rightLeg ι (1 : B κ) = 1 := by
  classical
  apply op_ext_basis
  rintro ⟨i,k⟩
  apply lp.ext
  funext p
  obtain ⟨j,l⟩ := p
  change rightLeg ι (1 : B κ) (delta (i,k)) (j,l) = delta (i,k) (j,l)
  refine (blockDiag_coeff (fun _ => (1 : B κ)) _ i j k l).trans ?_
  rw [one_apply_eq_self, delta_coord, delta_coord]
  by_cases h : i = j <;> simp [h]

private theorem tensor_one_split {ι κ : Type*} (a : B ι) :
    a ⊗ₒ (1 : B κ) = leftLeg κ a := by
  rw [opTensor, rightLeg_one_split, mul_one]

private theorem tensor_smul_right_split {ι κ : Type*} (a : B ι) (b : B κ) (z : ℂ) :
    a ⊗ₒ (z • b) = z • (a ⊗ₒ b) := by
  classical
  apply op_ext_basis
  rintro ⟨i,k⟩
  apply lp.ext
  funext p
  obtain ⟨j,l⟩ := p
  simp only [tensor_coeff, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

private theorem tensor_add_right_split {ι κ : Type*} (a : B ι) (b d : B κ) :
    a ⊗ₒ (b + d) = a ⊗ₒ b + a ⊗ₒ d := by
  apply op_ext_basis
  rintro ⟨i,k⟩
  apply lp.ext
  funext p
  obtain ⟨j,l⟩ := p
  simp only [add_apply, lp.coeFn_add, Pi.add_apply, tensor_coeff]
  exact mul_add _ _ _

private theorem tensor_add_left_split {ι κ : Type*} (a c : B ι) (b : B κ) :
    (a + c) ⊗ₒ b = a ⊗ₒ b + c ⊗ₒ b := by
  apply op_ext_basis
  rintro ⟨i,k⟩
  apply lp.ext
  funext p
  obtain ⟨j,l⟩ := p
  simp only [add_apply, lp.coeFn_add, Pi.add_apply, tensor_coeff]
  exact add_mul _ _ _

private theorem tensor_smul_left_split {ι κ : Type*} (a : B ι) (b : B κ) (z : ℂ) :
    (z • a) ⊗ₒ b = z • (a ⊗ₒ b) := by
  apply op_ext_basis
  rintro ⟨i,k⟩
  apply lp.ext
  funext p
  obtain ⟨j,l⟩ := p
  simp only [tensor_coeff, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_assoc _ _ _

private def leftLegHom (ι κ : Type*) : B ι →⋆ₐ[ℂ] B (ι × κ) where
  toFun := leftLeg κ
  map_one' := by simp [leftLeg, rightLeg_one_split]
  map_mul' a b := by
    simp only [← tensor_one_split, tensor_mul, mul_one]
  map_zero' := by
    rw [← tensor_one_split]
    exact norm_eq_zero.mp (by rw [tensor_norm, norm_zero, zero_mul])
  map_add' a b := by simp only [← tensor_one_split, tensor_add_left_split]
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      ← tensor_one_split, tensor_smul_left_split]
    simp [tensor_one_split, leftLeg, rightLeg_one_split]
  map_star' a := by
    simp only [← tensor_one_split, tensor_star, star_one]

private def amplifyPHom : B (G × G) →⋆ₐ[ℂ] B HIndex :=
  (conjEquiv (Equiv.prodAssoc G G ℕ)).toStarAlgHom.comp (leftLegHom (G × G) ℕ)

private theorem compact_of_range_finite {ι : Type*} (d : B ι)
    (h : FiniteDimensional ℂ (LinearMap.range d.toLinearMap)) : IsCompactOperator d := by
  let R := LinearMap.range d.toLinearMap
  let _ : FiniteDimensional ℂ R := h
  let f : L2 ι →L[ℂ] R := d.codRestrict R (fun x => ⟨x, rfl⟩)
  have hf : IsCompactOperator f := isCompactOperator_of_locallyCompactSpace_dom f
  exact hf.clm_comp R.subtypeL

private theorem reindex_delta_split {ι κ : Type*} (e : ι ≃ κ) (i : ι) :
    reindex e (delta i) = delta (e i) := by
  classical
  apply lp.ext
  funext j
  rw [← e.apply_symm_apply j, reindex_apply, delta_coord, delta_coord, e.apply_eq_iff_eq]

private theorem conj_coeff_split {ι κ : Type*} (e : ι ≃ κ) (x : B ι) (i j : ι) :
    conjEquiv e x (delta (e i)) (e j) = x (delta i) j := by
  rw [conjEquiv, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    ← reindex_delta_split, LinearIsometryEquiv.symm_apply_apply, reindex_apply]

open Classical in
private theorem leftLeg_coeff_split {ι κ : Type*} (a : B ι) (i j : ι) (k l : κ) :
    leftLeg κ a (delta (i,k)) (j,l) = a (delta i) j * (if k = l then 1 else 0) := by
  rw [← tensor_one_split, tensor_coeff, one_apply_eq_self, delta_coord]

private theorem amplifyP_tensor (a b : B G) :
    amplifyP (a ⊗ₒ b) = a ⊗ₒ leftLeg ℕ b := by
  apply op_ext_basis
  rintro ⟨i,k,m⟩
  apply lp.ext
  funext v
  obtain ⟨j,l,n⟩ := v
  change conjEquiv (Equiv.prodAssoc G G ℕ) (leftLeg ℕ (a ⊗ₒ b))
      (delta ((Equiv.prodAssoc G G ℕ) ((i,k),m))) ((Equiv.prodAssoc G G ℕ) ((j,l),n)) =
    (a ⊗ₒ leftLeg ℕ b) (delta (i,k,m)) (j,l,n)
  rw [conj_coeff_split, leftLeg_coeff_split, tensor_coeff, tensor_coeff, leftLeg_coeff_split, mul_assoc]

private theorem inner_delta_split {ι : Type*} (i : ι) (x : L2 ι) :
    ⟪delta i, x⟫_ℂ = x i := by
  classical
  simp [delta, lp.inner_single_left]

private def matrixUnit {ι : Type*} (i j : ι) : B ι :=
  InnerProductSpace.rankOne ℂ (delta i) (delta j)

private theorem matrixUnit_apply {ι : Type*} (i j : ι) (x : L2 ι) :
    matrixUnit i j x = x j • delta i := by
  simp [matrixUnit, inner_delta_split]

private theorem matrixUnit_mem_compact {ι : Type*} (i j : ι) :
    matrixUnit i j ∈ (compactOps ι).set := by
  apply (mem_compactOps _).2
  let R : Submodule ℂ (L2 ι) := ℂ ∙ delta i
  let f : L2 ι →L[ℂ] R := (matrixUnit i j).codRestrict R (fun x => by
    rw [matrixUnit_apply]
    exact Submodule.smul_mem R _ (Submodule.mem_span_singleton_self (delta i)))
  have hf : IsCompactOperator f := isCompactOperator_of_locallyCompactSpace_dom f
  exact hf.clm_comp R.subtypeL

private theorem matrixUnit_prod {ι κ : Type*} (i j : ι) (k l : κ) :
    matrixUnit (i,k) (j,l) = matrixUnit i j ⊗ₒ matrixUnit k l := by
  classical
  apply op_ext_basis
  rintro ⟨a,b⟩
  apply lp.ext
  funext p
  obtain ⟨c,d⟩ := p
  simp only [tensor_coeff, matrixUnit_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    delta_coord, Prod.mk.injEq]
  by_cases h₁ : a = j <;> by_cases h₂ : b = l <;>
    by_cases h₃ : i = c <;> by_cases h₄ : k = d <;> simp [h₁, h₂, h₃, h₄]

private def tensorRight {ι κ : Type*} (a : B ι) : B κ →L[ℂ] B (ι × κ) :=
  LinearMap.mkContinuous
    { toFun := (a ⊗ₒ ·)
      map_add' := tensor_add_right_split a
      map_smul' := fun z b => tensor_smul_right_split a b z }
    ‖a‖ (fun b => (tensor_norm a b).le)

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
  rw [dist_eq_norm, norm_sub_rev, show b - cutoff s * b = (1 - cutoff s) * b by rw [sub_mul, one_mul]]
  have hnorm : ‖(1 - cutoff s) * b‖ ≤ ε / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity : 0 ≤ ε / 2)
    intro x hx
    have hx' : x ∈ Metric.closedBall (0 : L2 ι) 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.le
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

private theorem compact_mem_closure_units {ι : Type*} {b : B ι}
    (hb : IsCompactOperator b) :
    b ∈ (Submodule.span ℂ (Set.range (fun p : ι × ι => matrixUnit p.1 p.2))).topologicalClosure := by
  let M := (Submodule.span ℂ (Set.range (fun p : ι × ι => matrixUnit p.1 p.2))).topologicalClosure
  have hRank (i : ι) (x : L2 ι) : InnerProductSpace.rankOne ℂ (delta i) x ∈ M := by
    have h := ((InnerProductSpace.rankOne ℂ (delta i) : L2 ι →L⋆[ℂ] B ι).continuous.tendsto x).comp
      (cutoff_tendsto x)
    have hM : IsClosed (M : Set (B ι)) := Submodule.isClosed_topologicalClosure _
    apply hM.mem_of_tendsto h
    apply Filter.Eventually.of_forall
    intro s
    change InnerProductSpace.rankOne ℂ (delta i) (cutoff s x) ∈ M
    rw [cutoff_apply, map_sum]
    apply Submodule.sum_mem
    intro j hj
    rw [map_smulₛₗ]
    exact M.smul_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(i,j), rfl⟩))
  apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (cutoff_compact_tendsto b hb)
  apply Filter.Eventually.of_forall
  intro s
  rw [cutoff, Finset.sum_mul]
  apply M.sum_mem
  intro i hi
  change (InnerProductSpace.rankOne ℂ (delta i) (delta i)).comp b ∈ M
  rw [InnerProductSpace.rankOne_comp]
  exact hRank i _

private theorem isSeparable_compactOps {ι : Type*} [Countable ι] :
    TopologicalSpace.IsSeparable (compactOps ι).set := by
  let S := Set.range (fun p : ι × ι => matrixUnit p.1 p.2)
  have hs := ((Set.countable_range (fun p : ι × ι => matrixUnit p.1 p.2)).isSeparable.span
    (R := ℂ)).closure
  apply hs.mono
  intro b hb
  exact compact_mem_closure_units ((mem_compactOps b).mp hb)

private theorem cstarGen_le {α : Type*} {X : Set (B α)} {A : StarSubalgebra ℂ (B α)}
    (hA : IsClosed (A : Set (B α))) (hX : X ⊆ A) : (cstarGen X).alg ≤ A :=
  StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le hX) hA

private theorem cstarGen_mem {α : Type*} {X : Set (B α)} {x : B α} (hx : x ∈ X) :
    x ∈ (cstarGen X).set :=
  subset_closure (StarAlgebra.subset_adjoin ℂ X hx)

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
    let : Countable (D ∪ star D : Set (B α)) := hC.to_subtype
    rw [Submonoid.closure_eq_mrange]
    exact Set.countable_range _
  have hs : TopologicalSpace.IsSeparable ((cstarGen X).set) := by
    rw [show (cstarGen X).set = (cstarGen D).set from congrArg SetLike.coe he]
    exact hsD
  exact hs.separableSpace

private abbrev secondAmbient := splitCompacts A

private abbrev thirdAmbient := cstarGen (compactOps ℕ).set

private theorem compact_tensor_mem (a : A.Elem) {b : B KIndex} (hb : b ∈ (compactOps KIndex).set) :
    a.val ⊗ₒ b ∈ Ustar.set := by
  let f := tensorRight (κ := KIndex) a.val
  have hc : IsClosed (f ⁻¹' Ustar.set) := Ustar.closed.preimage f.continuous
  apply closure_minimal _ hc (compact_mem_closure_units ((mem_compactOps b).mp hb))
  intro z hz
  refine Submodule.span_induction (p := fun z _ => f z ∈ Ustar.set) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨⟨⟨i,k⟩,⟨j,l⟩⟩, rfl⟩
    have hi : matrixUnit i j ∈ secondAmbient.set :=
      cstarGen_has (Or.inr (matrixUnit_mem_compact i j))
    have hk : matrixUnit k l ∈ thirdAmbient.set := cstarGen_has (matrixUnit_mem_compact k l)
    change a.val ⊗ₒ matrixUnit (i,k) (j,l) ∈ Ustar.set
    rw [matrixUnit_prod]
    exact spatial_generator a (spElem (⟨_, hi⟩ : secondAmbient.Elem) (⟨_, hk⟩ : thirdAmbient.Elem))
  · rw [map_zero]
    exact Ustar.alg.zero_mem
  · intro x y _ _ hx hy
    rw [map_add]
    exact Ustar.alg.add_mem hx hy
  · intro c x _ hx
    rw [map_smul]
    exact Ustar.alg.smul_mem hx c

private theorem ideal_in_ambient : I0.set ⊆ Ustar.set := by
  change (spatialIdeal A.set (compactOps KIndex)).set ⊆ Ustar.set
  rw [spatialIdeal_dense]
  refine closure_minimal ?_ Ustar.closed
  change Submodule.span ℂ (tensors A.set (compactOps KIndex).set) ≤
    Ustar.alg.toSubalgebra.toSubmodule
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,b,hb,rfl⟩
  exact compact_tensor_mem ⟨a,ha⟩ hb

private theorem pi_in_ambient {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (g : G) :
    (piDef t g).val ∈ secondAmbient.set := by
  have hreg : (leftReg G g).val ∈ secondAmbient.set := cstarGen_has
    (Or.inl (cstarGen_has ⟨g, rfl⟩))
  rcases eq_or_lt_of_le ht.1 with hz | hp
  · subst t
    simpa [piDef] using hreg
  have hc := compact_of_range_finite _ (pi_finiteRank ⟨hp, ht.2⟩ g)
  have hmem : (piDef t g).val - (leftReg G g).val ∈ secondAmbient.set :=
    cstarGen_has (Or.inr ((mem_compactOps _).mpr hc))
  have H : (piDef t g).val - (leftReg G g).val + (leftReg G g).val ∈ secondAmbient.set :=
    secondAmbient.alg.add_mem hmem hreg
  rwa [sub_add_cancel] at H

private theorem F_in_ambient {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    (F t).set ⊆ Ustar.set := by
  apply cstarGen_subset
  rintro _ (hx | ⟨x,hx,rfl⟩)
  · exact ideal_in_ambient hx
  · have hcl : IsClosed (Ustar.alg.comap amplifyPHom : Set (B (G × G))) :=
      Ustar.closed.preimage (map_continuous amplifyPHom)
    have hle : (P t).alg ≤ Ustar.alg.comap amplifyPHom := by
      apply cstarGen_le hcl
      rintro _ ⟨g,rfl⟩
      change amplifyP ((leftReg G g).val ⊗ₒ (piDef t g).val) ∈ Ustar.set
      rw [amplifyP_tensor, ← tensor_one_split]
      exact spatial_generator (⟨_, cstarGen_has ⟨g, rfl⟩⟩ : A.Elem)
        (spElem (⟨_, pi_in_ambient ht g⟩ : secondAmbient.Elem) (1 : thirdAmbient.Elem))
    exact hle hx

private theorem parameter_mem (n : ℕ) : parameter n ∈ Ico (0 : ℝ) 1 := by
  have hpow : (2 : ℝ)⁻¹ ^ (n + 4) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  exact ⟨by unfold parameter; positivity, hpow⟩

private theorem encoded_in_ambient (α : Bits) : (encoded α).set ⊆ encodingAmbient.set := by
  apply starSum_mono
  intro n
  apply F_in_ambient
  split
  · exact parameter_mem n
  · norm_num

private theorem spatial_separable {ι κ : Type} (D : Alg ι) (E : Alg κ)
    [TopologicalSpace.SeparableSpace D.Elem] [TopologicalSpace.SeparableSpace E.Elem] :
    TopologicalSpace.SeparableSpace (D ⊗ₛ E).Elem := by
  apply generated_span_separable
  let f : D.Elem × E.Elem → B (ι × κ) := fun p => p.1.val ⊗ₒ p.2.val
  have hleft : Continuous (leftLeg κ : B ι → B (ι × κ)) := map_continuous (leftLegHom ι κ)
  have hright : Continuous (rightLeg ι : B κ → B (ι × κ)) := by
    have h := (map_continuous (conjEquiv (Equiv.prodComm ι κ)).symm.toStarAlgHom).comp
      (map_continuous (leftLegHom κ ι))
    convert h using 1
    funext b
    exact ((conjEquiv (Equiv.prodComm ι κ)).symm_apply_apply (rightLeg ι b)).symm
  have hf : Continuous f :=
    (hleft.comp (continuous_subtype_val.comp continuous_fst)).mul
      (hright.comp (continuous_subtype_val.comp continuous_snd))
  have he : tensors D.set E.set = range f := by
    ext z
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      exact ⟨(⟨a,ha⟩,⟨b,hb⟩),rfl⟩
    · rintro ⟨⟨a,b⟩,rfl⟩
      exact ⟨a,a.property,b,b.property,rfl⟩
  rw [he]
  exact TopologicalSpace.isSeparable_range hf

private theorem Ustar_separable : TopologicalSpace.SeparableSpace Ustar.Elem := by
  let : TopologicalSpace.SeparableSpace A.Elem :=
    generated_span_separable (Set.countable_range (fun g : G => (leftReg G g).val)).isSeparable
  have hA : TopologicalSpace.IsSeparable A.set := by
    have he : range (fun x : A.Elem => x.val) = A.set := by
      ext x
      exact ⟨fun ⟨a, ha⟩ => ha ▸ a.property, fun hx => ⟨⟨x,hx⟩, rfl⟩⟩
    rw [← he]
    exact TopologicalSpace.isSeparable_range continuous_subtype_val
  let : TopologicalSpace.SeparableSpace secondAmbient.Elem :=
    generated_span_separable (hA.union isSeparable_compactOps)
  let : TopologicalSpace.SeparableSpace thirdAmbient.Elem :=
    generated_span_separable isSeparable_compactOps
  let : TopologicalSpace.SeparableSpace (secondAmbient ⊗ₛ thirdAmbient).Elem :=
    spatial_separable secondAmbient thirdAmbient
  exact spatial_separable A (secondAmbient ⊗ₛ thirdAmbient)

private theorem starSpace_compact (n : ℕ) : CompactSpace (StarSpace n) := by
  apply isCompact_iff_compactSpace.mp
  have he : starSet n = ⋃ j : Fin (n+4), ray n j '' Icc (0 : ℝ) 1 := by
    ext z
    simp only [starSet, mem_ofPred_eq, mem_iUnion, mem_image, eq_comm]
  rw [he]
  exact isCompact_iUnion fun j =>
    isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)

private theorem sectionOp_continuous {ι : Type} {D : Alg ι} {n : ℕ} :
    Continuous (sectionOp (D := D) (n := n)) := by
  classical
  let : CompactSpace (StarSpace n) := starSpace_compact n
  have geom (f : C(StarSpace n, D.Elem)) (i j : Σ n, Sites n) (k l : ι) :
      sectionOp f (delta (i,k)) (j,l) =
        @ite ℂ (i = j) (Classical.propDecidable _) (sectionBlock f i (delta k) l) 0 :=
    blockDiag_coeff _ (section_bounded f) i j k l
  have hAdd (f g : C(StarSpace n, D.Elem)) : sectionOp (f + g) = sectionOp f + sectionOp g := by
    apply op_ext_basis
    rintro ⟨i,k⟩
    apply lp.ext
    funext j
    obtain ⟨j,l⟩ := j
    simp only [geom, add_apply, lp.coeFn_add, Pi.add_apply]
    by_cases hij : i = j
    · simp only [hij, ite_true]
      unfold sectionBlock
      split
      · rfl
      · simp
    · simp [hij]
  have hSmul (c : ℂ) (f : C(StarSpace n, D.Elem)) : sectionOp (c • f) = c • sectionOp f := by
    apply op_ext_basis
    rintro ⟨i,k⟩
    apply lp.ext
    funext j
    obtain ⟨j,l⟩ := j
    simp only [geom, smul_apply, lp.coeFn_smul, Pi.smul_apply]
    by_cases hij : i = j
    · simp only [hij, ite_true]
      unfold sectionBlock
      split <;> simp
    · simp [hij]
  let L : C(StarSpace n, D.Elem) →ₗ[ℂ] B (EncIndex ι) :=
    { toFun := sectionOp, map_add' := hAdd, map_smul' := hSmul }
  have hnorm (f : C(StarSpace n, D.Elem)) : ‖L f‖ ≤ 1 * ‖f‖ := by
    change ‖sectionOp f‖ ≤ _
    rw [sectionOp, norm_blockDiag, one_mul]
    let : Nonempty (Σ n, Sites n) :=
      ⟨⟨0, ⟨_, mem_range_self ((0 : Fin 4), ⟨0, by norm_num⟩)⟩⟩⟩
    apply ciSup_le
    intro i
    unfold sectionBlock
    split
    · exact ContinuousMap.norm_coe_le_norm f _
    · simp
  exact (L.mkContinuous 1 hnorm).continuous

private theorem encodingAmbient_separable :
    TopologicalSpace.SeparableSpace encodingAmbient.Elem := by
  let : TopologicalSpace.SeparableSpace Ustar.Elem := Ustar_separable
  apply generated_span_separable
  have he : {z | ∃ (n : ℕ) (f : C(StarSpace n, Ustar.Elem)), z = sectionOp f} =
      ⋃ n : ℕ, range (sectionOp (D := Ustar) (n := n)) := by
    ext z
    simp only [mem_ofPred_eq, mem_iUnion, mem_range, eq_comm]
  rw [he]
  apply TopologicalSpace.IsSeparable.iUnion
  intro n
  let : CompactSpace (StarSpace n) := starSpace_compact n
  exact TopologicalSpace.isSeparable_range sectionOp_continuous

theorem encoding_setup : Nonempty (Embedding encodingAmbient) ∧
    IsExact encodingAmbient ∧ TopologicalSpace.SeparableSpace encodingAmbient.Elem ∧
    ∀ α, (encoded α).set ⊆ encodingAmbient.set := by
  let := encodingAmbient_separable
  exact ⟨embedding_exists encodingAmbient encodingAmbient_exact, encodingAmbient_exact,
    encodingAmbient_separable, encoded_in_ambient⟩
def encodingEmbedding := Classical.choice encoding_setup.1
def encodedSimple (α : Bits) := simpleLimit encodingEmbedding (encoded α)

private theorem simple_encoded (α : Bits) : SimpleExact (encodedSimple α) := by
  let := encoding_setup.2.2.1
  exact simpleLimit_properties encodingAmbient encoding_setup.2.1 encodingEmbedding
    (encoded α) (encoding_setup.2.2.2 α)

set_option synthInstance.maxHeartbeats 100000 in
private theorem iso_transport {ι κ μ : Type} {D : NAlg ι} {E : NAlg κ} {J : NAlg μ}
    (h : IsNIso D E) (h' : IsNIso D J) : IsNIso E J := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := h'
  exact ⟨e.symm.trans e'⟩

/-- Theorem 1.1, proof, only countably many parameters occur in each simple isomorphism class. -/
theorem countable_fibres (α : Bits) : {β | IsIso (encodedSimple α) (encodedSimple β)}.Countable := by
  classical
  let := encoding_setup.2.2.1
  let := (simple_encoded α).1
  obtain ⟨hinv, T, hT, hrep⟩ := countable_invariant (encodedSimple α)
  let Z := {β | IsIso (encodedSimple α) (encodedSimple β)}
  have hex (β : Z) : ∃ q : T, IsNIso (projCorner q.val) (encoded β.val).forget := by
    have hβ := simpleLimit_corner encodingAmbient encoding_setup.2.1 encodingEmbedding
      (encoded β.val) (encoding_setup.2.2.2 β.val)
    obtain ⟨p, hp⟩ := (hinv (encodedSimple β.val) β.property (encoded β.val).forget).mpr hβ
    obtain ⟨q, hq, heq⟩ := hrep p
    exact ⟨⟨q, hq⟩, iso_transport heq hp⟩
  choose f hf using hex
  let := hT.to_subtype
  have hinj : Function.Injective f := by
    intro β γ h
    have hγ := hf γ
    rw [← h] at hγ
    exact Subtype.ext (encoding_injective β.val γ.val (iso_transport (hf β) hγ))
  exact hinj.countable.to_set

private def tailBits (N : ℕ) (α : Bits) (n : ℕ) : Bool :=
  if n < N then false else α (n - N)

private theorem tailBits_injective (N : ℕ) : Function.Injective (tailBits N) := by
  intro α β h
  funext n
  simpa [tailBits, Nat.not_lt.mpr (Nat.le_add_left N n), Nat.add_sub_cancel] using
    congrFun h (n + N)

private theorem select_bits (s : Setoid Bits) (hc : ∀ α, {β | s.r α β}.Countable) :
    ∃ f : Bits → Bits, ∀ α β, s.r (f α) (f β) → α = β := by
  classical
  let q : Bits → Quotient s := Quotient.mk s
  have hsurj : Function.Surjective q := by
    intro y
    refine Quotient.inductionOn y (fun x => ⟨x, rfl⟩)
  have hex (y : Quotient s) : Nonempty ({x | q x = y} ↪ ℕ) := by
    obtain ⟨a, rfl⟩ := hsurj y
    apply (Cardinal.le_def _ _).mp
    rw [Cardinal.mk_nat, Cardinal.mk_le_aleph0_iff]
    exact ((hc a).mono (fun x hx => s.symm (Quotient.exact hx))).to_subtype
  let g (y : Quotient s) := Classical.choice (hex y)
  let pack (x : Bits) : Σ y : Quotient s, {x | q x = y} := ⟨q x, x, rfl⟩
  have hpack : Function.Injective pack := by
    intro a b hab
    exact congrArg (fun y : Σ y : Quotient s, {x | q x = y} => y.2.val) hab
  let e : (Σ y : Quotient s, {x | q x = y}) ↪ Quotient s × ℕ :=
    (Function.Embedding.sigmaMap (Function.Embedding.refl _) g).trans
      (Equiv.sigmaEquivProd _ _).toEmbedding
  have hcBits : Cardinal.mk Bits = Cardinal.continuum := by
    simp only [Bits, Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.mk_bool,
      Cardinal.mk_nat, Cardinal.two_power_aleph0]
  have hle := Cardinal.mk_le_of_injective (e.injective.comp hpack)
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat, hcBits] at hle
  have hinfty : Cardinal.aleph0 ≤ Cardinal.mk (Quotient s) := by
    by_contra! hf
    have hprod : Cardinal.mk (Quotient s) * Cardinal.aleph0 ≤ Cardinal.aleph0 := by
      calc
        _ ≤ Cardinal.aleph0 * Cardinal.aleph0 := by
          simpa only [mul_comm (Cardinal.mk (Quotient s)) Cardinal.aleph0] using
            (mul_le_mul_right hf.le Cardinal.aleph0)
        _ = Cardinal.aleph0 := by rw [Cardinal.mul_eq_max le_rfl le_rfl, max_self]
    exact (not_le_of_gt Cardinal.aleph0_lt_continuum) (hle.trans hprod)
  rw [Cardinal.mul_eq_max hinfty le_rfl, max_eq_left hinfty, ← hcBits] at hle
  obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hle
  refine ⟨fun a => (hsurj (f a)).choose, fun a b hab => f.injective ?_⟩
  exact ((hsurj (f a)).choose_spec.symm.trans (Quotient.sound hab)).trans
    (hsurj (f b)).choose_spec

/-- Theorem 1.1, proof, continuum many isomorphism classes near the constant zero sequence. -/
theorem neighbours_of_zero : SimpleExact (encodedSimple (fun _ => false)) ∧
    ∀ ε > (0:ℝ), ∃ f : Bits → Bits, (∀ α, SimpleExact (encodedSimple (f α)) ∧
      dKKcb (encodedSimple (fun _ => false)).set (encodedSimple (f α)).set < ε) ∧
      ∀ α β, IsIso (encodedSimple (f α)) (encodedSimple (f β)) → α = β := by
  refine ⟨simple_encoded _, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  let s : Setoid Bits :=
    ⟨fun a b => IsIso (encodedSimple (tailBits N a)) (encodedSimple (tailBits N b)),
      fun _ => ⟨StarAlgEquiv.refl _ _⟩, fun ⟨e⟩ => ⟨e.symm⟩,
      fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩
  have hs (a : Bits) : {b | s.r a b}.Countable :=
    (countable_fibres (tailBits N a)).preimage (tailBits_injective N)
  obtain ⟨f, hf⟩ := select_bits s hs
  refine ⟨tailBits N ∘ f, fun a => ⟨simple_encoded _, ?_⟩, hf⟩
  let := encoding_setup.2.2.1
  obtain ⟨T, -, hT⟩ := encoding_close (fun _ => false) (tailBits N (f a)) N
    (fun n hn => by simp [tailBits, hn])
  have hd := simpleLimit_distance encodingAmbient encoding_setup.2.1 encodingEmbedding
    (encoded (fun _ => false)) (encoded (tailBits N (f a))) (encoding_setup.2.2.2 _)
    (encoding_setup.2.2.2 _) T hT
  apply hd.trans_lt
  rwa [pow_succ, mul_left_comm, show (2 : ℝ) * 2⁻¹ = 1 by norm_num, mul_one]
theorem witness_separable : TopologicalSpace.SeparableSpace (L2 WitnessIndex) := by
  classical
  let M := Submodule.span ℂ (Set.range (delta (ι := WitnessIndex)))
  have hM : closure (M : Set (L2 WitnessIndex)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x) ?_
    exact Filter.Eventually.of_forall fun s => by
      apply Submodule.sum_mem
      intro i _
      have he : lp.single 2 i (x i) = x i • delta i := by
        apply lp.ext
        funext j
        by_cases h : j = i
        · subst j
          simp [delta]
        · simp [delta, h]
      rw [he]
      exact M.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have hs := ((Set.countable_range (delta (ι := WitnessIndex))).isSeparable.span (R := ℂ)).closure
  change TopologicalSpace.IsSeparable (closure (M : Set (L2 WitnessIndex))) at hs
  rw [hM] at hs
  exact TopologicalSpace.isSeparable_univ_iff.mp hs

/-- Theorem 1.1, continuum many pairwise nonisomorphic close simple exact algebras. -/
theorem continuum_neighbours :
    ∃ A : Alg WitnessIndex, SimpleExact A ∧ ContinuumNeighbours A := by
  refine ⟨encodedSimple (fun _ => false), neighbours_of_zero.1, fun ε hε => ?_⟩
  obtain ⟨f, hf, hsep⟩ := neighbours_of_zero.2 ε hε
  exact ⟨encodedSimple ∘ f, hf, hsep⟩

end CloseCStarAlgebras
