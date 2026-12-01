module

public import CloseCStarAlgebras.Simple.Limit
public import CloseCStarAlgebras.Axioms
import CloseCStarAlgebras.Basic.Lemmas
import CloseCStarAlgebras.Quotient.Norm

/-! # Proposition 4.2

The embedding into the Cuntz algebra, the corner at the first stage, the factorization of the second
block through the minimal tensor product, and Proposition 4.2: `simpleLimit` is separable, simple
and exact, has the prescribed corner in its invariant, and moves little in completely bounded
distance when the coefficient algebra does.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

open scoped CStarAlgebra ENNReal InnerProductSpace Topology
open Filter

variable {ι : Type}

private theorem op_ext_coeff {α : Type*} {T S : B α}
    (h : ∀ i j, T (delta i) j = S (delta i) j) : T = S := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num)
  intro i
  ext1
  change T (delta i) = S (delta i)
  exact lp.ext (funext (h i))

private theorem block_congr {I K : Type*} {U W : I → B K}
    (hU : UniformBound U) (hW : UniformBound W) (h : ∀ i, U i = W i) :
    blockDiag U hU = blockDiag W hW := by
  cases funext h
  rfl

private theorem maxOp_one {α β : Type} {S : Alg α} {C : Alg β} :
    maxOp (1 : S.Elem) (1 : C.Elem) = 1 := by
  classical
  apply op_ext_coeff
  rintro ⟨p,i⟩ ⟨q,j⟩
  unfold maxOp
  erw [blockDiag_coeff]
  by_cases h : p = q
  · subst q
    simp [delta, lp.single_apply, Pi.single_apply, Prod.mk.injEq]
  · simp [delta, lp.single_apply, Pi.single_apply, Prod.mk.injEq, h, Ne.symm h]

private theorem maxOp_mul {α β : Type} {S : Alg α} {C : Alg β}
    (a c : S.Elem) (b d : C.Elem) :
    maxOp a b * maxOp c d = maxOp (a*c) (b*d) := by
  let F (p : Pairs S C) := p.first a * p.second b
  let G (p : Pairs S C) := p.first c * p.second d
  have h (p : Pairs S C) : F p * G p = p.first (a*c) * p.second (b*d) := by
    dsimp [F,G]
    rw [map_mul, map_mul]
    calc
      _ = p.first a * (p.second b * p.first c) * p.second d := by simp only [mul_assoc]
      _ = _ := by rw [← (p.commute c b).eq]; simp only [mul_assoc]
  have hb : UniformBound (fun p => F p * G p) := (funext h).symm ▸ pair_bounded (a*c) (b*d)
  change blockDiag F _ * blockDiag G _ = _
  rw [blockDiag_mul _ _ _ _ hb]
  exact block_congr _ _ h

private theorem maxOp_star {α β : Type} {S : Alg α} {C : Alg β} (a : S.Elem) (b : C.Elem) :
    star (maxOp a b) = maxOp (star a) (star b) := by
  let F (p : Pairs S C) := p.first a * p.second b
  have h (p : Pairs S C) : star (F p) = p.first (star a) * p.second (star b) := by
    simpa only [F, star_mul, map_star] using (p.commute (star a) (star b)).symm.eq
  have hb : UniformBound (fun p => star (F p)) := (funext h).symm ▸
    pair_bounded (star a) (star b)
  change star (blockDiag F _) = _
  rw [blockDiag_star _ _ hb]
  exact block_congr _ _ h

private theorem maxOp_smul_left {α β : Type} {S : Alg α} {C : Alg β}
    (c : ℂ) (a : S.Elem) (b : C.Elem) : maxOp (c • a) b = c • maxOp a b := by
  classical
  apply op_ext_coeff
  rintro ⟨p,i⟩ ⟨q,j⟩
  unfold maxOp
  change blockDiag _ _ (delta (p,i)) (q,j) =
    c * blockDiag _ _ (delta (p,i)) (q,j)
  erw [blockDiag_coeff, blockDiag_coeff]
  by_cases h : p = q <;> simp [h, map_smul, smul_mul_assoc, lp.coeFn_smul, smul_eq_mul]

private theorem maxSpan_dense {α β : Type} (S : Alg α) (C : Alg β) :
    (S ⊗ₘ C).set = closure ((Submodule.span ℂ {x | ∃ a b, x = maxOp (S := S) (C := C) a b}) :
      Set (B (MaxIndex S C))) := by
  let X := {x | ∃ a b, x = maxOp (S := S) (C := C) a b}
  let M : Submonoid (B (MaxIndex S C)) :=
    { carrier := X
      one_mem' := ⟨1, 1, maxOp_one.symm⟩
      mul_mem' := by
        rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
        exact ⟨a*c, b*d, maxOp_mul _ _ _ _⟩ }
  have hs : X ∪ star X = X := by
    apply Set.union_eq_left.mpr
    intro x hx
    obtain ⟨a,b,he⟩ : star x ∈ X := Set.mem_star.mp hx
    exact ⟨star a, star b, by rw [← maxOp_star, ← he, star_star]⟩
  change closure ((StarAlgebra.adjoin ℂ X).toSubalgebra.toSubmodule :
    Set (B (MaxIndex S C))) = _
  rw [StarAlgebra.adjoin_eq_span, hs, show Submonoid.closure X = M from Submonoid.closure_eq M]
  rfl

open Classical in
private theorem delta_coord {ι : Type*} (i j : ι) :
    (delta i : L2 ι) j = if i = j then 1 else 0 := by
  classical
  simp [delta, lp.single_apply, Pi.single_apply, eq_comm]

private theorem inner_delta_split {ι : Type*} (i : ι) (x : L2 ι) :
    ⟪delta i, x⟫_ℂ = x i := by
  classical
  simp [delta, lp.inner_single_left]

private def matrixUnit {ι : Type*} (i j : ι) : B ι :=
  InnerProductSpace.rankOne ℂ (delta i) (delta j)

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

private theorem cstarGen_separable {α : Type*} {X : Set (B α)}
    (hX : TopologicalSpace.IsSeparable X) : TopologicalSpace.IsSeparable (cstarGen X).set := by
  obtain ⟨D,hDX,hDc,hD⟩ := hX.exists_countable_dense_subset
  have hmem {x : B α} {Y : Set (B α)} (hx : x ∈ Y) : x ∈ (cstarGen Y).set :=
    subset_closure (StarAlgebra.subset_adjoin ℂ Y hx)
  have hle {Y : Set (B α)} (S : Alg α) (h : Y ⊆ S.set) : (cstarGen Y).alg ≤ S.alg :=
    StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le h) S.closed
  have he : (cstarGen X).alg = (cstarGen D).alg :=
    le_antisymm (hle _ (hD.trans ((cstarGen D).closed.closure_subset_iff.mpr fun _ hx => hmem hx)))
      (hle _ fun _ hx => hmem (hDX hx))
  rw [show (cstarGen X).set = (cstarGen D).set from
    congrArg (fun S : StarSubalgebra ℂ (B α) => (S : Set (B α))) he]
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

private theorem spatial_separable {α β : Type} [Countable α] [Countable β] (S : Alg α) (C : Alg β)
    [TopologicalSpace.SeparableSpace S.Elem] [TopologicalSpace.SeparableSpace C.Elem] :
    TopologicalSpace.SeparableSpace (S ⊗ₛ C).Elem := by
  letI : TopologicalSpace.SeparableSpace (S ⊗ₘ C).Elem := max_separable S C
  have hk : Function.Surjective (kappa S C) := (exists_kappa S C).choose_spec.1
  exact hk.denseRange.separableSpace (map_continuous (kappa S C))

private theorem cuntz_compact_disjoint : V.set ∩ (compactOps ℕ).set = {0} := by
  let J := V.set ∩ (compactOps ℕ).set
  obtain ⟨hc, _, hz, ha, hs, hm⟩ := (compactOps_ideal (ι := ℕ))
  have hJ : IsClosedIdealOf V.set J := by
    refine ⟨V.closed.inter hc, Set.inter_subset_left, ⟨V.alg.zero_mem,hz⟩, ?_, ?_, ?_⟩
    · rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩
      exact ⟨V.alg.add_mem hx hy, ha _ hx' _ hy'⟩
    · rintro c x ⟨hx,hx'⟩
      exact ⟨SMulMemClass.smul_mem c hx, hs c x hx'⟩
    · rintro x hx y ⟨hy,hy'⟩
      exact ⟨⟨V.alg.mul_mem hx hy,(hm x (Set.mem_univ _) y hy').1⟩,
        ⟨V.alg.mul_mem hy hx,(hm x (Set.mem_univ _) y hy').2⟩⟩
  rcases cuntz_simple.2 J hJ with hh | hh
  · exact hh
  · exfalso
    have hone : (1 : B ℕ) ∈ J := hh.symm ▸ V.alg.one_mem
    haveI : FiniteDimensional ℂ (L2 ℕ) :=
      (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mp ((mem_compactOps _).mp hone.2)
    let b := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (L2 ℕ))
    exact Module.Finite.not_linearIndependent_of_infinite _ b.orthonormal.linearIndependent

private theorem exact_N : IsExact N := by
  have h := exact_split_compacts V cuntz_exact cuntz_compact_disjoint
  have he : N = splitCompacts V := by
    unfold N splitCompacts
    rw [Set.union_comm]
  exact he.symm ▸ h

private theorem base_separable [Countable ι] (U : Alg ι) [TopologicalSpace.SeparableSpace U.Elem] :
    TopologicalSpace.SeparableSpace (baseAlg U).Elem := by
  letI : TopologicalSpace.SeparableSpace N.Elem :=
    (cstarGen_separable ((isSeparable_compactOps (ι := ℕ)).union
      (cstarGen_separable (Set.countable_range cuntzShift).isSeparable))).separableSpace
  letI : TopologicalSpace.SeparableSpace Q.Elem :=
    (cstarGen_separable (Set.countable_range (fun g : Γ => (leftReg Γ g).val)).isSeparable).separableSpace
  letI : TopologicalSpace.SeparableSpace (U ⊗ₛ N).Elem := spatial_separable U N
  exact spatial_separable (U ⊗ₛ N) Q

private theorem base_exact [Countable ι] (U : Alg ι) (h : IsExact U) : IsExact (baseAlg U) :=
  exact_spatial (U ⊗ₛ N) Q (exact_spatial U N h exact_N) gamma_exact

theorem embedding_exists [Countable ι] [Nonempty ι] (U : Alg ι)
    [TopologicalSpace.SeparableSpace U.Elem] (h : IsExact U) : Nonempty (Embedding U) := by
  letI := base_separable U
  obtain ⟨f,hf⟩ := embed_cuntz (baseAlg U) (base_exact U h)
  exact ⟨⟨f,hf⟩⟩

private def tensorBilinear (α β : Type*) : B α →ₗ[ℂ] B β →ₗ[ℂ] B (α × β) where
  toFun a :=
    { toFun := fun b => a ⊗ₒ b
      map_add' := by
        intro b d
        apply op_ext_coeff
        rintro ⟨i,k⟩ ⟨j,l⟩
        simp only [tensor_coeff, add_apply, lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := by
        intro c b
        apply op_ext_coeff
        rintro ⟨i,k⟩ ⟨j,l⟩
        simp only [tensor_coeff, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_left_comm] }
  map_add' a c := by
    apply LinearMap.ext
    intro b
    change (a+c) ⊗ₒ b = (a ⊗ₒ b) + (c ⊗ₒ b)
    apply op_ext_coeff
    rintro ⟨i,k⟩ ⟨j,l⟩
    simp only [tensor_coeff, add_apply, lp.coeFn_add, Pi.add_apply, add_mul]
  map_smul' c a := by
    apply LinearMap.ext
    intro b
    change (c • a) ⊗ₒ b = c • (a ⊗ₒ b)
    apply op_ext_coeff
    rintro ⟨i,k⟩ ⟨j,l⟩
    simp only [tensor_coeff, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

private def projectionCornerSubalgebra {α : Type} (S : NAlg α) (p : B α)
    (hp : IsStarProjection p) : NonUnitalStarSubalgebra ℂ (B α) where
  carrier := {x | x ∈ S.set ∧ p*x = x ∧ x*p = x}
  mul_mem' := by
    rintro a b ⟨ha, hla, hra⟩ ⟨hb, hlb, hrb⟩
    exact ⟨S.alg.mul_mem ha hb, by rw [← mul_assoc, hla], by rw [mul_assoc, hrb]⟩
  zero_mem' := ⟨S.alg.zero_mem, mul_zero _, zero_mul _⟩
  add_mem' := by
    rintro a b ⟨ha, hla, hra⟩ ⟨hb, hlb, hrb⟩
    exact ⟨S.alg.add_mem ha hb, by rw [mul_add, hla, hlb], by rw [add_mul, hra, hrb]⟩
  smul_mem' := by
    rintro z x ⟨hx, hxl, hxr⟩
    exact ⟨S.alg.smul_mem z hx, by rw [mul_smul_comm, hxl], by rw [smul_mul_assoc, hxr]⟩
  star_mem' := by
    rintro x ⟨hx,hxl,hxr⟩
    have hp' : star p = p := hp.2
    refine ⟨star_mem hx, ?_, ?_⟩
    · simpa only [star_mul, hp'] using congrArg star hxr
    · simpa only [star_mul, hp'] using congrArg star hxl

private theorem mem_projection_corner {α : Type} (S : NAlg α) {p x : B α}
    (hp : IsStarProjection p) (hpm : p ∈ S.set) :
    x ∈ (corner S p).set ↔ x ∈ S.set ∧ p*x = x ∧ x*p = x := by
  let R := projectionCornerSubalgebra S p hp
  have hc : IsClosed (R : Set (B α)) := S.closed.inter
    ((isClosed_eq (continuous_const.mul continuous_id) continuous_id).inter
      (isClosed_eq (continuous_id.mul continuous_const) continuous_id))
  constructor
  · have hle : (corner S p).set ⊆ (R : Set (B α)) := by
      let X := (fun y : B α => p*y*p) '' S.set
      change closure ((NonUnitalStarAlgebra.adjoin ℂ X : NonUnitalStarSubalgebra ℂ (B α)) :
        Set (B α)) ⊆ R
      apply closure_minimal _ hc
      apply NonUnitalStarAlgebra.adjoin_le
      rintro _ ⟨y,hy,rfl⟩
      have hpp : p*p = p := hp.1
      refine ⟨S.alg.mul_mem (S.alg.mul_mem hpm hy) hpm, ?_, ?_⟩
      · change p * (p*y*p) = p*y*p
        rw [← mul_assoc, ← mul_assoc, hpp]
      · change (p*y*p)*p = p*y*p
        rw [mul_assoc (p*y), hpp]
    intro hx
    have hR : x ∈ (R : Set (B α)) := hle hx
    change x ∈ S.set ∧ p*x = x ∧ x*p = x at hR
    exact hR
  · rintro ⟨hx, hl, hr⟩
    exact subset_closure (NonUnitalStarAlgebra.subset_adjoin ℂ _
      ⟨x,hx,by change p*x*p = x; rw [hl, hr]⟩)

private theorem compress_rankOne (b : B ℕ) :
    rankOneE * b * rankOneE = (b (delta 0) 0) • rankOneE := by
  ext1 x
  simp only [rankOneE, mul_apply_eq_comp, InnerProductSpace.rankOne_apply, map_smul,
    inner_smul_right, smul_smul, inner_delta_split, smul_apply]
  congr 1
  ring

private theorem rankOne_projection : IsStarProjection rankOneE :=
  InnerProductSpace.isStarProjection_rankOne_self (by
    classical
    simp [delta, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)])

private def rankOneTensor (D : Alg ι) : D.forget.Elem →⋆ₙₐ[ℂ] B (ι × ℕ) where
  toFun d := d.val ⊗ₒ rankOneE
  map_zero' := by
    apply op_ext_coeff
    rintro ⟨i,k⟩ ⟨j,l⟩
    rw [tensor_coeff]
    simp
  map_add' a b := by
    change ((a.val+b.val) ⊗ₒ rankOneE) = a.val ⊗ₒ rankOneE + b.val ⊗ₒ rankOneE
    exact congrArg (fun F : B ℕ →ₗ[ℂ] B (ι × ℕ) => F rankOneE)
      (map_add (tensorBilinear ι ℕ) a.val b.val)
  map_smul' z d := by
    change (z • d.val) ⊗ₒ rankOneE = z • (d.val ⊗ₒ rankOneE)
    exact congrArg (fun F : B ℕ →ₗ[ℂ] B (ι × ℕ) => F rankOneE)
      (map_smul (tensorBilinear ι ℕ) z d.val)
  map_mul' a b := by
    change (a.val*b.val) ⊗ₒ rankOneE = (a.val ⊗ₒ rankOneE) * (b.val ⊗ₒ rankOneE)
    rw [tensor_mul, rankOne_projection.1]
  map_star' a := by
    change star a.val ⊗ₒ rankOneE = star (a.val ⊗ₒ rankOneE)
    rw [tensor_star, rankOne_projection.2]

private theorem rankOne_norm : ‖rankOneE‖ = 1 := by
  have h : ‖delta (0 : ℕ)‖ = 1 := by
    classical
    simp [delta, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  simp [rankOneE, h]

private theorem rankOne_corner_range (D : Alg ι) :
    let r : B (ι × ℕ) := (1 : B ι) ⊗ₒ rankOneE
    (corner (D ⊗ₛ N).forget r).set = Set.range (rankOneTensor D) := by
  classical
  let r : B (ι × ℕ) := (1 : B ι) ⊗ₒ rankOneE
  let R := (rankOneTensor D).range
  have hE : rankOneE*rankOneE = rankOneE := rankOne_projection.1
  have hE' : star rankOneE = rankOneE := rankOne_projection.2
  have hr : IsStarProjection r :=
    ⟨by change r*r = r; dsimp only [r]; rw [tensor_mul, one_mul, hE],
      by change star r = r; dsimp only [r]; rw [tensor_star, star_one, hE']⟩
  have hrmem : r ∈ (D ⊗ₛ N).set := spatial_generator (1 : D.Elem) ⟨rankOneE,rankOneE_mem⟩
  have hR : IsClosed (R : Set (B (ι × ℕ))) := by
    have hnorm (a : D.forget.Elem) : ‖rankOneTensor D a‖ = ‖a‖ := by
      change ‖a.val ⊗ₒ rankOneE‖ = ‖a.val‖
      rw [tensor_norm, rankOne_norm, mul_one]
    exact (AddMonoidHomClass.isometry_of_norm (rankOneTensor D) hnorm).isClosedEmbedding.isClosed_range
  have hcomp (x : B (ι × ℕ)) (hx : x ∈ (D ⊗ₛ N).set) : r*x*r ∈ R := by
    apply closure_minimal _ (hR.preimage ((continuous_const.mul continuous_id).mul continuous_const))
      (spatial_dense D N ▸ hx)
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a,ha,b,hb,rfl⟩ := hx
      change ((1 : B ι) ⊗ₒ rankOneE) * (a ⊗ₒ b) * ((1 : B ι) ⊗ₒ rankOneE) ∈ R
      rw [tensor_mul, tensor_mul, one_mul, mul_one, compress_rankOne]
      refine ⟨⟨b (delta 0) 0 • a, SMulMemClass.smul_mem _ ha⟩, ?_⟩
      apply op_ext_coeff
      rintro ⟨i,k⟩ ⟨j,l⟩
      change ((b (delta 0) 0 • a) ⊗ₒ rankOneE) (delta (i,k)) (j,l) =
        (a ⊗ₒ (b (delta 0) 0 • rankOneE)) (delta (i,k)) (j,l)
      simp only [tensor_coeff, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      ring
    | zero =>
      change r * 0 * r ∈ R.toSubmodule
      simpa only [mul_zero, zero_mul] using R.toSubmodule.zero_mem
    | add a b _ _ ha hb =>
      change r * a * r ∈ R at ha
      change r * b * r ∈ R at hb
      change r * (a+b) * r ∈ R.toSubmodule
      simpa only [mul_add, add_mul] using R.toSubmodule.add_mem ha hb
    | smul c a _ ha =>
      change r * a * r ∈ R at ha
      change r * (c • a) * r ∈ R.toSubmodule
      simpa only [mul_smul_comm, smul_mul_assoc] using R.toSubmodule.smul_mem c ha
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨hm, hl, hr⟩ := (mem_projection_corner _ hr hrmem).mp hx
    have hh := hcomp x hm
    rw [hl,hr] at hh
    change x ∈ Set.range (rankOneTensor D) at hh
    exact hh
  · rintro _ ⟨a,rfl⟩
    apply (mem_projection_corner _ hr hrmem).mpr
    change a.val ⊗ₒ rankOneE ∈ (D ⊗ₛ N).set ∧
      r * (a.val ⊗ₒ rankOneE) = a.val ⊗ₒ rankOneE ∧
      (a.val ⊗ₒ rankOneE) * r = a.val ⊗ₒ rankOneE
    exact ⟨spatial_generator (⟨a.val,a.property⟩ : D.Elem) ⟨rankOneE,rankOneE_mem⟩,
      by dsimp only [r]; rw [tensor_mul, one_mul, hE],
      by dsimp only [r]; rw [tensor_mul, mul_one, hE]⟩
private theorem rep_star (π : Rep Γ ι) (g : Γ) :
    star (π g).val = (π g⁻¹).val := by
  rw [map_inv, ← Unitary.star_eq_inv]
  rfl

private theorem one_tensor_one {κ : Type} : (1 : B ι) ⊗ₒ (1 : B κ) = 1 := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num)
  have hh (p : ι × κ) : ((1 : B ι) ⊗ₒ (1 : B κ)) (delta p) = delta p := by
    obtain ⟨i,k⟩ := p
    apply lp.ext
    funext p
    obtain ⟨j, l⟩ := p
    rw [tensor_coeff]
    change delta i j * delta k l = delta (i,k) (j,l)
    by_cases hij : j = i <;> by_cases hkl : l = k <;>
      simp [delta, lp.single_apply, Prod.mk.injEq, hij, hkl]
  intro p
  ext1
  have hd : lp.single 2 p (1 : ℂ) = delta p := by
    apply lp.ext
    funext j
    by_cases hj : j = p <;> simp [delta, lp.single_apply, hj]
  simpa only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
    one_apply_eq_self, hd] using hh p

private theorem tendsto_average_pow (S : Finset Γ) {ε : ℝ}
    (h : IsKazhdanPair S ε) (π : Rep Γ ι) :
    Tendsto (fun n : ℕ => average S π ^ n) atTop (𝓝 (invariantProjection π)) := by
  obtain ⟨q, hq, hbound⟩ := uniform_spectral_gap h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (hbound ι π)
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_of_nonneg hq.1]; exact hq.2))

private def spatialRight (D : Alg ι) {κ : Type} {C : Alg κ} :
    C.Elem →⋆ₐ[ℂ] (D ⊗ₛ C).Elem := by
  classical
  refine {
    toFun := spElem (1 : D.Elem)
    map_one' := Subtype.ext one_tensor_one
    map_mul' := ?_
    map_zero' := ?_
    map_add' := ?_
    commutes' := ?_
    map_star' := ?_ }
  · intro a b
    apply Subtype.ext
    change (1 : B ι) ⊗ₒ (a.val * b.val) =
      ((1 : B ι) ⊗ₒ a.val) * ((1 : B ι) ⊗ₒ b.val)
    rw [tensor_mul, mul_one]
  · apply Subtype.ext
    change (1 : B ι) ⊗ₒ (0 : B κ) = 0
    apply op_ext_coeff
    rintro ⟨i,k⟩ ⟨j,l⟩
    rw [tensor_coeff]
    simp
  · intro a b
    apply Subtype.ext
    change (1 : B ι) ⊗ₒ (a.val + b.val) = ((1 : B ι) ⊗ₒ a.val) + ((1 : B ι) ⊗ₒ b.val)
    apply op_ext_coeff
    rintro ⟨i,k⟩ ⟨j,l⟩
    simp only [add_apply, lp.coeFn_add, Pi.add_apply, tensor_coeff, mul_add]
  · intro z
    apply Subtype.ext
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change (1 : B ι) ⊗ₒ (z • (1 : B κ)) = z • (1 : B (ι × κ))
    rw [← one_tensor_one]
    apply op_ext_coeff
    rintro ⟨i,k⟩ ⟨j,l⟩
    simp only [smul_apply, lp.coeFn_smul, Pi.smul_apply, tensor_coeff,
      smul_eq_mul, mul_left_comm]
  · intro a
    apply Subtype.ext
    change (1 : B ι) ⊗ₒ star a.val = star ((1 : B ι) ⊗ₒ a.val)
    rw [tensor_star, star_one]

private theorem left_delta (g x : Γ) : (leftReg Γ g).val (delta x) = delta (g*x) := by
  change ((regular_exists (Λ := Γ) true).choose g).val (delta x) = _
  simpa only [ite_true] using (regular_exists (Λ := Γ) true).choose_spec g x

private theorem right_delta (g x : Γ) : (rightReg Γ g).val (delta x) = delta (x*g⁻¹) := by
  exact (regular_exists (Λ := Γ) false).choose_spec g x

private theorem cstarGen_le {κ : Type} {s : Set (B κ)} {R : StarSubalgebra ℂ (B κ)}
    (hR : IsClosed (R : Set (B κ))) (hs : s ⊆ R) : (cstarGen s).alg ≤ R :=
  closure_minimal (StarAlgebra.adjoin_le hs) hR

private theorem left_right_commute (a : Q.Elem) (b : Qρ.Elem) : Commute a.val b.val := by
  let L := Set.range fun g => (leftReg Γ g).val
  let R := Set.range fun g => (rightReg Γ g).val
  have hLR (g h : Γ) : Commute (leftReg Γ g).val (rightReg Γ h).val := by
    change (leftReg Γ g).val * (rightReg Γ h).val = (rightReg Γ h).val * (leftReg Γ g).val
    apply op_ext_coeff
    intro i j
    simp only [mul_apply_eq_comp, left_delta, right_delta, mul_assoc]
  have hQ : Q.alg ≤ StarSubalgebra.centralizer ℂ R := by
    apply cstarGen_le (s := L)
    · rw [StarSubalgebra.coe_centralizer]
      exact Set.isClosed_centralizer _
    · rintro _ ⟨g, rfl⟩
      apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
      rintro _ ⟨h, rfl⟩
      exact ⟨(hLR g h).eq.symm, by rw [rep_star (rightReg Γ) h]; exact (hLR g h⁻¹).eq.symm⟩
  have hQρ : Qρ.alg ≤ StarSubalgebra.centralizer ℂ Q.set := by
    apply cstarGen_le (s := R)
    · rw [StarSubalgebra.coe_centralizer]
      exact Set.isClosed_centralizer _
    · rintro _ ⟨g, rfl⟩
      apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
      intro c hc
      exact ⟨((StarSubalgebra.mem_centralizer_iff ℂ).mp (hQ hc) _ ⟨g,rfl⟩).1.symm,
        ((StarSubalgebra.mem_centralizer_iff ℂ).mp (hQ (Q.alg.star_mem' hc)) _ ⟨g,rfl⟩).1.symm⟩
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp (hQρ b.property) _ a.property).1

private theorem model_exists [Countable ι] (D : Alg ι) :
    ∃ f : ((D ⊗ₛ Q) ⊗ₘ Qρ).Elem →⋆ₐ[ℂ] B (ι × Γ),
      ∀ a b, f (maxElem a b) = a.val * ((1 : B ι) ⊗ₒ b.val) := by
  let π : (D ⊗ₛ Q).Elem →⋆ₐ[ℂ] B (ι × Γ) := (D ⊗ₛ Q).alg.subtype
  let σ : Qρ.Elem →⋆ₐ[ℂ] B (ι × Γ) := (D ⊗ₛ Qρ).alg.subtype.comp (spatialRight D)
  have h (a : (D ⊗ₛ Q).Elem) (b : Qρ.Elem) : Commute (π a) (σ b) := by
    let R := StarSubalgebra.centralizer ℂ ({σ b} : Set (B (ι × Γ)))
    have hR : IsClosed (R : Set (B (ι × Γ))) := by
      rw [StarSubalgebra.coe_centralizer]
      exact Set.isClosed_centralizer _
    have hsub : (D ⊗ₛ Q).alg ≤ R := by
      apply cstarGen_le hR
      rintro _ ⟨d, hd, c, hc, rfl⟩
      apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
      rintro _ rfl
      constructor
      · change ((1 : B ι) ⊗ₒ b.val) * (d ⊗ₒ c) = (d ⊗ₒ c) * ((1 : B ι) ⊗ₒ b.val)
        rw [tensor_mul, tensor_mul, one_mul, mul_one, (left_right_commute ⟨c,hc⟩ b).eq]
      · change star ((1 : B ι) ⊗ₒ b.val) * (d ⊗ₒ c) = (d ⊗ₒ c) * star ((1 : B ι) ⊗ₒ b.val)
        have hb : c * star b.val = star b.val * c :=
          (left_right_commute ⟨c,hc⟩ (star b)).eq
        rw [tensor_star, tensor_mul, tensor_mul, star_one, one_mul, mul_one, hb]
    exact (((StarSubalgebra.mem_centralizer_iff ℂ).mp (hsub a.property) _ (Set.mem_singleton _)).1).symm
  obtain ⟨f, hf, _⟩ := max_universal π σ h
  exact ⟨f, hf⟩

private theorem kazhdan_image_fixes {κ : Type} (D : Alg ι)
    (f : ((D ⊗ₛ Q) ⊗ₘ Qρ).Elem →⋆ₐ[ℂ] B κ) (v : L2 κ)
    (hfix : ∀ g : Γ, f (diagElem D g) v = v) : f (kazhdanElem D) v = v := by
  classical
  let M := (D ⊗ₛ Q) ⊗ₘ Qρ
  have hstar (g : Γ) : (star (f (diagElem D g))) v = v := by
    have hg : star (diagElem D g) * diagElem D g = 1 := by
      apply Subtype.ext
      change star (diagElem D g).val * (diagElem D g).val = (1 : B (DiagonalIndex D))
      have he := (diagonal_rep_exists D).choose_spec g
      rw [← he]
      exact ((diagonalRep D) g).property.1
    have hh := congrArg f hg
    rw [map_mul, map_star, map_one] at hh
    have hh' := congrArg (fun T : B κ => T v) hh
    rwa [mul_apply_eq_comp, hfix] at hh'
  obtain ⟨S, ε, h⟩ := kazhdan_pair
  let a : M.Elem := (↑(1/2 : ℝ) : ℂ) • 1 +
    (↑(1/(4*S.card) : ℝ) : ℂ) • ∑ g ∈ S, (diagElem D g + star (diagElem D g))
  have ha : a.val = average S (diagonalRep D) := by
    have hspec (g : Γ) : (diagElem D g).val = ((diagonalRep D) g).val :=
      ((diagonal_rep_exists D).choose_spec g).symm
    change M.alg.subtype a = average S (diagonalRep D)
    dsimp only [a]
    simp only [map_add, map_smul, map_one, map_sum, map_star]
    change (↑(1/2 : ℝ) : ℂ) • (1 : B (DiagonalIndex D)) + (↑(1/(4*S.card) : ℝ) : ℂ) •
      ∑ g ∈ S, ((diagElem D g).val + star (diagElem D g).val) = _
    simp only [hspec]
    rfl
  have hav : f a v = v := by
    have hs : (S.card : ℂ) ≠ 0 := by exact_mod_cast h.1.card_ne_zero
    simp only [a, map_add, map_smul, map_one, map_sum, map_star, add_apply, smul_apply,
      one_apply_eq_self, sum_apply, hfix, hstar]
    rw [Finset.sum_const, ← two_smul ℂ v, ← Nat.cast_smul_eq_nsmul ℂ]
    simp only [smul_smul, ← add_smul]
    have hcoeff : (↑(1/2 : ℝ) : ℂ) + (↑(1/(4*S.card) : ℝ) : ℂ) * (S.card * 2) = 1 := by
      push_cast
      field_simp
      ring
    rw [hcoeff, one_smul]
  have hpows (n : ℕ) : f (a^n) v = v := by
    induction n with
    | zero => rw [pow_zero, map_one, one_apply_eq_self]
    | succ n ih => rw [pow_succ, map_mul, mul_apply_eq_comp, hav, ih]
  have hlim : Tendsto (fun n : ℕ => a^n) atTop (𝓝 (kazhdanElem D)) := by
    apply tendsto_subtype_rng.2
    change Tendsto (fun n : ℕ => a.val ^ n) atTop (𝓝 (pD D))
    rw [ha]
    exact tendsto_average_pow S h _
  have hcont : Continuous (fun a : M.Elem => f a v) :=
    (ContinuousLinearMap.apply ℂ _ v).continuous.comp (map_continuous f)
  exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hlim)
    (show Tendsto (fun n : ℕ => f (a^n) v) atTop (𝓝 v) by simpa only [hpows] using tendsto_const_nhds)

private theorem model_fixes_basis [Countable ι] (D : Alg ι)
    (f : ((D ⊗ₛ Q) ⊗ₘ Qρ).Elem →⋆ₐ[ℂ] B (ι × Γ))
    (hf : ∀ a b, f (maxElem a b) = a.val * ((1 : B ι) ⊗ₒ b.val))
    (i : ι) : f (kazhdanElem D) (delta (i,1)) = delta (i,1) := by
  classical
  let v := delta (i,(1 : Γ))
  have hfix (g : Γ) : f (diagElem D g) v = v := by
    rw [diagElem, hf]
    change (((1 : B ι) ⊗ₒ (leftReg Γ g).val) * ((1 : B ι) ⊗ₒ (rightReg Γ g).val)) v = v
    rw [tensor_mul, mul_one]
    apply lp.ext
    funext p
    obtain ⟨j,k⟩ := p
    change ((1 : B ι) ⊗ₒ ((leftReg Γ g).val * (rightReg Γ g).val)) (delta (i,1)) (j,k) =
      delta (i,1) (j,k)
    rw [tensor_coeff, mul_apply_eq_comp, right_delta, left_delta, one_mul, mul_inv_cancel]
    by_cases hij : j = i <;> by_cases hk : k = 1 <;>
      simp [delta, lp.single_apply, Prod.mk.injEq, hij, hk]
  exact kazhdan_image_fixes D f v hfix

private def spatialLeft (D : Alg ι) : D.Elem →⋆ₐ[ℂ] (D ⊗ₛ Q).Elem := by
  let F (d : D.Elem) := spElem d (1 : Q.Elem)
  let f : D.Elem →ₗ[ℂ] (D ⊗ₛ Q).Elem :=
    { toFun := F
      map_add' := by
        intro a b
        apply Subtype.ext
        exact congrArg (fun T : B Γ →ₗ[ℂ] B (ι × Γ) => T 1)
          (map_add (tensorBilinear ι Γ) a.val b.val)
      map_smul' := by
        intro c a
        apply Subtype.ext
        exact congrArg (fun T : B Γ →ₗ[ℂ] B (ι × Γ) => T 1)
          (map_smul (tensorBilinear ι Γ) c a.val) }
  have hm (a b : D.Elem) : f (a*b) = f a * f b := by
    apply Subtype.ext
    change (a.val*b.val) ⊗ₒ (1 : B Γ) = (a.val ⊗ₒ (1 : B Γ)) * (b.val ⊗ₒ (1 : B Γ))
    rw [tensor_mul, one_mul]
  have ho : f 1 = 1 := Subtype.ext one_tensor_one
  exact { AlgHom.ofLinearMap f ho hm with
          map_star' := by
            intro a
            apply Subtype.ext
            change (star a.val) ⊗ₒ (1 : B Γ) = star (a.val ⊗ₒ (1 : B Γ))
            rw [tensor_star, star_one] }

private def maxLeft {α β : Type} (S : Alg α) (C : Alg β) :
    S.Elem →⋆ₐ[ℂ] B (MaxIndex S C) := by
  let F (a : S.Elem) := maxOp a (1 : C.Elem)
  let f : S.Elem →ₗ[ℂ] B (MaxIndex S C) :=
    { toFun := F
      map_add' := by
        intro a b
        classical
        change F (a+b) = F a + F b
        apply op_ext_coeff
        rintro ⟨p,i⟩ ⟨q,j⟩
        dsimp [F, maxOp]
        simp only [add_apply, lp.coeFn_add, Pi.add_apply]
        erw [blockDiag_coeff, blockDiag_coeff, blockDiag_coeff]
        by_cases h : p = q <;> simp [h, map_add, add_mul, add_apply, lp.coeFn_add]
      map_smul' := fun c a => maxOp_smul_left c a (1 : C.Elem) }
  have ho : f 1 = 1 := maxOp_one
  have hm (a b : S.Elem) : f (a*b) = f a * f b := by
    change F (a*b) = F a * F b
    dsimp only [F]
    rw [maxOp_mul, one_mul]
  refine { AlgHom.ofLinearMap f ho hm with map_star' := ?_ }
  intro a
  change F (star a) = star (F a)
  dsimp only [F]
  rw [maxOp_star, star_one]

private def coefficientLeg (D : Alg ι) :
    D.Elem →⋆ₐ[ℂ] B (DiagonalIndex D) :=
  (maxLeft (D ⊗ₛ Q) Qρ).comp (spatialLeft D)

private theorem coefficient_commutes_projection [Countable ι] [Nonempty ι]
    (D : Alg ι) (d : D.Elem) : Commute (coefficientLeg D d) (pD D) := by
  let M := (D ⊗ₛ Q) ⊗ₘ Qρ
  let p := pD D
  obtain ⟨hp, _, _, hr, _⟩ := kazhdan_corner D
  have hfix (a : D.Elem) : p * (coefficientLeg D a * p) = coefficientLeg D a * p := by
    have hm : coefficientLeg D a * p ∈ (corner M.forget p).set := by
      rw [hr]
      exact ⟨a,rfl⟩
    exact ((mem_projection_corner M.forget hp (pD_mem D)).mp hm).2.1
  have hc := congrArg star (hfix (star d))
  have hp' : star p = p := hp.2
  have hc' : (p * coefficientLeg D d) * p = p * coefficientLeg D d := by
    simpa only [star_mul, hp', map_star, star_star] using hc
  exact (hfix d).symm.trans ((mul_assoc _ _ _).symm.trans hc')

section KazhdanCornerProof
set_option synthInstance.maxHeartbeats 120000

private def kazhdanCoefficient [Countable ι] [Nonempty ι] (D : Alg ι) :
    D.Elem →⋆ₙₐ[ℂ] B (DiagonalIndex D) where
  toFun d := coefficientLeg D d * pD D
  map_zero' := by rw [map_zero, zero_mul]
  map_add' a b := by rw [map_add, add_mul]
  map_smul' z a := by
    rw [map_smul, smul_mul_assoc]
    rfl
  map_mul' a b := by
    have hp : pD D * pD D = pD D := (kazhdan_corner D).1.1
    rw [map_mul, mul_assoc _ (pD D), ← mul_assoc (pD D),
      ← (coefficient_commutes_projection D b).eq, mul_assoc (coefficientLeg D b), hp, mul_assoc]
  map_star' a := by
    have hp : star (pD D) = pD D := (kazhdan_corner D).1.2
    rw [map_star, star_mul, hp]
    simpa only [map_star] using (coefficient_commutes_projection D (star a)).eq

private theorem kazhdanCoefficient_injective [Countable ι] [Nonempty ι] (D : Alg ι) :
    Function.Injective (kazhdanCoefficient D) := by
  apply (injective_iff_map_eq_zero (kazhdanCoefficient D)).2
  intro d hd
  obtain ⟨f,hf⟩ := model_exists D
  let M := (D ⊗ₛ Q) ⊗ₘ Qρ
  let a := d
  have hzero : (maxElem (spElem a (1 : Q.Elem)) (1 : Qρ.Elem) : M.Elem) * kazhdanElem D = 0 :=
    Subtype.ext hd
  have hF := congrArg f hzero
  rw [map_mul, map_zero, hf] at hF
  change ((d.val ⊗ₒ (1 : B Γ)) * ((1 : B ι) ⊗ₒ (1 : B Γ))) * f (kazhdanElem D) = 0 at hF
  rw [one_tensor_one, mul_one] at hF
  apply Subtype.ext
  apply op_ext_coeff
  intro i j
  have h := congrArg (fun T : B (ι × Γ) => T (delta (i,(1 : Γ))) (j,1)) hF
  change ((d.val ⊗ₒ (1 : B Γ)) (f (kazhdanElem D) (delta (i,1)))) (j,1) = 0 at h
  rw [model_fixes_basis D f hf, tensor_coeff] at h
  change d.val (delta i) j * delta (1 : Γ) 1 = 0 at h
  have hδ : delta (1 : Γ) 1 = 1 := by classical simp [delta]
  change d.val (delta i) j = 0
  simpa only [hδ, mul_one] using h

private def rankOneCornerLift (D : Alg ι) : D.forget.Elem →⋆ₙₐ[ℂ] (D ⊗ₛ N).Elem :=
  (rankOneTensor D).codRestrict (D ⊗ₛ N).forget.alg fun d =>
    spatial_generator (⟨d.val,d.property⟩ : D.Elem) (⟨rankOneE,rankOneE_mem⟩ : N.Elem)

private def baseCornerCoefficient [Countable ι] [Nonempty ι] (D : Alg ι) :
    D.forget.Elem →⋆ₙₐ[ℂ] B (DiagonalIndex (D ⊗ₛ N)) :=
  (kazhdanCoefficient (D ⊗ₛ N)).comp (rankOneCornerLift D)

private theorem baseCornerCoefficient_apply [Countable ι] [Nonempty ι]
    (D : Alg ι) (d : D.forget.Elem) :
    baseCornerCoefficient D d =
      maxOp (spElem (spElem (⟨d.val,d.property⟩ : D.Elem)
        (⟨rankOneE,rankOneE_mem⟩ : N.Elem)) (1 : Q.Elem)) (1 : Qρ.Elem) * pD (D ⊗ₛ N) :=
  rfl

set_option maxHeartbeats 1000000 in
private theorem base_corner_with_range [Countable ι] [Nonempty ι] (D : Alg ι) :
    let M := baseAlg D ⊗ₘ Qρ
    ∃ p : M.Elem, p.val = pTilde D ∧ IsStarProjection p ∧ p ≠ 0 ∧
      kappa (baseAlg D) Qρ p = 0 ∧
      (corner M.forget p.val).set = Set.range (baseCornerCoefficient D) ∧
      IsNIso (corner M.forget p.val) D.forget := by
  let A := D ⊗ₛ N
  let M := (A ⊗ₛ Q) ⊗ₘ Qρ
  let E := kazhdanCoefficient A
  let r : A.Elem := spElem (1 : D.Elem) (⟨rankOneE,rankOneE_mem⟩ : N.Elem)
  let q : M.Elem := maxElem (spElem r (1 : Q.Elem)) (1 : Qρ.Elem) *
    kazhdanElem A
  have hq : q.val = E r := rfl
  have hrval : r.val = (1 : B ι) ⊗ₒ rankOneE := rfl
  obtain ⟨hp, _, hk, hpc, _⟩ := kazhdan_corner A
  have hCp : (corner M.forget (pD A)).set = Set.range E := by
    exact hpc
  have hE := kazhdanCoefficient_injective A
  have hr : IsStarProjection r.val := by
    have hE1 : rankOneE*rankOneE = rankOneE := rankOne_projection.1
    have hE2 : star rankOneE = rankOneE := rankOne_projection.2
    refine ⟨?_,?_⟩
    · change r.val*r.val = r.val
      rw [hrval, tensor_mul, one_mul, hE1]
    · change star r.val = r.val
      rw [hrval, tensor_star, star_one, hE2]
  have hqP : IsStarProjection q.val := by
    rw [hq]
    exact ⟨(map_mul E r r).symm.trans (congrArg E (Subtype.ext hr.1)),
      (map_star E r).symm.trans (congrArg E (Subtype.ext hr.2))⟩
  have hq0 : q ≠ 0 := by
    intro h
    have hE0 : E r = E 0 := hq.symm.trans
      ((congrArg (fun q : M.Elem => q.val) h).trans (map_zero E).symm)
    have he := hE hE0
    obtain ⟨i⟩ := ‹Nonempty ι›
    have he' := congrArg (fun z : A.Elem => z.val (delta (i,0)) (i,0)) he
    change r.val (delta (i,0)) (i,0) = 0 at he'
    rw [hrval, tensor_coeff] at he'
    have hδ : delta i i = 1 := by classical simp [delta]
    have hδ0 : delta (0 : ℕ) 0 = 1 := by classical simp [delta]
    have h₀ : rankOneE (delta 0) 0 = 1 := by
      change matrixUnit 0 0 (delta 0) 0 = 1
      simp [matrixUnit_apply, hδ0]
    simp [hδ,h₀] at he'
  have hkernel : kappa (A ⊗ₛ Q) Qρ q = 0 := by
    change kappa (A ⊗ₛ Q) Qρ (_ * kazhdanElem A) = 0
    rw [map_mul, hk, mul_zero]
  let F := rankOneCornerLift D
  let G := E.comp F
  let C := corner M.forget q.val
  have hC : C.set = Set.range G := by
    have hqM : q.val ∈ M.forget.set := q.property
    have hpM : pD A ∈ M.forget.set := pD_mem A
    have hqp := (mem_projection_corner M.forget hp hpM).mp
      (show q.val ∈ (corner M.forget (pD A)).set by rw [hCp, hq]; exact Set.mem_range_self r)
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨hxM, hl, hh⟩ := (mem_projection_corner M.forget hqP hqM).mp hx
      have hpx : pD A * x = x := by rw [← hl, ← mul_assoc, hqp.2.1, hl]
      have hxp : x * pD A = x := by rw [← hh, mul_assoc x q.val, hqp.2.2, hh]
      have hmem := (mem_projection_corner M.forget hp hpM).mpr ⟨hxM,hpx,hxp⟩
      rw [hCp] at hmem
      obtain ⟨y,rfl⟩ := hmem
      have hyL : r*y = y := hE ((map_mul E r y).trans (hq ▸ hl))
      have hyR : y*r = y := hE ((map_mul E y r).trans (hq ▸ hh))
      have hy := (mem_projection_corner A.forget hr r.property).mpr
        ⟨y.property, congrArg (fun z : A.Elem => z.val) hyL,
          congrArg (fun z : A.Elem => z.val) hyR⟩
      change y.val ∈ (corner A.forget ((1 : B ι) ⊗ₒ rankOneE)).set at hy
      rw [rankOne_corner_range] at hy
      obtain ⟨d,hd⟩ := hy
      exact ⟨d, congrArg E (Subtype.ext hd)⟩
    · rintro _ ⟨d,rfl⟩
      apply (mem_projection_corner M.forget hqP hqM).mpr
      have hmem : (F d).val ∈ (corner A.forget r.val).set := by
        change rankOneTensor D d ∈ (corner A.forget ((1 : B ι) ⊗ₒ rankOneE)).set
        rw [rankOne_corner_range]
        exact Set.mem_range_self d
      obtain ⟨_, hl, hh⟩ := (mem_projection_corner A.forget hr r.property).mp hmem
      have hM : E (F d) ∈ M.forget.set :=
        ((mem_projection_corner M.forget hp hpM).mp (hCp.symm ▸ Set.mem_range_self (F d))).1
      refine ⟨hM, ?_, ?_⟩
      · change q.val * E (F d) = E (F d)
        rw [hq, ← map_mul]
        exact congrArg E (Subtype.ext hl)
      · change E (F d) * q.val = E (F d)
        rw [hq, ← map_mul]
        exact congrArg E (Subtype.ext hh)
  let H : D.forget.Elem →⋆ₙₐ[ℂ] C.Elem := G.codRestrict C.alg fun d => by
    change G d ∈ C.set
    rw [hC]
    exact Set.mem_range_self d
  have hH : Function.Bijective H := by
    constructor
    · intro a b hab
      have hc := hE (congrArg (fun x : C.Elem => x.val) hab)
      have ht := congrArg (fun x : A.Elem => x.val) hc
      have hm : rankOneTensor D (a-b) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr ht
      have hn := congrArg norm hm
      change ‖(a-b).val ⊗ₒ rankOneE‖ = ‖(0 : B (ι × ℕ))‖ at hn
      rw [tensor_norm, rankOne_norm, mul_one, norm_zero] at hn
      exact sub_eq_zero.mp (Subtype.ext (norm_eq_zero.mp hn))
    · intro x
      have hx : x.val ∈ C.set := x.property
      rw [hC] at hx
      obtain ⟨d,hd⟩ := hx
      exact ⟨d,Subtype.ext hd⟩
  refine ⟨q, rfl, ⟨Subtype.ext hqP.1, Subtype.ext hqP.2⟩, hq0, hkernel, hC, ?_⟩
  exact ⟨(StarAlgEquiv.ofBijective H hH).symm⟩

theorem base_corner [Countable ι] [Nonempty ι] (D : Alg ι) :
    let M := baseAlg D ⊗ₘ Qρ
    ∃ p : M.Elem, p.val = pTilde D ∧ IsStarProjection p ∧ p ≠ 0 ∧
      kappa (baseAlg D) Qρ p = 0 ∧ IsNIso (corner M.forget p.val) D.forget := by
  obtain ⟨p,hp,hproj,h0,hkernel,_,hiso⟩ := base_corner_with_range D
  exact ⟨p,hp,hproj,h0,hkernel,hiso⟩

end KazhdanCornerProof

private theorem base_corner_kernel [Countable ι] [Nonempty ι] {U : Alg ι}
    (e : Embedding U) (D : Alg ι)
    (f : (baseAlg D).Elem →⋆ₐ[ℂ] (simpleLimit e D).Elem)
    (f₀ : (baseAlg D).Elem → (baseAlg U).Elem)
    (hf₀ : ∀ a, (f₀ a).val = a.val)
    (hf : ∀ a, (f a).val = theta e (k := 0) (fun _ _ => f₀ a))
    (j : (baseAlg D ⊗ₘ Qρ).Elem →⋆ₐ[ℂ] (simpleLimit e D ⊗ₘ Qρ).Elem)
    (hj : ∀ a, j (maxElem a (1 : Qρ.Elem)) = maxElem (f a) 1)
    (E : (simpleLimit e D ⊗ₘ Qρ).Elem →⋆ₐ[ℂ] B (LimitIndex ι))
    (hE : ∀ a : (simpleLimit e D).Elem, E (maxElem a (1 : Qρ.Elem)) = a.val)
    (hfix : ∀ i : ι, E (j (kazhdanElem (D ⊗ₛ N))) (delta (0,((i,0),(1 : Γ)))) =
      delta (0,((i,0),(1 : Γ))))
    (x : (baseAlg D ⊗ₘ Qρ).Elem) (d : D.forget.Elem)
    (hx : x.val = baseCornerCoefficient D d) (hzero : j x = 0) : x = 0 := by
  let a : (baseAlg D).Elem := spElem
    (spElem (⟨d.val,d.property⟩ : D.Elem) (⟨rankOneE,rankOneE_mem⟩ : N.Elem)) (1 : Q.Elem)
  let q : (baseAlg D ⊗ₘ Qρ).Elem := kazhdanElem (D ⊗ₛ N)
  have hx' : x = maxElem a (1 : Qρ.Elem) * q :=
    Subtype.ext (hx.trans (baseCornerCoefficient_apply D d))
  have he := congrArg E hzero
  rw [hx',map_mul j,map_mul E,map_zero E,hj,hE] at he
  have hd : d = 0 := by
    apply Subtype.ext
    apply op_ext_coeff
    intro i l
    have hz := congrArg (fun T : B (LimitIndex ι) => T (delta (0,((i,0),(1 : Γ)))) (0,((l,0),1))) he
    change (f a).val (E (j (kazhdanElem (D ⊗ₛ N))) (delta (0,((i,0),(1 : Γ)))))
      (0,((l,0),1)) = 0 at hz
    rw [hfix,hf] at hz
    let k : Fin (2^(0+0)) := ⟨0,by decide⟩
    have hc := (exists_theta e (k := 0) (fun _ _ => f₀ a)).choose_spec 0 k k ((l,0),1) ((i,0),1)
    change theta e (k := 0) (fun _ _ => f₀ a) (delta (0,((i,0),(1 : Γ)))) (0,((l,0),1)) =
      (f₀ a).val (delta ((i,0),(1 : Γ))) ((l,0),1) at hc
    rw [hc,hf₀] at hz
    change (((d.val ⊗ₒ rankOneE) ⊗ₒ (1 : B Γ)) (delta ((i,0),(1 : Γ)))) ((l,0),1) = 0 at hz
    rw [tensor_coeff,tensor_coeff] at hz
    have h₀ : rankOneE (delta 0) 0 = 1 := by
      classical
      change matrixUnit 0 0 (delta 0) 0 = 1
      simp [matrixUnit_apply,delta]
    have hΓ : delta (1 : Γ) 1 = 1 := by classical simp [delta]
    change d.val (delta i) l * rankOneE (delta 0) 0 * delta (1 : Γ) 1 = 0 at hz
    change d.val (delta i) l = 0
    simpa only [h₀,hΓ,mul_one] using hz
  apply Subtype.ext
  rw [hx,hd,map_zero]
  rfl

set_option maxHeartbeats 400000 in
private theorem base_corner_kernel_of_range [Countable ι] [Nonempty ι] {U : Alg ι}
    (e : Embedding U) (D : Alg ι)
    (f : (baseAlg D).Elem →⋆ₐ[ℂ] (simpleLimit e D).Elem)
    (f₀ : (baseAlg D).Elem → (baseAlg U).Elem)
    (hf₀ : ∀ a, (f₀ a).val = a.val)
    (hf : ∀ a, (f a).val = theta e (k := 0) (fun _ _ => f₀ a))
    (j : (baseAlg D ⊗ₘ Qρ).Elem →⋆ₐ[ℂ] (simpleLimit e D ⊗ₘ Qρ).Elem)
    (hj : ∀ a, j (maxElem a (1 : Qρ.Elem)) = maxElem (f a) 1)
    (E : (simpleLimit e D ⊗ₘ Qρ).Elem →⋆ₐ[ℂ] B (LimitIndex ι))
    (hE : ∀ a : (simpleLimit e D).Elem, E (maxElem a (1 : Qρ.Elem)) = a.val)
    (hfix : ∀ i : ι, E (j (kazhdanElem (D ⊗ₛ N))) (delta (0,((i,0),(1 : Γ)))) =
      delta (0,((i,0),(1 : Γ))))
    (p : (baseAlg D ⊗ₘ Qρ).Elem)
    (hRange : (corner (baseAlg D ⊗ₘ Qρ).forget p.val).set = Set.range (baseCornerCoefficient D)) :
    ∀ x : (baseAlg D ⊗ₘ Qρ).Elem, x.val ∈ (corner (baseAlg D ⊗ₘ Qρ).forget p.val).set →
      j x = 0 → x = 0 := by
  intro x hx hz
  have h : x.val ∈ Set.range (baseCornerCoefficient D) := hRange ▸ hx
  obtain ⟨d, hd⟩ := h
  exact base_corner_kernel e D f f₀ hf₀ hf j hj E hE hfix x d hd.symm hz

set_option synthInstance.maxHeartbeats 80000 in
private def cornerInclusion {α : Type} (A : Alg α) {p : A.Elem}
    (hp : IsStarProjection p.val) : (corner A.forget p.val).Elem →⋆ₙₐ[ℂ] A.Elem where
  toFun x := ⟨x.val, ((mem_projection_corner A.forget hp p.property).mp x.property).1⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

set_option synthInstance.maxHeartbeats 80000 in
private def cornerImageHom {α β : Type} {A : Alg α} {L : Alg β} {p : A.Elem}
    (hp : IsStarProjection p.val) (j : A.Elem →⋆ₐ[ℂ] L.Elem) :
    (corner A.forget p.val).Elem →⋆ₙₐ[ℂ] B β :=
  L.alg.subtype.toNonUnitalStarAlgHom.comp (j.toNonUnitalStarAlgHom.comp (cornerInclusion A hp))

set_option synthInstance.maxHeartbeats 65000 in
private theorem cornerImageHom_injective {α β : Type} {A : Alg α} {L : Alg β} {p : A.Elem}
    (hp : IsStarProjection p.val) (j : A.Elem →⋆ₐ[ℂ] L.Elem)
    (hzero : ∀ x : A.Elem, x.val ∈ (corner A.forget p.val).set → j x = 0 → x = 0) :
    Function.Injective (cornerImageHom hp j) := by
  apply (injective_iff_map_eq_zero (cornerImageHom hp j)).mpr
  intro x hx
  have hJ : j (cornerInclusion A hp x) = 0 := Subtype.ext hx
  have hz := hzero (cornerInclusion A hp x) x.property hJ
  exact Subtype.ext (congrArg (fun y : A.Elem => y.val) hz)

set_option synthInstance.maxHeartbeats 80000 in
private theorem corner_transport {α β : Type} {A : Alg α} {L : Alg β} {p : A.Elem}
    (hp : IsStarProjection p.val) (j : A.Elem →⋆ₐ[ℂ] L.Elem)
    (hzero : ∀ x : A.Elem, x.val ∈ (corner A.forget p.val).set → j x = 0 → x = 0)
    (hcoverage : ∀ x : L.Elem, (j p).val * x.val * (j p).val ∈ Set.range (cornerImageHom hp j)) :
    {x : L.Elem | x.val ∈ (corner L.forget (j p).val).set} =
      j '' {x : A.Elem | x.val ∈ (corner A.forget p.val).set} ∧
    IsNIso (corner L.forget (j p).val) (corner A.forget p.val) := by
  let C := corner A.forget p.val
  let D := corner L.forget (j p).val
  let f := cornerImageHom hp j
  have hpp : p*p = p := Subtype.ext hp.1
  have hps : star p = p := Subtype.ext hp.2
  have hq : IsStarProjection (j p).val := by
    have h₁ : j p * j p = j p := (map_mul j p p).symm.trans (congrArg j hpp)
    have h₂ : star (j p) = j p := (map_star j p).symm.trans (congrArg j hps)
    exact ⟨congrArg Subtype.val h₁,congrArg Subtype.val h₂⟩
  have hmap (x : C.Elem) : f x ∈ D.set := by
    apply (mem_projection_corner L.forget hq (j p).property).mpr
    obtain ⟨_,h₁,h₂⟩ := (mem_projection_corner A.forget hp p.property).mp x.property
    let y := cornerInclusion A hp x
    have hl : p*y = y := by
      apply Subtype.ext
      change p.val*x.val = x.val
      exact h₁
    have hr : y*p = y := by
      apply Subtype.ext
      change x.val*p.val = x.val
      exact h₂
    refine ⟨(j y).property, ?_, ?_⟩
    · change (j p * j y).val = (j y).val
      rw [← map_mul,hl]
    · change (j y * j p).val = (j y).val
      rw [← map_mul,hr]
  have hrange : D.set = Set.range f := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨hxL,h₁,h₂⟩ := (mem_projection_corner L.forget hq (j p).property).mp hx
      have h := hcoverage ⟨x,hxL⟩
      change (j p).val*x*(j p).val ∈ Set.range f at h
      rwa [h₁,h₂] at h
    · rintro _ ⟨x,rfl⟩
      exact hmap x
  constructor
  · apply Set.ext
    intro x
    constructor
    · intro hx
      change x.val ∈ D.set at hx
      rw [hrange] at hx
      obtain ⟨y,hy⟩ := hx
      refine ⟨cornerInclusion A hp y, ?_, ?_⟩
      · change y.val ∈ C.set
        exact y.property
      · apply Subtype.ext
        exact hy
    · rintro ⟨y,hy,rfl⟩
      change (j y).val ∈ D.set
      let x : C.Elem := ⟨y.val,hy⟩
      have hxy : cornerInclusion A hp x = y := Subtype.ext rfl
      have hm := hmap x
      change (j (cornerInclusion A hp x)).val ∈ D.set at hm
      rwa [hxy] at hm
  · let F := f.codRestrict D.alg (fun x => hmap x)
    have hi : Function.Injective f := cornerImageHom_injective hp j hzero
    have hbij : Function.Bijective F := by
      constructor
      · exact (NonUnitalStarAlgHom.injective_codRestrict _ _ _).2 hi
      · intro x
        have hx : x.val ∈ D.set := x.property
        rw [hrange] at hx
        obtain ⟨y,hy⟩ := hx
        exact ⟨y,Subtype.ext hy⟩
    exact ⟨(StarAlgEquiv.ofBijective F hbij).symm⟩

private theorem compressed_max_span {α β : Type} (S : Alg α) (C : Alg β)
    (R : Submodule ℂ (B (MaxIndex S C))) (hR : IsClosed (R : Set (B (MaxIndex S C))))
    (P : B (MaxIndex S C)) (X : Set S.Elem) (hX : Dense X)
    (h : ∀ a ∈ X, ∀ b : C.Elem, P * maxOp a b * P ∈ R) :
    ∀ x : (S ⊗ₘ C).Elem, P * x.val * P ∈ R := by
  have hprod (a : S.Elem) (b : C.Elem) : maxLeft S C a * maxOp (1 : S.Elem) b = maxOp a b := by
    change maxOp a (1 : C.Elem) * maxOp (1 : S.Elem) b = _
    rw [maxOp_mul,mul_one,one_mul]
  have hpure (a : S.Elem) (b : C.Elem) : P * maxOp a b * P ∈ R := by
    let F (d : S.Elem) := P * (maxLeft S C d * maxOp (1 : S.Elem) b) * P
    have hc : Continuous F :=
      (continuous_const.mul ((map_continuous (maxLeft S C)).mul continuous_const)).mul continuous_const
    have hset : IsClosed {x : S.Elem | F x ∈ R} := hR.preimage hc
    have hcover : X ⊆ {x : S.Elem | F x ∈ R} := by
      intro d hd
      change P * (maxLeft S C d * maxOp (1 : S.Elem) b) * P ∈ R
      rw [hprod]
      exact h d hd b
    have hz := closure_minimal hcover hset (hX a)
    change P * (maxLeft S C a * maxOp (1 : S.Elem) b) * P ∈ R at hz
    rwa [hprod] at hz
  intro x
  have hx : x.val ∈ (S ⊗ₘ C).set := x.property
  rw [maxSpan_dense] at hx
  let T : Set (B (MaxIndex S C)) := {z | P*z*P ∈ R}
  have hc : IsClosed T := hR.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  apply closure_minimal _ hc hx
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,b,rfl⟩ := hz
    exact hpure a b
  | zero =>
    change P*0*P ∈ R
    simpa only [mul_zero,zero_mul] using R.zero_mem
  | add a b _ _ ha hb =>
    change P*a*P ∈ R at ha
    change P*b*P ∈ R at hb
    change P*(a+b)*P ∈ R
    simpa only [mul_add,add_mul] using R.add_mem ha hb
  | smul c a _ ha =>
    change P*a*P ∈ R at ha
    change P*(c • a)*P ∈ R
    simpa only [mul_smul_comm,smul_mul_assoc] using R.smul_mem c ha

private theorem second_block_sum_bound (U : Alg ι) (e : Embedding U) {n : ℕ}
    (a : Fin n → (baseAlg U).Elem) (b : Fin n → Qρ.Elem) :
    ‖∑ i, maxOp (e.hom (a i)) (b i)‖ ≤ ‖∑ i, (a i).val ⊗ₒ (b i).val‖ := by
  let π := V.alg.subtype.comp e.hom
  have hn := spatial_rep_norm (baseAlg U) π (Subtype.val_injective.comp e.faithful)
    a (fun i => (b i).val)
  rw [max_norm, ← hn]
  have h0 : 0 ≤ ‖∑ i, π (a i) ⊗ₒ (b i).val‖ := norm_nonneg _
  rcases isEmpty_or_nonempty (Pairs V Qρ) with h | h
  · simpa only [iSup_of_empty', Real.sSup_empty] using h0
  · exact ciSup_le fun p =>
      cuntz_tensor Qρ p.first p.second p.commute n (fun i => e.hom (a i)) b

private theorem starHom_factor {X Y Z : Type*} [Ring X] [Ring Y] [Ring Z]
    [StarRing X] [StarRing Y] [StarRing Z] [Algebra ℂ X] [Algebra ℂ Y] [Algebra ℂ Z]
    (K : X →⋆ₐ[ℂ] Y) (f : X →⋆ₐ[ℂ] Z) (hs : Function.Surjective K)
    (hker : ∀ x, K x = 0 → f x = 0) :
    ∃ g : Y →⋆ₐ[ℂ] Z, ∀ x, f x = g (K x) := by
  let G (y : Y) := f (hs y).choose
  have hG (x : X) : G (K x) = f x := by
    let x' := (hs (K x)).choose
    have hx : K x' = K x := (hs (K x)).choose_spec
    have hd : K (x' - x) = 0 := by rw [map_sub, hx, sub_self]
    have hz := hker (x'-x) hd
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  let g : Y →⋆ₐ[ℂ] Z :=
    { toFun := G
      map_one' := by rw [← map_one K, hG, map_one]
      map_zero' := by rw [← map_zero K, hG, map_zero]
      map_add' := by
        intro y z
        obtain ⟨a,rfl⟩ := hs y
        obtain ⟨b,rfl⟩ := hs z
        simp only [← map_add K, hG, map_add f]
      map_mul' := by
        intro y z
        obtain ⟨a,rfl⟩ := hs y
        obtain ⟨b,rfl⟩ := hs z
        simp only [← map_mul K, hG, map_mul f]
      commutes' c := by
        rw [← K.commutes, hG]
        exact f.commutes c
      map_star' := by
        intro y
        obtain ⟨x,rfl⟩ := hs y
        rw [← map_star K, hG, hG, map_star] }
  exact ⟨g, fun x => (hG x).symm⟩

set_option maxHeartbeats 1000000 in
/-- Proposition 4.2(2), proof, the second block kills the kernel of the spatial comparison. -/
theorem second_block_factors [Countable ι] (U : Alg ι) (e : Embedding U) :
    ∃ f : (baseAlg U ⊗ₘ Qρ).Elem →⋆ₐ[ℂ] (V ⊗ₘ Qρ).Elem,
      (∀ a b, f (maxElem a b) = maxElem (e.hom a) b) ∧
      ∃ g : (baseAlg U ⊗ₛ Qρ).Elem →⋆ₐ[ℂ] (V ⊗ₘ Qρ).Elem,
        ∀ x, f x = g (kappa (baseAlg U) Qρ x) := by
  classical
  let S := baseAlg U
  let M := S ⊗ₘ Qρ
  let P := S ⊗ₛ Qρ
  let K := kappa S Qρ
  obtain ⟨f, hf'⟩ := (max_functor e.hom (StarAlgHom.id ℂ Qρ.Elem)).exists
  have hf (a : S.Elem) (b : Qρ.Elem) : f (maxElem a b) = maxElem (e.hom a) b :=
    hf' a b
  have hs : Function.Surjective K := (exists_kappa S Qρ).choose_spec.1
  have hK (a : S.Elem) (b : Qρ.Elem) : K (maxElem a b) = spElem a b :=
    (exists_kappa S Qρ).choose_spec.2 a b
  have hfin {n : ℕ} (a : Fin n → S.Elem) (b : Fin n → Qρ.Elem) :
      ‖f (∑ i, maxElem (a i) (b i))‖ ≤ ‖K (∑ i, maxElem (a i) (b i))‖ := by
    let L := (V ⊗ₘ Qρ).alg.subtype.comp f
    let R := P.alg.subtype.comp K
    change ‖L (∑ i, maxElem (a i) (b i))‖ ≤ ‖R (∑ i, maxElem (a i) (b i))‖
    have hleft (i : Fin n) : L (maxElem (a i) (b i)) = maxOp (e.hom (a i)) (b i) :=
      congrArg (fun x : (V ⊗ₘ Qρ).Elem => x.val) (hf (a i) (b i))
    have hright (i : Fin n) : R (maxElem (a i) (b i)) = (a i).val ⊗ₒ (b i).val :=
      congrArg (fun x : P.Elem => x.val) (hK (a i) (b i))
    rw [map_sum L, map_sum R]
    simp only [hleft, hright]
    exact second_block_sum_bound U e a b
  let X : Set (B (MaxIndex S Qρ)) := {x | ∃ a b, x = maxOp (S := S) (C := Qρ) a b}
  let Y : Set M.Elem := Subtype.val ⁻¹' (Submodule.span ℂ X : Set (B (MaxIndex S Qρ)))
  have hY : Dense Y := by
    intro x
    rw [closure_subtype]
    have hspan : (Submodule.span ℂ X : Set (B (MaxIndex S Qρ))) ⊆ M.set := by
      change Submodule.span ℂ X ≤ M.alg.toSubalgebra.toSubmodule
      apply Submodule.span_le.mpr
      rintro _ ⟨a,b,rfl⟩
      exact maxOp_mem a b
    rw [show Subtype.val '' Y = (Submodule.span ℂ X : Set (B (MaxIndex S Qρ))) by
      exact Set.image_preimage_eq_of_subset (fun u hu => ⟨⟨u, hspan hu⟩, rfl⟩)]
    rw [← maxSpan_dense S Qρ]
    exact x.property
  have hYbound (x : M.Elem) (hx : x ∈ Y) : ‖f x‖ ≤ ‖K x‖ := by
    obtain ⟨l,hl⟩ := (Finsupp.mem_span_iff_linearCombination ℂ X x.val).mp hx
    choose a b hab using fun z : X => z.property
    let I := l.support
    let r : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
    let a' (i : Fin (Fintype.card I)) := l (r i).val • a (r i).val
    let b' (i : Fin (Fintype.card I)) := b (r i).val
    have he : x = ∑ i, maxElem (a' i) (b' i) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      simp only [maxElem, a', b', maxOp_smul_left, ← hab]
      rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum]
      rw [← Finset.sum_attach]
      exact Fintype.sum_equiv r.symm _ _ fun i => by simp
    rw [he]
    exact hfin a' b'
  have hnorm : ∀ x : M.Elem, ‖f x‖ ≤ ‖K x‖ :=
    fun x => (isClosed_le (map_continuous f).norm (map_continuous K).norm).closure_subset_iff.mpr
      hYbound (hY x)
  have hker (x : M.Elem) (hx : K x = 0) : f x = 0 := by
    simpa only [hx, norm_zero, norm_le_zero_iff] using hnorm x
  exact ⟨f, hf, starHom_factor K f hs hker⟩

private theorem op_ext_basis {α : Type*} {T S : B α}
    (h : ∀ i j, T (delta i) j = S (delta i) j) : T = S := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  intro i
  ext1
  change T (delta i) = S (delta i)
  exact lp.ext (funext (h i))

variable {ι : Type}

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

private def columnsEquiv (α : Type) (n : ℕ) : L2 (Fin n × α) ≃ₗᵢ[ℂ] Col n (L2 α) :=
  (reindex (Equiv.sigmaEquivProd (Fin n) α).symm).trans
    ((sigmaHilbertEquiv (fun _ : Fin n => α)).trans (lpPiLpₗᵢ _ ℂ))

private theorem columnsEquiv_apply {α : Type} {n : ℕ}
    (x : L2 (Fin n × α)) (i : Fin n) (u : α) :
    columnsEquiv α n x i u = x (i,u) :=
  (exists_reindex (Equiv.sigmaEquivProd (Fin n) α).symm).choose_spec x (i,u)

private def entryRepresentation (α : Type) (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) (B α) →⋆ₐ[ℂ] B (Fin n × α) :=
  (columnsEquiv α n).symm.conjStarAlgEquiv.toStarAlgHom.comp (ampHom α n)

private theorem columnsEquiv_delta {α : Type} {n : ℕ} (j : Fin n) (v : α) :
    columnsEquiv α n (delta (j,v)) = PiLp.single 2 j (delta v) := by
  classical
  apply PiLp.ext
  intro i
  apply lp.ext
  funext u
  rw [columnsEquiv_apply]
  by_cases h : i = j
  · subst i
    simp [delta, lp.single_apply, Pi.single_apply, Prod.mk.injEq]
  · simp [delta, lp.single_apply, Pi.single_apply, Prod.mk.injEq, h]

private theorem entryRepresentation_apply {α : Type} {n : ℕ}
    (a : CStarMatrix (Fin n) (Fin n) (B α)) :
    entryRepresentation α n a = entryOp (CStarMatrix.ofMatrix.symm a) := by
  classical
  apply op_ext_basis
  rintro ⟨j,v⟩ ⟨i,u⟩
  rw [← columnsEquiv_apply (entryRepresentation α n a (delta (j,v))) i u]
  let R := columnsEquiv α n
  change R (R.symm (amp n (CStarMatrix.ofMatrix.symm a) (R (delta (j,v))))) i u = _
  rw [R.apply_symm_apply]
  change amp n (CStarMatrix.ofMatrix.symm a) (columnsEquiv α n (delta (j,v))) i u = _
  rw [columnsEquiv_delta, amp_apply]
  erw [(exists_entryOp (CStarMatrix.ofMatrix.symm a)).choose_spec i j u v]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    simp [PiLp.single_apply, hl]
  · simp

private theorem entryRepresentation_injective (α : Type) (n : ℕ) :
    Function.Injective (entryRepresentation α n) := by
  intro a b hab
  apply CStarMatrix.ext
  intro i j
  apply op_ext_basis
  intro v u
  rw [entryRepresentation_apply, entryRepresentation_apply] at hab
  exact ((exists_entryOp (CStarMatrix.ofMatrix.symm a)).choose_spec i j u v).symm.trans
    ((congrArg (fun T : B (Fin n × α) => T (delta (j,v)) (i,u)) hab).trans
      ((exists_entryOp (CStarMatrix.ofMatrix.symm b)).choose_spec i j u v))

private def matrixRepresentation {α : Type} (S : Alg α) (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) S.Elem →⋆ₐ[ℂ] B (Fin n × α) :=
  (entryRepresentation α n).comp
    (CStarMatrix.ofMatrixStarAlgEquiv.toStarAlgHom.comp
      ((mapMatrix n S.alg.subtype).comp CStarMatrix.ofMatrixStarAlgEquiv.symm.toStarAlgHom))

private theorem matrixRepresentation_apply {α : Type} (S : Alg α) (n : ℕ)
    (a : CStarMatrix (Fin n) (Fin n) S.Elem) :
    matrixRepresentation S n a = entryOp (fun i j => (a i j).val) := by
  change entryRepresentation α n (CStarMatrix.ofMatrix (fun i j => (a i j).val)) = _
  rw [entryRepresentation_apply]
  rfl

private theorem matrixRepresentation_injective {α : Type} (S : Alg α) (n : ℕ) :
    Function.Injective (matrixRepresentation S n) := by
  intro a b hab
  have h := entryRepresentation_injective α n (show
    entryRepresentation α n (CStarMatrix.ofMatrix (fun i j => (a i j).val)) =
        entryRepresentation α n (CStarMatrix.ofMatrix (fun i j => (b i j).val)) from hab)
  apply CStarMatrix.ext
  intro i j
  apply Subtype.ext
  exact congrArg (fun x : CStarMatrix (Fin n) (Fin n) (B α) => x i j) h

private theorem matrixAlg_iso {α : Type} (S : Alg α) (n : ℕ) :
    ∃ F : CStarMatrix (Fin n) (Fin n) S.Elem ≃⋆ₐ[ℂ] (matrixAlg n S).Elem,
      ∀ a, (F a).val = entryOp (fun i j => (a i j).val) := by
  letI : PartialOrder S.Elem := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing S.Elem := CStarAlgebra.spectralOrderedRing _
  let f := matrixRepresentation S n
  let R := f.range
  have hf := matrixRepresentation_injective S n
  have hc : IsClosed (R : Set (B (Fin n × α))) :=
    (NonUnitalStarAlgHom.isometry f hf).isClosedEmbedding.isClosed_range
  have he : R = (matrixAlg n S).alg := by
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      change f a ∈ (matrixAlg n S).set
      rw [matrixRepresentation_apply]
      exact entry_mem (CStarMatrix.ofMatrix.symm a)
    · apply StarSubalgebra.topologicalClosure_minimal _ hc
      apply StarAlgebra.adjoin_le
      rintro _ ⟨a,ha,rfl⟩
      let b : CStarMatrix (Fin n) (Fin n) S.Elem := CStarMatrix.ofMatrix (fun i j => ⟨a i j,ha i j⟩)
      exact ⟨b, matrixRepresentation_apply S n b⟩
  let P (T : StarSubalgebra ℂ (B (Fin n × α))) :=
    ∃ F : CStarMatrix (Fin n) (Fin n) S.Elem ≃⋆ₐ[ℂ] ↥T,
      ∀ a, (F a).val = entryOp (fun i j => (a i j).val)
  exact (congrArg P he).mp ⟨StarAlgEquiv.ofInjective f hf, matrixRepresentation_apply S n⟩

private theorem spatial_mono {α β : Type} {S T : Alg α} {A C : Alg β}
    (h : S.set ⊆ T.set) (h' : A.set ⊆ C.set) :
    (S ⊗ₛ A).set ⊆ (T ⊗ₛ C).set := by
  change (S ⊗ₛ A).alg ≤ (T ⊗ₛ C).alg
  apply StarSubalgebra.topologicalClosure_minimal _ (T ⊗ₛ C).closed
  apply StarAlgebra.adjoin_le
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact spatial_generator (⟨x,h hx⟩ : T.Elem) (⟨y,h' hy⟩ : C.Elem)

private theorem base_mono {ι : Type} {D U : Alg ι} (hD : D.set ⊆ U.set) :
    (baseAlg D).alg ≤ (baseAlg U).alg :=
  spatial_mono (spatial_mono hD (fun _ h => h)) (fun _ h => h)

private def representedStageHom {ι : Type} {U : Alg ι} (e : Embedding U)
    {D : Alg ι} (hD : D.set ⊆ U.set) (k : ℕ) :
    CStarMatrix (Fin (2^k)) (Fin (2^k)) (baseAlg D).Elem →⋆ₐ[ℂ] B (LimitIndex ι) :=
  (theta_embedding e k).choose.comp
    ((mapMatrix _ (StarSubalgebra.inclusion (base_mono hD))).comp
      CStarMatrix.ofMatrixStarAlgEquiv.symm.toStarAlgHom)

private theorem representedStageHom_apply {ι : Type} {U : Alg ι} (e : Embedding U)
    {D : Alg ι} (hD : D.set ⊆ U.set) (k : ℕ)
    (a : CStarMatrix (Fin (2^k)) (Fin (2^k)) (baseAlg D).Elem) :
    representedStageHom e hD k a =
      theta e (k := k) (fun i j => ⟨(a i j).val, base_mono hD (a i j).property⟩) :=
  (theta_embedding e k).choose_spec.2 _

private theorem representedStageHom_injective {ι : Type} {U : Alg ι} (e : Embedding U)
    {D : Alg ι} (hD : D.set ⊆ U.set) (k : ℕ) :
    Function.Injective (representedStageHom e hD k) := by
  intro a b hab
  have h := (theta_embedding e k).choose_spec.1
    (show (theta_embedding e k).choose (fun i j => ⟨(a i j).val, base_mono hD (a i j).property⟩) =
      (theta_embedding e k).choose (fun i j => ⟨(b i j).val, base_mono hD (b i j).property⟩)
      from hab)
  apply CStarMatrix.ext
  intro i j
  exact Subtype.ext (congrArg (fun x : Stage U k => (x i j).val) h)

private def representedStage {ι : Type} {U : Alg ι} (e : Embedding U)
    {D : Alg ι} (hD : D.set ⊆ U.set) (k : ℕ) : Alg (LimitIndex ι) := by
  letI : PartialOrder (baseAlg D).Elem := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (baseAlg D).Elem := CStarAlgebra.spectralOrderedRing _
  let f := representedStageHom e hD k
  have hf := NonUnitalStarAlgHom.isometry f (representedStageHom_injective e hD k)
  exact ⟨f.range, hf.isClosedEmbedding.isClosed_range⟩

private theorem matrix_subtype_range {I R : Type*} {X Y : Set R} (h : X ⊆ Y) :
    Set.range (fun a : CStarMatrix I I X =>
      show Matrix I I Y from fun i j => ⟨(a i j).val,h (a i j).property⟩) =
      {x : Matrix I I Y | ∀ i j, (x i j).val ∈ X} := by
  apply Set.ext
  intro x
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a,rfl⟩ i j
    exact (a i j).property
  · intro hx
    let a : CStarMatrix I I X := CStarMatrix.ofMatrix (fun i j => ⟨(x i j).val,hx i j⟩)
    exact ⟨a, Matrix.ext fun i j => Subtype.ext rfl⟩

private theorem representedStage_set {ι : Type} {U : Alg ι} (e : Embedding U)
    {D : Alg ι} (hD : D.set ⊆ U.set) (k : ℕ) :
    (representedStage e hD k).set =
      theta e '' {x : Stage U k | ∀ i j, (x i j).val ∈ (baseAlg D).set} := by
  change Set.range (representedStageHom e hD k) = _
  have hm : (baseAlg D).set ⊆ (baseAlg U).set := base_mono hD
  let g (a : CStarMatrix (Fin (2^k)) (Fin (2^k)) (baseAlg D).Elem) : Stage U k :=
    fun i j => ⟨(a i j).val, hm (a i j).property⟩
  calc
    Set.range (representedStageHom e hD k) = Set.range (theta e ∘ g) :=
      congrArg Set.range (funext (representedStageHom_apply e hD k))
    _ = theta e '' Set.range g := Set.range_comp _ _
    _ = _ := congrArg (fun S : Set (Stage U k) => theta e '' S)
      (matrix_subtype_range (I := Fin (2^k)) hm)

private theorem stage_le_limit {ι : Type} {U : Alg ι}
    (e : Embedding U) {D : Alg ι} (hD : D.set ⊆ U.set) (k : ℕ) :
    (representedStage e hD k).set ⊆ (simpleLimit e D).set := by
  rw [representedStage_set]
  rintro _ ⟨x,hx,rfl⟩
  exact subset_closure (StarAlgebra.subset_adjoin ℂ _ ⟨k,x,hx,rfl⟩)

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

private def dyadicBlock {A : Type*} [Semiring A] [StarRing A] [Algebra ℂ A]
    (k : ℕ) (f : A →⋆ₐ[ℂ] A) :
    Matrix (Fin (2^k)) (Fin (2^k)) A →⋆ₐ[ℂ]
      Matrix (Fin (2^(k+1))) (Fin (2^(k+1))) A :=
  (StarAlgEquiv.ofAlgEquiv (Matrix.reindexAlgEquiv ℂ _ (dyadicEquiv k)) (by
    intro x
    apply Matrix.ext
    intro i j
    rfl)).toStarAlgHom.comp (doubleMatrix _ f)

private theorem dyadicBlock_apply {A : Type*} [Semiring A] [StarRing A] [Algebra ℂ A]
    (k : ℕ) (f : A →⋆ₐ[ℂ] A) (x : Matrix (Fin (2^k)) (Fin (2^k)) A)
    (i j : Fin (2^(k+1))) :
    dyadicBlock k f x i j =
      if i.val < 2^k then (if j.val < 2^k then x (lowIndex k i.val) (lowIndex k j.val) else 0)
      else if j.val < 2^k then 0 else f (x (lowIndex k i.val) (lowIndex k j.val)) := by
  have hL (i : Fin (2^k)) : ((dyadicEquiv k) (Sum.inl i)).val < 2^k := i.isLt
  have hR (i : Fin (2^k)) : ¬ ((dyadicEquiv k) (Sum.inr i)).val < 2^k := by
    change ¬ 2^k + i.val < 2^k
    omega
  have lowLeft (i : Fin (2^k)) : lowIndex k ((dyadicEquiv k) (Sum.inl i)).val = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have lowRight (i : Fin (2^k)) : lowIndex k ((dyadicEquiv k) (Sum.inr i)).val = i := by
    apply Fin.ext
    change (2^k + i.val) % 2^k = i.val
    rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  obtain ⟨i,rfl⟩ := (dyadicEquiv k).surjective i
  obtain ⟨j,rfl⟩ := (dyadicEquiv k).surjective j
  change Matrix.reindex (dyadicEquiv k) (dyadicEquiv k) (doubleMatrix _ f x)
      (dyadicEquiv k i) (dyadicEquiv k j) = _
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      ite_eq_left (hL _), ite_eq_right (hR _), lowLeft, lowRight] <;> rfl

private theorem dyadicBlock_map {A B : Type*} [Semiring A] [StarRing A] [Algebra ℂ A]
    [Semiring B] [StarRing B] [Algebra ℂ B] (k : ℕ)
    (f : A →⋆ₐ[ℂ] A) (g : B →⋆ₐ[ℂ] B) (F : A → B)
    (h0 : F 0 = 0) (hF : ∀ a, F (f a) = g (F a))
    (x : Matrix (Fin (2^k)) (Fin (2^k)) A) :
    (dyadicBlock k f x).map F = dyadicBlock k g (x.map F) := by
  apply Matrix.ext
  intro i j
  change F (dyadicBlock k f x i j) = _
  rw [dyadicBlock_apply, dyadicBlock_apply]
  by_cases hi : i.val < 2^k <;> by_cases hj : j.val < 2^k <;>
    simp [hi,hj,Matrix.map_apply,hF,h0]

private theorem dyadicBlock_single {A : Type*} [Semiring A] [StarRing A] [Algebra ℂ A]
    (k : ℕ) (f : A →⋆ₐ[ℂ] A) {p : A} (hp : f p = 0)
    (i j : Fin (2^k)) :
    dyadicBlock k f (Matrix.single i j p) =
      Matrix.single (Fin.castLE (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)) i)
        (Fin.castLE (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)) j) p := by
  apply Matrix.ext
  intro a b
  rw [dyadicBlock_apply, Matrix.single_apply]
  by_cases ha : a.val < 2^k <;> by_cases hb : b.val < 2^k
  · simp only [ite_eq_left ha, ite_eq_left hb, Matrix.single_apply]
    have h₁ : i = lowIndex k a.val ↔ Fin.castLE (Nat.pow_le_pow_right (by decide)
        (Nat.le_succ k)) i = a := by
      rw [← Fin.val_inj, ← Fin.val_inj]
      change i.val = a.val % 2^k ↔ i.val = a.val
      rw [Nat.mod_eq_of_lt ha]
    have h₂ : j = lowIndex k b.val ↔ Fin.castLE (Nat.pow_le_pow_right (by decide)
        (Nat.le_succ k)) j = b := by
      rw [← Fin.val_inj, ← Fin.val_inj]
      change j.val = b.val % 2^k ↔ j.val = b.val
      rw [Nat.mod_eq_of_lt hb]
    simp only [h₁,h₂]
  · have hj : Fin.castLE (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)) j ≠ b := fun he =>
      hb (congrArg Fin.val he ▸ j.isLt)
    simp [ha,hb,Matrix.single_apply,hj]
  · have hi : Fin.castLE (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)) i ≠ a := fun he =>
      ha (congrArg Fin.val he ▸ i.isLt)
    simp [ha,hb,Matrix.single_apply,hi]
  · have hi : Fin.castLE (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)) i ≠ a := fun he =>
      ha (congrArg Fin.val he ▸ i.isLt)
    simp [ha,hb,Matrix.single_apply,apply_ite f,hp,hi]

private def stageIntoLimit {ι : Type} {U D : Alg ι} (e : Embedding U)
    (hD : D.set ⊆ U.set) (k : ℕ) :
    (matrixAlg (2^k) (baseAlg D)).Elem →⋆ₐ[ℂ] (simpleLimit e D).Elem := by
  let F := (matrixAlg_iso (baseAlg D) (2^k)).choose
  let H := (representedStageHom e hD k).comp F.symm.toStarAlgHom
  refine H.codRestrict (simpleLimit e D).alg (fun x => ?_)
  exact stage_le_limit e hD k (show H x ∈ (representedStage e hD k).set from
    ⟨F.symm x,rfl⟩)

private theorem stageIntoLimit_entries {ι : Type} {U D : Alg ι} (e : Embedding U)
    (hD : D.set ⊆ U.set) (k : ℕ) (a : Stage D k) :
    (stageIntoLimit e hD k (entryElem a)).val =
      theta e (k := k) (fun i j => ⟨(a i j).val, base_mono hD (a i j).property⟩) := by
  let F := (matrixAlg_iso (baseAlg D) (2^k)).choose
  have hF : F (CStarMatrix.ofMatrix a) = entryElem a :=
    Subtype.ext ((matrixAlg_iso (baseAlg D) (2^k)).choose_spec (CStarMatrix.ofMatrix a))
  change representedStageHom e hD k (F.symm (entryElem a)) = _
  rw [← hF,F.symm_apply_apply]
  exact representedStageHom_apply e hD k (CStarMatrix.ofMatrix a)

private def stageMaxIntoLimit {ι : Type} {U D : Alg ι} (e : Embedding U)
    (hD : D.set ⊆ U.set) (k : ℕ) :
    (matrixAlg (2^k) (baseAlg D ⊗ₘ Qρ)).Elem →⋆ₐ[ℂ] (simpleLimit e D ⊗ₘ Qρ).Elem :=
  ((max_functor (stageIntoLimit e hD k) (StarAlgHom.id ℂ Qρ.Elem)).exists.choose).comp
    ((matrix_max (2^k) (baseAlg D) Qρ).choose.symm.toStarAlgHom)

private theorem stageMaxIntoLimit_entries {ι : Type} {U D : Alg ι}
    (e : Embedding U) (hD : D.set ⊆ U.set) (k : ℕ) (a : Stage D k) (b : Qρ.Elem) :
    stageMaxIntoLimit e hD k (entryElem (fun i j => maxElem (a i j) b)) =
      maxElem (stageIntoLimit e hD k (entryElem a)) b := by
  let F := (matrix_max (2^k) (baseAlg D) Qρ).choose
  let G := (max_functor (stageIntoLimit e hD k) (StarAlgHom.id ℂ Qρ.Elem)).exists.choose
  change G (F.symm (entryElem (fun i j => maxElem (a i j) b))) = _
  have hf := (matrix_max (2^k) (baseAlg D) Qρ).choose_spec a b
  change F (maxElem (entryElem a) b) = _ at hf
  rw [← hf,F.symm_apply_apply]
  exact (max_functor (stageIntoLimit e hD k) (StarAlgHom.id ℂ Qρ.Elem)).exists.choose_spec _ _

private def concreteMatrixIso {α : Type} (S : Alg α) (n : ℕ) :
    Matrix (Fin n) (Fin n) S.Elem ≃⋆ₐ[ℂ] (matrixAlg n S).Elem :=
  CStarMatrix.ofMatrixStarAlgEquiv.trans (matrixAlg_iso S n).choose

private theorem concreteMatrixIso_apply {α : Type} (S : Alg α) (n : ℕ)
    (a : Matrix (Fin n) (Fin n) S.Elem) :
    concreteMatrixIso S n a = entryElem a :=
  Subtype.ext ((matrixAlg_iso S n).choose_spec (CStarMatrix.ofMatrix a))

private def stageBlock {α : Type} {S : Alg α}
    (k : ℕ) (f : S.Elem →⋆ₐ[ℂ] S.Elem) :
    (matrixAlg (2^k) S).Elem →⋆ₐ[ℂ] (matrixAlg (2^(k+1)) S).Elem :=
  (concreteMatrixIso S (2^(k+1))).toStarAlgHom.comp
    ((dyadicBlock k f).comp (concreteMatrixIso S (2^k)).symm.toStarAlgHom)

private theorem stageBlock_entries {α : Type} {S : Alg α} (k : ℕ)
    (f : S.Elem →⋆ₐ[ℂ] S.Elem) (a : Matrix (Fin (2^k)) (Fin (2^k)) S.Elem) :
    stageBlock k f (entryElem a) = entryElem (dyadicBlock k f a) := by
  change concreteMatrixIso S (2^(k+1)) (dyadicBlock k f
    ((concreteMatrixIso S (2^k)).symm (entryElem a))) = _
  rw [← concreteMatrixIso_apply S (2^k) a, StarAlgEquiv.symm_apply_apply,
    concreteMatrixIso_apply]

private def stageLeg {ι : Type} {U D : Alg ι} (e : Embedding U) (hD : D.set ⊆ U.set) :
    (baseAlg D).Elem →⋆ₐ[ℂ] (baseAlg D).Elem :=
  (((psiLeg D).comp e.hom).comp (StarSubalgebra.inclusion (base_mono hD)))

private theorem stageIntoLimit_compatible {ι : Type} {U D : Alg ι}
    (e : Embedding U) (hD : D.set ⊆ U.set) (k : ℕ)
    (x : (matrixAlg (2^k) (baseAlg D)).Elem) :
    stageIntoLimit e hD (k+1) (stageBlock k (stageLeg e hD) x) =
      stageIntoLimit e hD k x := by
  obtain ⟨a,rfl⟩ := (concreteMatrixIso (baseAlg D) (2^k)).surjective x
  change stageIntoLimit e hD (k+1) (stageBlock k (stageLeg e hD) (concreteMatrixIso _ _ a)) =
    stageIntoLimit e hD k (concreteMatrixIso _ _ a)
  rw [concreteMatrixIso_apply, stageBlock_entries]
  apply Subtype.ext
  rw [stageIntoLimit_entries, stageIntoLimit_entries]
  let inc : (baseAlg D).Elem →⋆ₐ[ℂ] (baseAlg U).Elem :=
    StarSubalgebra.inclusion (base_mono hD)
  let ψ := (psiLeg U).comp e.hom
  have hLeg (x : (baseAlg D).Elem) : inc (stageLeg e hD x) = ψ (inc x) :=
    Subtype.ext rfl
  change theta e ((dyadicBlock k (stageLeg e hD) a).map inc) = theta e (a.map inc)
  rw [dyadicBlock_map k _ ψ inc (map_zero inc) hLeg]
  have hphi : dyadicBlock k ψ (a.map inc) = phi e k (a.map inc) := by
    apply Matrix.ext
    intro i j
    rw [dyadicBlock_apply]
    rfl
  rw [hphi, theta_compatible]

private theorem maxElem_zero_left {α β : Type} {S : Alg α} {C : Alg β} (b : C.Elem) :
    maxElem (0 : S.Elem) b = 0 := by
  classical
  apply Subtype.ext
  apply op_ext_basis
  rintro ⟨p,i⟩ ⟨q,j⟩
  change blockDiag (fun r : Pairs S C => r.first 0 * r.second b)
    (pair_bounded (0 : S.Elem) b) (delta (p,i)) (q,j) = 0
  erw [blockDiag_coeff]
  simp [map_zero]

set_option maxHeartbeats 800000 in
private theorem stageMaxIntoLimit_compatible {ι : Type} {U D : Alg ι}
    (e : Embedding U) (hD : D.set ⊆ U.set) (k : ℕ)
    (t : (baseAlg D ⊗ₘ Qρ).Elem →⋆ₐ[ℂ] (baseAlg D ⊗ₘ Qρ).Elem)
    (ht : ∀ a b, t (maxElem a b) = maxElem (stageLeg e hD a) b)
    (x : (matrixAlg (2^k) (baseAlg D ⊗ₘ Qρ)).Elem) :
    stageMaxIntoLimit e hD (k+1) (stageBlock k t x) = stageMaxIntoLimit e hD k x := by
  let F := (matrix_max (2^k) (baseAlg D) Qρ).choose
  let G := (max_functor (stageIntoLimit e hD k) (StarAlgHom.id ℂ Qρ.Elem)).exists.choose
  let P := (stageMaxIntoLimit e hD (k+1)).comp ((stageBlock k t).comp F.toStarAlgHom)
  obtain ⟨g,hg,hu⟩ := max_functor (stageIntoLimit e hD k) (StarAlgHom.id ℂ Qρ.Elem)
  have hP (a : (matrixAlg (2^k) (baseAlg D)).Elem) (b : Qρ.Elem) :
      P (maxElem a b) = maxElem (stageIntoLimit e hD k a) b := by
    obtain ⟨a,rfl⟩ := (concreteMatrixIso (baseAlg D) (2^k)).surjective a
    change P (maxElem (concreteMatrixIso _ _ a) b) =
      maxElem (stageIntoLimit e hD k (concreteMatrixIso _ _ a)) b
    rw [concreteMatrixIso_apply]
    change stageMaxIntoLimit e hD (k+1) (stageBlock k t (F (maxElem (entryElem a) b))) =
      maxElem (stageIntoLimit e hD k (entryElem a)) b
    have hF := (matrix_max (2^k) (baseAlg D) Qρ).choose_spec a b
    let X : Matrix (Fin (2^k)) (Fin (2^k)) (baseAlg D ⊗ₘ Qρ).Elem :=
      fun i j => maxElem (a i j) b
    change F (maxElem (entryElem a) b) = entryElem X at hF
    erw [hF, stageBlock_entries k t X]
    let K (z : (baseAlg D).Elem) := maxElem z b
    have hdt : dyadicBlock k t X =
        fun i j => maxElem (dyadicBlock k (stageLeg e hD) a i j) b :=
      (dyadicBlock_map k (stageLeg e hD) t K (maxElem_zero_left b) (fun z => (ht z b).symm) a).symm
    have h₁ := stageMaxIntoLimit_entries e hD (k+1) (dyadicBlock k (stageLeg e hD) a) b
    have h₂ := stageBlock_entries k (stageLeg e hD) a
    have h₃ := stageIntoLimit_compatible e hD k (entryElem a)
    erw [hdt,h₁,← h₂,h₃]
  have hG (a : (matrixAlg (2^k) (baseAlg D)).Elem) (b : Qρ.Elem) :
      G (maxElem a b) = maxElem (stageIntoLimit e hD k a) b :=
    (max_functor (stageIntoLimit e hD k) (StarAlgHom.id ℂ Qρ.Elem)).exists.choose_spec a b
  have he : P = G := (hu P hP).trans (hu G hG).symm
  have hx := DFunLike.congr_fun he (F.symm x)
  change stageMaxIntoLimit e hD (k+1) (stageBlock k t (F (F.symm x))) = _ at hx
  rwa [F.apply_symm_apply] at hx

private def firstRow (k : ℕ) : Fin (2^k) := ⟨0,by positivity⟩

private def firstCorner {α : Type} {S : Alg α} (k : ℕ) (p : S.Elem) :
    (matrixAlg (2^k) S).Elem :=
  entryElem (Matrix.single (firstRow k) (firstRow k) p)

private theorem stageBlock_firstCorner {α : Type} {S : Alg α} (k : ℕ)
    (t : S.Elem →⋆ₐ[ℂ] S.Elem) (p : S.Elem) (hp : t p = 0) :
    stageBlock k t (firstCorner k p) = firstCorner (k+1) p := by
  change stageBlock k t (entryElem (Matrix.single (firstRow k) (firstRow k) p)) = _
  rw [stageBlock_entries, dyadicBlock_single k t hp]
  rfl

private theorem firstCorner_survives_stages {ι : Type} {U D : Alg ι}
    (e : Embedding U) (hD : D.set ⊆ U.set)
    (t : (baseAlg D ⊗ₘ Qρ).Elem →⋆ₐ[ℂ] (baseAlg D ⊗ₘ Qρ).Elem)
    (ht : ∀ a b, t (maxElem a b) = maxElem (stageLeg e hD a) b)
    (p : (baseAlg D ⊗ₘ Qρ).Elem) (hp : t p = 0) (k : ℕ) :
    stageMaxIntoLimit e hD k (firstCorner k p) =
      stageMaxIntoLimit e hD 0 (firstCorner 0 p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← stageBlock_firstCorner k t p hp, stageMaxIntoLimit_compatible e hD k t ht, ih]

private theorem firstCorner_stage_compression {ι : Type} {U D : Alg ι}
    (e : Embedding U) (hD : D.set ⊆ U.set)
    (p : (baseAlg D ⊗ₘ Qρ).Elem) (k : ℕ) (a : Stage D k) (b : Qρ.Elem) :
    let J := stageMaxIntoLimit e hD k
    let q := J (firstCorner k p)
    q * maxElem (stageIntoLimit e hD k (entryElem a)) b * q =
      J (firstCorner k (p * maxElem (a (firstRow k) (firstRow k)) b * p)) := by
  let J := stageMaxIntoLimit e hD k
  let P := Matrix.single (firstRow k) (firstRow k) p
  let X : Matrix (Fin (2^k)) (Fin (2^k)) (baseAlg D ⊗ₘ Qρ).Elem :=
    fun i j => maxElem (a i j) b
  change J (entryElem P) * maxElem (stageIntoLimit e hD k (entryElem a)) b *
    J (entryElem P) = _
  have hJ : J (entryElem X) = maxElem (stageIntoLimit e hD k (entryElem a)) b :=
    stageMaxIntoLimit_entries e hD k a b
  rw [← hJ, ← map_mul, ← map_mul]
  let F := concreteMatrixIso (baseAlg D ⊗ₘ Qρ) (2^k)
  have hF (m : Matrix (Fin (2^k)) (Fin (2^k)) (baseAlg D ⊗ₘ Qρ).Elem) :
      F m = entryElem m := concreteMatrixIso_apply _ _ m
  rw [← hF P, ← hF X, ← map_mul, ← map_mul, hF]
  dsimp only [P]
  rw [Matrix.single_mul_mul_single]
  rfl

private def oneByOne {A : Type*} [Semiring A] [StarRing A] [Algebra ℂ A] :
    A →⋆ₐ[ℂ] Matrix (Fin (2^0)) (Fin (2^0)) A where
  toFun a := fun _ _ => a
  map_one' := by
    apply Matrix.ext
    intro i j
    have h : i = j := @Subsingleton.elim (Fin 1) _ i j
    simp [Matrix.one_apply,h]
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' a b := by
    apply Matrix.ext
    intro i j
    change a*b = ∑ _ : Fin 1, a*b
    rw [Fin.sum_univ_one]
  commutes' c := by
    apply Matrix.ext
    intro i j
    have h : i = j := @Subsingleton.elim (Fin 1) _ i j
    simp [Matrix.algebraMap_matrix_apply,h]
  map_star' _ := rfl

private def stageZero {α : Type} (S : Alg α) : S.Elem →⋆ₐ[ℂ] (matrixAlg (2^0) S).Elem :=
  (concreteMatrixIso S (2^0)).toStarAlgHom.comp oneByOne

private theorem stageZero_apply {α : Type} (S : Alg α) (a : S.Elem) :
    stageZero S a = entryElem (fun _ _ => a) :=
  concreteMatrixIso_apply S _ _

private theorem stageZero_eq_firstCorner {α : Type} (S : Alg α) (a : S.Elem) :
    stageZero S a = firstCorner 0 a := by
  rw [stageZero_apply]
  congr 1
  apply Matrix.ext
  intro i j
  have hi : firstRow 0 = i := @Subsingleton.elim (Fin 1) _ (firstRow 0) i
  have hj : firstRow 0 = j := @Subsingleton.elim (Fin 1) _ (firstRow 0) j
  simp [Matrix.single_apply,hi,hj,hi.symm.trans hj]

private def initialIntoLimit {ι : Type} {U D : Alg ι} (e : Embedding U)
    (hD : D.set ⊆ U.set) : (baseAlg D).Elem →⋆ₐ[ℂ] (simpleLimit e D).Elem :=
  (stageIntoLimit e hD 0).comp (stageZero (baseAlg D))

private def initialMaxIntoLimit {ι : Type} {U D : Alg ι} (e : Embedding U)
    (hD : D.set ⊆ U.set) :
    (baseAlg D ⊗ₘ Qρ).Elem →⋆ₐ[ℂ] (simpleLimit e D ⊗ₘ Qρ).Elem :=
  (stageMaxIntoLimit e hD 0).comp (stageZero (baseAlg D ⊗ₘ Qρ))

private theorem initialMaxIntoLimit_pure {ι : Type} {U D : Alg ι} (e : Embedding U)
    (hD : D.set ⊆ U.set) (a : (baseAlg D).Elem) (b : Qρ.Elem) :
    initialMaxIntoLimit e hD (maxElem a b) = maxElem (initialIntoLimit e hD a) b := by
  change stageMaxIntoLimit e hD 0 (stageZero _ (maxElem a b)) =
    maxElem (stageIntoLimit e hD 0 (stageZero _ a)) b
  rw [stageZero_apply, stageZero_apply]
  exact stageMaxIntoLimit_entries e hD 0 (fun _ _ => a) b

private theorem representedStage_mono {ι : Type} {U : Alg ι}
    (e : Embedding U) {D : Alg ι} (hD : D.set ⊆ U.set) (k : ℕ) :
    (representedStage e hD k).set ⊆ (representedStage e hD (k+1)).set := by
  rw [representedStage_set, representedStage_set]
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨phi e k x, ?_, theta_compatible e k x⟩
  intro i j
  unfold phi
  split
  · split
    · exact hx _ _
    · exact (baseAlg D).alg.zero_mem
  · split
    · exact (baseAlg D).alg.zero_mem
    · exact psi_mem D _

private theorem representedLimit_gen {ι : Type} {U : Alg ι}
    (e : Embedding U) {D : Alg ι} (hD : D.set ⊆ U.set) :
    simpleLimit e D = cstarGen (⋃ k, (representedStage e hD k).set) := by
  unfold simpleLimit
  congr 1
  ext T
  simp only [representedStage_set, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨k,x,hx,hT⟩ <;> exact ⟨k,x,hx,hT.symm⟩

private theorem representedLimit_carrier {ι : Type} {U : Alg ι}
    (e : Embedding U) {D : Alg ι} (hD : D.set ⊆ U.set) :
    (simpleLimit e D).set = closure (⋃ k, (representedStage e hD k).set) := by
  let S (k : ℕ) := (representedStage e hD k).alg
  have hm : Monotone S := monotone_nat_of_le_succ (representedStage_mono e hD)
  have hU : (↑(⨆ k, S k) : Set (B (LimitIndex ι))) = ⋃ k, (representedStage e hD k).set :=
    StarSubalgebra.coe_iSup_of_directed hm.directed_le
  rw [representedLimit_gen e hD, ← hU]
  change closure ((StarAlgebra.adjoin ℂ (↑(⨆ k, S k) : Set (B (LimitIndex ι)))) :
    Set (B (LimitIndex ι))) = _
  rw [StarAlgebra.adjoin_eq]

private theorem representedStage_exact {ι : Type} [Countable ι] {U : Alg ι}
    (e : Embedding U) {D : Alg ι} (hD : D.set ⊆ U.set) (k : ℕ)
    (h : IsExact (baseAlg D)) : IsExact (representedStage e hD k) := by
  obtain ⟨φ,_⟩ := matrixAlg_iso (baseAlg D) (2^k)
  let ψ := StarAlgEquiv.ofInjective (representedStageHom e hD k) (representedStageHom_injective e hD k)
  have hIso : IsIso (representedStage e hD k) (matrixAlg (2^k) (baseAlg D)) :=
    ⟨ψ.symm.trans φ⟩
  exact (exact_iff_of_iso hIso).mpr (exact_matrix _ _ h)

private theorem representedStage_separable {ι : Type} {U : Alg ι}
    (e : Embedding U) {D : Alg ι} (hD : D.set ⊆ U.set) (k : ℕ)
    [TopologicalSpace.SeparableSpace (baseAlg D).Elem] :
    TopologicalSpace.IsSeparable (representedStage e hD k).set := by
  letI : PartialOrder (baseAlg D).Elem := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (baseAlg D).Elem := CStarAlgebra.spectralOrderedRing _
  let I := Fin (2^k)
  letI : TopologicalSpace.SeparableSpace (Matrix I I (baseAlg D).Elem) :=
    inferInstanceAs (TopologicalSpace.SeparableSpace (I → I → (baseAlg D).Elem))
  let F : Matrix I I (baseAlg D).Elem ≃ CStarMatrix I I (baseAlg D).Elem := CStarMatrix.ofMatrix
  letI : TopologicalSpace.SeparableSpace (CStarMatrix I I (baseAlg D).Elem) :=
    F.surjective.denseRange.separableSpace
      CStarMatrix.uniformEmbedding_ofMatrix.isUniformInducing.uniformContinuous.continuous
  exact TopologicalSpace.isSeparable_range (map_continuous (representedStageHom e hD k))

private theorem limit_sep_exact {ι : Type} [Countable ι] [Nonempty ι] {U : Alg ι}
    (e : Embedding U) {D : Alg ι} (hD : D.set ⊆ U.set)
    [TopologicalSpace.SeparableSpace (baseAlg D).Elem] (hbase : IsExact (baseAlg D)) :
    TopologicalSpace.SeparableSpace (simpleLimit e D).Elem ∧ IsExact (simpleLimit e D) := by
  let S (k : ℕ) := representedStage e hD k
  constructor
  · apply TopologicalSpace.IsSeparable.separableSpace
    change TopologicalSpace.IsSeparable (simpleLimit e D).set
    rw [representedLimit_carrier e hD]
    exact (TopologicalSpace.IsSeparable.iUnion
      (fun k => representedStage_separable e hD k)).closure
  · have hu := exact_union S (representedStage_mono e hD)
      (fun k => representedStage_exact e hD k hbase)
    rwa [representedLimit_gen e hD]

private theorem ideal_meets_stage {ι : Type} [Countable ι] [Nonempty ι] {U : Alg ι}
    (e : Embedding U) {D : Alg ι} (hD : D.set ⊆ U.set) (J : Set (B (LimitIndex ι)))
    (hJ : IsClosedIdealOf (simpleLimit e D).set J) (hne : J ≠ {0}) :
    ∃ (k : ℕ) (x : B (LimitIndex ι)), x ∈ (representedStage e hD k).set ∧ x ∈ J ∧ x ≠ 0 := by
  by_contra! h
  obtain ⟨y,hy,hy0⟩ : ∃ y ∈ J, y ≠ 0 := by
    by_contra! hz
    exact hne (Set.Subset.antisymm (fun x hx => Set.mem_singleton_iff.mpr (hz x hx))
      (Set.singleton_subset_iff.mpr hJ.2.2.1))
  have hyS := hJ.2.1 hy
  rw [representedLimit_carrier e hD] at hyS
  have hε : 0 < ‖y‖ / 3 := div_pos (norm_pos_iff.mpr hy0) (by norm_num)
  obtain ⟨x,hx,hd⟩ := Metric.mem_closure_iff.mp hyS (‖y‖ / 3) hε
  obtain ⟨k,hx⟩ := Set.mem_iUnion.mp hx
  have hdisj : (representedStage e hD k).set ∩ J = {0} := by
    apply Set.Subset.antisymm
    · rintro x ⟨hx,hxJ⟩
      exact Set.mem_singleton_iff.mpr (h k x hx hxJ)
    · apply Set.singleton_subset_iff.mpr
      exact ⟨(representedStage e hD k).alg.zero_mem, hJ.2.2.1⟩
  have hneg : -y ∈ J := (neg_one_smul ℂ y) ▸ hJ.2.2.2.2.1 (-1 : ℂ) y hy
  have hn := norm_le_norm_add_ideal (simpleLimit e D) (representedStage e hD k) J
    hJ (stage_le_limit e hD k) hdisj ⟨x,hx⟩ hneg
  change ‖x‖ ≤ ‖x + -y‖ at hn
  rw [← sub_eq_add_neg, norm_sub_rev] at hn
  have ht := norm_le_norm_add_norm_sub x y
  rw [norm_sub_rev x y] at ht
  rw [dist_eq_norm] at hd
  linarith

private theorem theta_mem_limit {ι : Type} {U : Alg ι} (e : Embedding U)
    (D : Alg ι) {k : ℕ} (x : Stage U k) (hx : ∀ i j, (x i j).val ∈ (baseAlg D).set) :
    theta e x ∈ (simpleLimit e D).set :=
  subset_closure (StarAlgebra.subset_adjoin ℂ _ ⟨k,x,hx,rfl⟩)

private theorem matrix_unit_entries {ι : Type} {U : Alg ι} (D : Alg ι)
    {k : ℕ} (i j : Fin (2^k)) :
    ∀ a b, ((Matrix.single i j (1 : (baseAlg U).Elem) : Stage U k) a b).val ∈ (baseAlg D).set := by
  intro a b
  by_cases h : a = i ∧ b = j
  · obtain ⟨rfl,rfl⟩ := h
    rw [Matrix.single_apply_same]
    exact (baseAlg D).alg.one_mem
  · rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun he => h ⟨he.1.symm,he.2.symm⟩)]
    exact (baseAlg D).alg.zero_mem

private theorem one_of_diagonal_unit {ι : Type} {U : Alg ι} (e : Embedding U)
    (D : Alg ι) {k : ℕ} (i : Fin (2^k)) (J : Set (B (LimitIndex ι)))
    (hJ : IsClosedIdealOf (simpleLimit e D).set J)
    (hi : theta e (Matrix.single i i (1 : (baseAlg U).Elem)) ∈ J) :
    (1 : B (LimitIndex ι)) ∈ J := by
  let f := (theta_embedding e k).choose
  have hf (x : Stage U k) : f x = theta e x := (theta_embedding e k).choose_spec.2 x
  let E (a b : Fin (2^k)) : Stage U k := Matrix.single a b 1
  have hEM (a b : Fin (2^k)) : f (E a b) ∈ (simpleLimit e D).set := by
    rw [hf]
    exact theta_mem_limit e D _ (matrix_unit_entries D a b)
  have hI : f (E i i) ∈ J := hf _ ▸ hi
  have hall (j : Fin (2^k)) : f (E j j) ∈ J := by
    have h₁ := (hJ.2.2.2.2.2 (f (E j i)) (hEM j i) (f (E i i)) hI).1
    have h₂ := (hJ.2.2.2.2.2 (f (E i j)) (hEM i j) _ h₁).2
    rw [← map_mul, ← map_mul] at h₂
    simpa only [E, Matrix.single_mul_single_same, one_mul] using h₂
  have hsum : (∑ j, f (E j j)) ∈ J := by
    apply Finset.sum_induction _ _ (fun a b hx hy => hJ.2.2.2.1 a hx b hy) hJ.2.2.1
    exact fun j _ => hall j
  rw [← map_sum] at hsum
  have he : ∑ j, E j j = 1 := by
    rw [← Matrix.diagonal_one]
    exact Matrix.sum_single_eq_diagonal _
  rwa [he, map_one] at hsum

private def diagonalSingle {A : Type*} [Semiring A] [StarRing A] [Algebra ℂ A]
    {n : ℕ} (i : Fin n) : A →⋆ₙₐ[ℂ] Matrix (Fin n) (Fin n) A where
  toFun := Matrix.single i i
  map_zero' := Matrix.single_zero _ _
  map_add' _ _ := Matrix.single_add _ _ _ _
  map_smul' c a := (Matrix.smul_single c i i a).symm
  map_mul' _ _ := (Matrix.single_mul_single_same _ _ _ _ _).symm
  map_star' _ := by simp [Matrix.star_eq_conjTranspose]

private def upperIndex (k : ℕ) (i : Fin (2^k)) : Fin (2^(k+1)) :=
  ⟨2^k + i.val, by rw [pow_succ, Nat.mul_two]; omega⟩

private theorem phi_upper {U : Alg ι} (e : Embedding U) (k : ℕ) (x : Stage U k)
    (i j : Fin (2^k)) :
    phi e k x (upperIndex k i) (upperIndex k j) = psi e (x i j) := by
  have hi : ¬ (upperIndex k i).val < 2^k := by change ¬ 2^k + i.val < 2^k; omega
  have hj : ¬ (upperIndex k j).val < 2^k := by change ¬ 2^k + j.val < 2^k; omega
  have hlow (a : Fin (2^k)) : lowIndex k (upperIndex k a).val = a := by
    apply Fin.ext
    change (2^k + a.val) % 2^k = a.val
    rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
  simp only [phi, ite_eq_right hi, ite_eq_right hj, hlow]

private theorem limit_simple {ι : Type} [Countable ι] [Nonempty ι] {U : Alg ι}
    (e : Embedding U) {D : Alg ι} (hD : D.set ⊆ U.set) : IsSimple (simpleLimit e D).set := by
  constructor
  · intro h
    have hone := (simpleLimit e D).alg.one_mem
    change (1 : B (LimitIndex ι)) ∈ (simpleLimit e D).set at hone
    rw [h, Set.mem_singleton_iff] at hone
    obtain ⟨i⟩ := ‹Nonempty ι›
    let v : LimitIndex ι := (0,((i,0),1))
    have h0 := congrArg (fun a : B (LimitIndex ι) => a (delta v) v) hone
    change delta v v = 0 at h0
    simpa [delta] using h0
  · intro J hJ
    by_cases hj : J = {0}
    · exact Or.inl hj
    right
    obtain ⟨k,z,hz,hzJ,hz0⟩ := ideal_meets_stage e hD J hJ hj
    rw [representedStage_set] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    have hx0 : x ≠ 0 := by
      intro h
      apply hz0
      rw [h, ← (theta_embedding e k).choose_spec.2, map_zero]
    obtain ⟨i,j,hij⟩ : ∃ i j, x i j ≠ 0 := by
      by_contra! h
      apply hx0
      exact Matrix.ext h
    let i' := upperIndex k i
    let j' := upperIndex k j
    let F := (theta_embedding e (k+1)).choose
    have hf (a : Stage U (k+1)) : F a = theta e a := (theta_embedding e (k+1)).choose_spec.2 a
    let A := baseAlg U
    let P (a b : Fin (2^(k+1))) : Stage U (k+1) := Matrix.single a b (1 : A.Elem)
    have hP (a b) : F (P a b) ∈ (simpleLimit e D).set := by
      rw [hf]
      exact theta_mem_limit e D _ (matrix_unit_entries D a b)
    have hφ : F (phi e k x) ∈ J := by rwa [hf, theta_compatible]
    let T : V.Elem →⋆ₙₐ[ℂ] B (LimitIndex ι) :=
      F.toNonUnitalStarAlgHom.comp
        ((diagonalSingle i').comp (psiLeg U).toNonUnitalStarAlgHom)
    have hT (v : V.Elem) : T v = F (Matrix.single i' i' (psiLeg U v)) := rfl
    have hTM (v : V.Elem) : T v ∈ (simpleLimit e D).set := by
      rw [hT, hf]
      apply theta_mem_limit
      intro a b
      by_cases h : i' = a ∧ i' = b
      · obtain ⟨rfl,rfl⟩ := h
        rw [Matrix.single_apply_same]
        exact psi_mem D v
      · rw [Matrix.single_apply_of_ne _ _ _ _ _ h]
        exact (baseAlg D).alg.zero_mem
    have hit : T (e.hom (x i j)) ∈ J := by
      have h₁ := (hJ.2.2.2.2.2 (F (P i' i')) (hP i' i') _ hφ).1
      have h₂ := (hJ.2.2.2.2.2 (F (P j' i')) (hP j' i') _ h₁).2
      rw [← map_mul, ← map_mul] at h₂
      rw [hT]
      change F (Matrix.single i' i' (psi e (x i j))) ∈ J
      have hb : phi e k x i' j' = psi e (x i j) := phi_upper e k x i j
      simpa only [P, Matrix.single_mul_mul_single, one_mul, mul_one, hb] using h₂
    let K : Set (B ℕ) := Subtype.val '' (T ⁻¹' J)
    have hK : IsClosedIdealOf V.set K := by
      refine ⟨V.closed.isClosedMap_subtype_val _ (hJ.1.preimage (map_continuous T)),
        fun _ ⟨v,_,hv⟩ => hv ▸ v.property, ?_, ?_, ?_, ?_⟩
      · exact ⟨0, by simpa only [Set.mem_preimage, map_zero] using hJ.2.2.1, rfl⟩
      · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
        have hh := hJ.2.2.2.1 (T a) ha (T b) hb
        exact ⟨a+b, by simpa only [Set.mem_preimage, map_add] using hh, rfl⟩
      · rintro c _ ⟨a,ha,rfl⟩
        have hh := hJ.2.2.2.2.1 c (T a) ha
        exact ⟨c • a, by simpa only [Set.mem_preimage, map_smul] using hh, rfl⟩
      · rintro b hb _ ⟨a,ha,rfl⟩
        let b' : V.Elem := ⟨b,hb⟩
        have hh := hJ.2.2.2.2.2 (T b') (hTM b') (T a) ha
        exact ⟨⟨b'*a, by simpa only [Set.mem_preimage, map_mul] using hh.1, rfl⟩,
          ⟨a*b', by simpa only [Set.mem_preimage, map_mul] using hh.2, rfl⟩⟩
    have hK0 : K ≠ {0} := by
      intro hk
      have hh : (e.hom (x i j)).val ∈ K := ⟨_,hit,rfl⟩
      rw [hk, Set.mem_singleton_iff] at hh
      apply hij
      apply e.faithful
      rw [map_zero]
      exact Subtype.ext hh
    have heq : K = V.set := (cuntz_simple.2 K hK).resolve_left hK0
    have h1 : T 1 ∈ J := by
      have hh : (1 : B ℕ) ∈ K := heq.symm ▸ V.alg.one_mem
      obtain ⟨v,hv,hv₁⟩ := hh
      have hv' : v = 1 := Subtype.ext hv₁
      exact hv' ▸ hv
    rw [hT, map_one, hf] at h1
    have hu := one_of_diagonal_unit e D i' J hJ h1
    exact Set.Subset.antisymm hJ.2.1 fun a ha => by
      simpa only [mul_one] using (hJ.2.2.2.2.2 a ha 1 hu).1

private theorem limit_properties_of_base {ι : Type} [Countable ι] [Nonempty ι]
    {U D : Alg ι} (e : Embedding U) (hD : D.set ⊆ U.set)
    [TopologicalSpace.SeparableSpace (baseAlg D).Elem] (hbase : IsExact (baseAlg D)) :
    SimpleExact (simpleLimit e D) := by
  obtain ⟨hs,he⟩ := limit_sep_exact e hD hbase
  exact ⟨hs, limit_simple e hD, he⟩

/-- Proposition 4.2(1), the simple exact inductive limit. -/
theorem simpleLimit_properties [Countable ι] [Nonempty ι] (U : Alg ι)
    [TopologicalSpace.SeparableSpace U.Elem] (hU : IsExact U) (e : Embedding U)
    (D : Alg ι) (hD : D.set ⊆ U.set) : SimpleExact (simpleLimit e D) := by
  have hS : TopologicalSpace.IsSeparable U.set := by
    have hR : Set.range (fun x : U.Elem => x.val) = U.set := by
      apply Set.ext
      intro x
      constructor
      · rintro ⟨a,rfl⟩
        exact a.property
      · intro ha
        exact ⟨⟨x,ha⟩,rfl⟩
    rw [← hR]
    exact TopologicalSpace.isSeparable_range continuous_subtype_val
  letI : TopologicalSpace.SeparableSpace D.Elem := (hS.mono hD).separableSpace
  letI := base_separable D
  exact limit_properties_of_base e hD (base_exact D (exact_subalgebra D U hD hU))

section LimitCorner

variable {U : Alg ι}

private theorem op_ext_coords {α : Type*} {T S : B α}
    (h : ∀ i j, T (delta i) j = S (delta i) j) : T = S := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num)
  intro i
  ext1
  change T (delta i) = S (delta i)
  exact lp.ext (funext (h i))

private theorem rightLeg_tensor {I K : Type*} (T : B K) :
    rightLeg I T = (1 : B I) ⊗ₒ T := by
  classical
  apply op_ext_coords
  rintro ⟨i,k⟩ ⟨j,l⟩
  change blockDiag (fun _ : I => T) _ (delta (i,k)) (j,l) = _
  erw [blockDiag_coeff, tensor_coeff]
  by_cases h : i = j
  · subst j
    simp [delta]
  · simp [delta, lp.single_apply, h, Ne.symm h]

private def rightLift (I K : Type*) : B K →⋆ₐ[ℂ] B (I × K) where
  toFun := rightLeg I
  map_one' := by
    classical
    apply op_ext_coords
    rintro ⟨i,k⟩ ⟨j,l⟩
    change blockDiag (fun _ : I => (1 : B K)) _ (delta (i,k)) (j,l) = delta (i,k) (j,l)
    erw [blockDiag_coeff]
    by_cases h : i = j
    · subst j
      simp [delta, lp.single_apply, Pi.single_apply, Prod.mk.injEq]
    · simp [delta, lp.single_apply, Pi.single_apply, Prod.mk.injEq, h, Ne.symm h]
  map_mul' a b := (blockDiag_mul _ _ _ _ _).symm
  map_star' a := (blockDiag_star _ _ _).symm
  map_zero' := by
    classical
    apply op_ext_coords
    rintro ⟨i,k⟩ ⟨j,l⟩
    change blockDiag (fun _ : I => (0 : B K)) _ (delta (i,k)) (j,l) = 0
    erw [blockDiag_coeff]
    simp
  map_add' a b := by
    classical
    apply op_ext_coords
    rintro ⟨i,k⟩ ⟨j,l⟩
    change blockDiag (fun _ : I => a+b) _ (delta (i,k)) (j,l) =
      blockDiag (fun _ : I => a) _ (delta (i,k)) (j,l) +
      blockDiag (fun _ : I => b) _ (delta (i,k)) (j,l)
    erw [blockDiag_coeff, blockDiag_coeff, blockDiag_coeff]
    by_cases h : i = j <;> simp [h, add_apply, lp.coeFn_add]
  commutes' c := by
    classical
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    apply op_ext_coords
    rintro ⟨i,k⟩ ⟨j,l⟩
    change blockDiag (fun _ : I => c • (1 : B K)) _ (delta (i,k)) (j,l) = _
    erw [blockDiag_coeff]
    by_cases h : i = j
    · subst j
      simp [smul_apply, lp.coeFn_smul, delta, lp.single_apply, Pi.single_apply, Prod.mk.injEq]
    · simp [h, Ne.symm h, smul_apply, lp.coeFn_smul, delta, lp.single_apply, Pi.single_apply,
        Prod.mk.injEq]

private theorem reindex_basis {α : Type*} (r : Equiv.Perm α) (a : α) :
    reindex r (delta a) = delta (r a) := by
  classical
  apply lp.ext
  funext b
  obtain ⟨b,rfl⟩ := r.surjective b
  rw [reindex_apply]
  by_cases h : b = a
  · subst b
    simp [delta]
  · simp [delta, lp.single_apply, h, r.injective.ne h]

private theorem rightLift_permutation {I K : Type*} (r : Equiv.Perm K) (T : B K)
    (h : ∀ k, T (delta k) = delta (r k)) :
    rightLeg I T = (reindex ((Equiv.refl I).prodCongr r)).toLinearIsometry.toContinuousLinearMap := by
  classical
  apply op_ext_coords
  rintro ⟨i,k⟩ ⟨j,l⟩
  change blockDiag (fun _ : I => T) _ (delta (i,k)) (j,l) =
    reindex ((Equiv.refl I).prodCongr r) (delta (i,k)) (j,l)
  erw [blockDiag_coeff, h, reindex_basis]
  by_cases he : i = j
  · subst j
    simp [delta, lp.single_apply, Pi.single_apply, Prod.mk.injEq]
  · simp [delta, lp.single_apply, Pi.single_apply, Prod.mk.injEq, he, Ne.symm he]

private theorem commute_cstarGen {α : Type*} {X : Set (B α)} {T : B α}
    (h : ∀ x ∈ X, Commute x T ∧ Commute x (star T)) {x : B α}
    (hx : x ∈ (cstarGen X).set) : Commute x T := by
  let S := StarSubalgebra.centralizer ℂ ({T} : Set (B α))
  have hc : IsClosed (S : Set (B α)) := Set.isClosed_centralizer _
  have hs : (cstarGen X).alg ≤ S := StarSubalgebra.topologicalClosure_minimal
    (StarAlgebra.adjoin_le fun z hz => (StarSubalgebra.mem_centralizer_iff _).mpr
      (by intro t ht; obtain rfl := Set.mem_singleton_iff.mp ht
          exact ⟨(h z hz).1.symm.eq, (h z hz).2.symm.eq⟩)) hc
  exact ((StarSubalgebra.mem_centralizer_iff _).mp (hs hx) T (Set.mem_singleton _)).1.symm

private theorem regular_commute (g h : Γ) :
    Commute (leftReg Γ g).val (rightReg Γ h).val := by
  show (leftReg Γ g).val * (rightReg Γ h).val = (rightReg Γ h).val * (leftReg Γ g).val
  apply op_ext_coords
  intro a b
  change ((leftReg Γ g).val ((rightReg Γ h).val (delta a))) b =
    ((rightReg Γ h).val ((leftReg Γ g).val (delta a))) b
  have hl (t : Γ) : (leftReg Γ g).val (delta t) = delta (g*t) :=
    (regular_exists true).choose_spec g t
  have hr (t : Γ) : (rightReg Γ h).val (delta t) = delta (t*h⁻¹) :=
    (regular_exists false).choose_spec h t
  rw [hr, hl, hl, hr, mul_assoc]

private theorem rightReg_star (g : Γ) :
    star (rightReg Γ g).val = (rightReg Γ g⁻¹).val := by
  rw [map_inv]
  rfl

private theorem baseCommute (D : Alg ι) (g : Γ) {x : B (BaseIndex ι)}
    (hx : x ∈ (baseAlg D).set) : Commute x (rightLeg (ι × ℕ) (rightReg Γ g).val) := by
  have h (g : Γ) {q : B Γ} (hq : q ∈ Q.set) : Commute q (rightReg Γ g).val := by
    apply commute_cstarGen _ hq
    rintro _ ⟨t,rfl⟩
    exact ⟨regular_commute t g, (rightReg_star g).symm ▸ regular_commute t g⁻¹⟩
  have hp (a : B (ι × ℕ)) (q : B Γ) (hq : q ∈ Q.set) (g : Γ) :
      Commute (a ⊗ₒ q) (rightLeg (ι × ℕ) (rightReg Γ g).val) := by
    rw [rightLeg_tensor]
    show (a ⊗ₒ q) * (1 ⊗ₒ (rightReg Γ g).val) =
      (1 ⊗ₒ (rightReg Γ g).val) * (a ⊗ₒ q)
    rw [tensor_mul, tensor_mul, mul_one, one_mul, (h g hq).eq]
  apply commute_cstarGen _ hx
  rintro _ ⟨a,_,q,hq,rfl⟩
  refine ⟨hp a q hq g, ?_⟩
  change Commute (a ⊗ₒ q) (star (rightLift _ _ (rightReg Γ g).val))
  rw [← map_star, rightReg_star]
  exact hp a q hq g⁻¹

private theorem theta_commute_rightReg (e : Embedding U) (k : ℕ) (x : Stage U k) (g : Γ) :
    Commute (theta e x) (rightLeg ℕ (rightLeg (ι × ℕ) (rightReg Γ g).val)) := by
  let r : Equiv.Perm Γ := Equiv.mulRight g⁻¹
  let R := (Equiv.refl (ι × ℕ)).prodCongr r
  let S := (Equiv.refl ℕ).prodCongr R
  have hR : rightLeg (ι × ℕ) (rightReg Γ g).val = (reindex R).toLinearIsometry.toContinuousLinearMap :=
    rightLift_permutation r _ ((regular_exists false).choose_spec g)
  have hS : rightLeg ℕ (rightLeg (ι × ℕ) (rightReg Γ g).val) =
      (reindex S).toLinearIsometry.toContinuousLinearMap :=
    rightLift_permutation R _ (fun a => hR ▸ reindex_basis R a)
  rw [hS]
  let T := (reindex S).toLinearIsometry.toContinuousLinearMap
  show theta e x * T = T * theta e x
  apply op_ext_coords
  rintro ⟨b,v⟩ p
  obtain ⟨⟨a,u⟩,rfl⟩ := S.surjective p
  change (theta e x (reindex S (delta (b,v)))) (a,R u) =
    reindex S (theta e x (delta (b,v))) (S (a,u))
  rw [reindex_basis, reindex_apply]
  let j := a+b
  have hj : j < 2^(k+j) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left j k))
  let i : Fin (2^(k+j)) := ⟨a, (Nat.le_add_right a b).trans_lt hj⟩
  let l : Fin (2^(k+j)) := ⟨b, (Nat.le_add_left b a).trans_lt hj⟩
  let q := stagesFrom e x j i l
  have hc := (baseCommute U g q.property).eq
  rw [hR] at hc
  have hh := congrArg (fun T : B (BaseIndex ι) => T (delta v) (R u)) hc
  change q.val (reindex R (delta v)) (R u) = reindex R (q.val (delta v)) (R u) at hh
  rw [reindex_basis, reindex_apply] at hh
  exact ((exists_theta e x).choose_spec j i l (R u) (R v)).trans
    (hh.trans ((exists_theta e x).choose_spec j i l u v).symm)

variable [Countable ι] [Nonempty ι]
/-- The right regular action on every Γ-coordinate commutes with the represented limit. -/
theorem limit_right_regular_pair (e : Embedding U) (D : Alg ι) (hD : D.set ⊆ U.set) :
    ∃ σ : Qρ.Elem →⋆ₐ[ℂ] B (LimitIndex ι),
      (∀ b, σ b = rightLeg ℕ (rightLeg (ι × ℕ) b.val)) ∧
      ∀ x : (simpleLimit e D).Elem, ∀ b, Commute x.val (σ b) := by
  let σ := (rightLift ℕ ((ι × ℕ) × Γ)).comp (rightLift (ι × ℕ) Γ)
  have hgen (g : Γ) (x : (simpleLimit e D).Elem) :
      Commute x.val (σ (rightReg Γ g).val) := by
    apply commute_cstarGen _ x.property
    rintro _ ⟨k,y,_,rfl⟩
    refine ⟨theta_commute_rightReg e k y g, ?_⟩
    rw [← map_star σ, rightReg_star]
    exact theta_commute_rightReg e k y g⁻¹
  let C := StarSubalgebra.centralizer ℂ (simpleLimit e D).set
  let P := C.comap σ
  have hclosed : IsClosed (P : Set (B Γ)) :=
    (Set.isClosed_centralizer _).preimage (map_continuous σ)
  have hsub : Qρ.alg ≤ P := StarSubalgebra.topologicalClosure_minimal
    (StarAlgebra.adjoin_le (by
      rintro _ ⟨g,rfl⟩
      change σ (rightReg Γ g).val ∈ C
      apply (StarSubalgebra.mem_centralizer_iff _).mpr
      intro z hz
      exact ⟨(hgen g ⟨z,hz⟩).eq, (hgen g ⟨star z,star_mem hz⟩).eq⟩)) hclosed
  refine ⟨σ.comp Qρ.alg.subtype, fun _ => rfl, fun x b => ?_⟩
  have hb : σ b.val ∈ C := hsub b.property
  exact ((StarSubalgebra.mem_centralizer_iff _).mp hb x.val x.property).1

private theorem stagesFirst_off_zero (e : Embedding U) (x : Stage U 0)
    (j : ℕ) (a b : Fin (2^(0+j))) (ha : a.val ≠ 0) (hb : b.val = 0) :
    stagesFrom e x j a b = 0 := by
  induction j with
  | zero =>
    have ha' : a.val < 1 := a.isLt
    have he : a.val = 0 := by omega
    exact False.elim (ha he)
  | succ j ih =>
    change phi e (0+j) (stagesFrom e x j) a b = 0
    have hB : b.val < 2^(0+j) := by rw [hb]; positivity
    by_cases hA : a.val < 2^(0+j)
    · simp only [phi, ite_eq_left hA, ite_eq_left hB]
      apply ih
      · change a.val % 2^(0+j) ≠ 0
        rwa [Nat.mod_eq_of_lt hA]
      · change b.val % 2^(0+j) = 0
        rw [hb, Nat.zero_mod]
    · simp only [phi, ite_eq_right hA, ite_eq_left hB]

private theorem thetaFirst_off_zero (e : Embedding U) (a : (baseAlg U).Elem)
    {i : ℕ} (hi : i ≠ 0) (u v : BaseIndex ι) :
    theta e (k := 0) (fun _ _ => a) (delta (0,v)) (i,u) = 0 := by
  let r : Fin (2^(0+i)) := ⟨i, Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left i 0))⟩
  let s : Fin (2^(0+i)) := ⟨0, by positivity⟩
  have h := (exists_theta e (k := 0) (fun _ _ => a)).choose_spec i r s u v
  have he : (stagesFrom e (k := 0) (fun _ _ => a) i) r s = 0 :=
    stagesFirst_off_zero e _ i r s hi rfl
  exact h.trans ((congrArg (fun z : (baseAlg U).Elem => z.val (delta v) u) he).trans
    (by simp))

private theorem thetaFirst_regular (e : Embedding U) (a : (baseAlg U).Elem)
    (g : Γ) (ha : a.val = (1 : B (ι × ℕ)) ⊗ₒ (leftReg Γ g).val)
    (i : ι × ℕ) (v : Γ) :
    theta e (k := 0) (fun _ _ => a) (delta (0,(i,v))) = delta (0,(i,g*v)) := by
  classical
  apply lp.ext
  funext q
  obtain ⟨k,j,w⟩ := q
  by_cases hk : k = 0
  · subst k
    let r : Fin (2^(0+0)) := ⟨0,by decide⟩
    have h := (exists_theta e (k := 0) (fun _ _ => a)).choose_spec 0 r r (j,w) (i,v)
    change theta e (k := 0) (fun _ _ => a) (delta (0,(i,v))) (0,(j,w)) =
      a.val (delta (i,v)) (j,w) at h
    rw [h,ha,tensor_coeff]
    have hl : (leftReg Γ g).val (delta v) = delta (g*v) :=
      (regular_exists true).choose_spec g v
    rw [hl]
    by_cases h₁ : j = i <;> by_cases h₂ : w = g*v <;>
      simp [delta, lp.single_apply, Pi.single_apply, Prod.mk.injEq, h₁,h₂]
  · rw [thetaFirst_off_zero e a hk]
    simp [delta, lp.single_apply, Pi.single_apply, Prod.mk.injEq, hk]

private theorem right_pair_on_basis (g : Γ) (n : ℕ) (i : ι × ℕ) (v : Γ) :
    rightLeg ℕ (rightLeg (ι × ℕ) (rightReg Γ g).val) (delta (n,(i,v))) =
      delta (n,(i,v*g⁻¹)) := by
  let r : Equiv.Perm Γ := Equiv.mulRight g⁻¹
  let R := (Equiv.refl (ι × ℕ)).prodCongr r
  let S := (Equiv.refl ℕ).prodCongr R
  have hR : rightLeg (ι × ℕ) (rightReg Γ g).val =
      (reindex R).toLinearIsometry.toContinuousLinearMap :=
    rightLift_permutation r _ ((regular_exists false).choose_spec g)
  have hS : rightLeg ℕ (rightLeg (ι × ℕ) (rightReg Γ g).val) =
      (reindex S).toLinearIsometry.toContinuousLinearMap :=
    rightLift_permutation R _ (fun q => hR ▸ reindex_basis R q)
  rw [hS]
  exact reindex_basis S _

set_option maxHeartbeats 350000 in
private theorem restrict_max_spatial {α β γ : Type} [Countable α] [Countable γ]
    {A A' : Alg α} {B : Alg β} {C : Alg γ} (hA : A.set ⊆ A'.set)
    (e : A'.Elem →⋆ₐ[ℂ] B.Elem)
    (f : (A' ⊗ₘ C).Elem →⋆ₐ[ℂ] (B ⊗ₘ C).Elem)
    (g : (A' ⊗ₛ C).Elem →⋆ₐ[ℂ] (B ⊗ₘ C).Elem)
    (hf : ∀ a b, f (maxElem a b) = maxElem (e a) b)
    (hg : ∀ x, f x = g (kappa A' C x)) :
    ∃ F : (A ⊗ₘ C).Elem →⋆ₐ[ℂ] (B ⊗ₘ C).Elem,
      (∀ a b, F (maxElem a b) = maxElem (e (StarSubalgebra.inclusion hA a)) b) ∧
      ∀ x, kappa A C x = 0 → F x = 0 := by
  let i : A.Elem →⋆ₐ[ℂ] A'.Elem := StarSubalgebra.inclusion hA
  let j : (A ⊗ₛ C).Elem →⋆ₐ[ℂ] (A' ⊗ₛ C).Elem :=
    StarSubalgebra.inclusion (spatial_mono hA (fun _ h => h))
  refine ⟨(g.comp j).comp (kappa A C), ?_, ?_⟩
  · intro a b
    have hκ : kappa A C (maxElem a b) = spElem a b :=
      (exists_kappa A C).choose_spec.2 a b
    have hκ' : kappa A' C (maxElem (i a) b) = spElem (i a) b :=
      (exists_kappa A' C).choose_spec.2 (i a) b
    change g (j (kappa A C (maxElem a b))) = maxElem (e (i a)) b
    calc
      g (j (kappa A C (maxElem a b))) = g (j (spElem a b)) :=
        congrArg (fun x : (A ⊗ₛ C).Elem => g (j x)) hκ
      _ = g (spElem (i a) b) :=
        congrArg (fun x : (A' ⊗ₛ C).Elem => g x) (Subtype.ext rfl)
      _ = g (kappa A' C (maxElem (i a) b)) :=
        congrArg (fun x : (A' ⊗ₛ C).Elem => g x) hκ'.symm
      _ = f (maxElem (i a) b) := (hg _).symm
      _ = _ := hf (i a) b
  · intro x hx
    change (g.comp j) (kappa A C x) = 0
    exact (congrArg (fun y : (A ⊗ₛ C).Elem => (g.comp j) y) hx).trans (map_zero (g.comp j))

set_option maxHeartbeats 350000 in
private theorem second_block_restrict {U : Alg ι} (e : Embedding U)
    (D : Alg ι) (hD : D.set ⊆ U.set) :
    ∃ f : (baseAlg D ⊗ₘ Qρ).Elem →⋆ₐ[ℂ] (V ⊗ₘ Qρ).Elem,
      (∀ a b, f (maxElem a b) =
        maxElem (e.hom (StarSubalgebra.inclusion
          (spatial_mono (spatial_mono hD (fun _ h => h)) (fun _ h => h)) a)) b) ∧
      ∀ x, kappa (baseAlg D) Qρ x = 0 → f x = 0 := by
  obtain ⟨f, hf, g, hg⟩ := second_block_factors U e
  exact restrict_max_spatial (spatial_mono (spatial_mono hD (fun _ h => h)) (fun _ h => h))
    e.hom f g hf hg

private theorem diagonal_limit_fixes (e : Embedding U) (D : Alg ι) (hD : D.set ⊆ U.set)
    (f : (baseAlg D).Elem →⋆ₐ[ℂ] (simpleLimit e D).Elem)
    (hf : ∀ (d : (baseAlg D).Elem) (x : (baseAlg U).Elem), d.val = x.val →
      (f d).val = theta e (k := 0) (fun _ _ => x))
    (j : (baseAlg D ⊗ₘ Qρ).Elem →⋆ₐ[ℂ] (simpleLimit e D ⊗ₘ Qρ).Elem)
    (hj : ∀ a b, j (maxElem a b) = maxElem (f a) b)
    (σ : Qρ.Elem →⋆ₐ[ℂ] B (LimitIndex ι))
    (hσ : ∀ b, σ b = rightLeg ℕ (rightLeg (ι × ℕ) b.val))
    (E : (simpleLimit e D ⊗ₘ Qρ).Elem →⋆ₐ[ℂ] B (LimitIndex ι))
    (hE : ∀ a b, E (maxElem a b) = a.val * σ b)
    (i : ι × ℕ) (g : Γ) :
    E (j (diagElem (D ⊗ₛ N) g)) (delta (0,(i,(1 : Γ)))) = delta (0,(i,1)) := by
  let a : (baseAlg D).Elem := spElem (1 : (D ⊗ₛ N).Elem) (uΓ g)
  have hA : (baseAlg D).set ⊆ (baseAlg U).set :=
    spatial_mono (spatial_mono hD (fun _ h => h)) (fun _ h => h)
  let x : (baseAlg U).Elem := ⟨a.val,hA a.property⟩
  change E (j (maxElem a (vΓ g))) (delta (0,(i,(1 : Γ)))) = _
  rw [hj,hE,mul_apply_eq_comp,hσ]
  change (f a).val (rightLeg ℕ (rightLeg (ι × ℕ) (rightReg Γ g).val)
    (delta (0,(i,(1 : Γ))))) = _
  rw [right_pair_on_basis,one_mul,hf a x rfl]
  rw [thetaFirst_regular e x g rfl]
  simp

set_option maxHeartbeats 300000 in
private theorem stage_corner_covers (e : Embedding U) {D : Alg ι} (hD : D.set ⊆ U.set)
    (p : (baseAlg D ⊗ₘ Qρ).Elem) (hpP : IsStarProjection p.val)
    (j : (baseAlg D ⊗ₘ Qρ).Elem →⋆ₐ[ℂ] (simpleLimit e D ⊗ₘ Qρ).Elem)
    (t : (baseAlg D ⊗ₘ Qρ).Elem →⋆ₐ[ℂ] (baseAlg D ⊗ₘ Qρ).Elem)
    (ht0 : t p = 0)
    (hJ : ∀ k c, t c = 0 → stageMaxIntoLimit e hD k (firstCorner k c) = j c)
    (hH : Function.Injective (cornerImageHom hpP j))
    (x : (simpleLimit e D ⊗ₘ Qρ).Elem) :
    (j p).val * x.val * (j p).val ∈ Set.range (cornerImageHom hpP j) := by
  let S := simpleLimit e D
  let M := baseAlg D ⊗ₘ Qρ
  let L := S ⊗ₘ Qρ
  let H := cornerImageHom hpP j
  let R := H.range.toSubmodule
  have hR : IsClosed (R : Set (B (MaxIndex S Qρ))) := by
    change IsClosed (Set.range H)
    exact (NonUnitalStarAlgHom.isometry H hH).isClosedEmbedding.isClosed_range
  let X : Set S.Elem := {a | ∃ k, a.val ∈ (representedStage e hD k).set}
  have hX : Dense X := by
    intro a
    rw [closure_subtype]
    have hval : Subtype.val '' X = ⋃ k, (representedStage e hD k).set := by
      apply Set.ext
      intro y
      constructor
      · rintro ⟨x,⟨k,hk⟩,rfl⟩
        exact Set.mem_iUnion.mpr ⟨k,hk⟩
      · intro hy
        obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hy
        exact ⟨⟨y,stage_le_limit e hD k hk⟩,⟨k,hk⟩,rfl⟩
    rw [hval,← representedLimit_carrier e hD]
    exact a.property
  have hspan (z : S.Elem) (hx : z ∈ X) (b : Qρ.Elem) :
      (j p).val * maxOp z b * (j p).val ∈ R := by
    obtain ⟨k,hk⟩ := hx
    change z.val ∈ Set.range (representedStageHom e hD k) at hk
    obtain ⟨a,ha⟩ := hk
    let A : Stage D k := CStarMatrix.ofMatrix.symm a
    have he : stageIntoLimit e hD k (entryElem A) = z := by
      apply Subtype.ext
      rw [stageIntoLimit_entries]
      rw [representedStageHom_apply] at ha
      exact ha
    let y := maxElem (A (firstRow k) (firstRow k)) b
    let c : M.Elem := p*y*p
    have hc0 : t c = 0 := by
      simp only [c,map_mul,ht0,zero_mul]
    have hcomp : j p * maxElem z b * j p = j c := by
      rw [← he, ← hJ k p ht0, ← hJ k c hc0]
      exact firstCorner_stage_compression e hD p k A b
    have hc : c.val ∈ (corner M.forget p.val).set :=
      subset_closure (NonUnitalStarAlgebra.subset_adjoin ℂ _ ⟨y.val,y.property,rfl⟩)
    change (j p).val * maxOp z b * (j p).val ∈ Set.range H
    exact ⟨⟨c.val,hc⟩, (congrArg (fun z : L.Elem => z.val) hcomp).symm⟩
  exact compressed_max_span S Qρ R hR (j p).val X hX hspan x

set_option maxHeartbeats 600000 in
private theorem initialIntoLimit_entries (e : Embedding U) {D : Alg ι} (hD : D.set ⊆ U.set)
    (a : (baseAlg D).Elem) :
    (initialIntoLimit e hD a).val =
      theta e (k := 0) (fun _ _ => ⟨a.val, base_mono hD a.property⟩) := by
  change (stageIntoLimit e hD 0 (stageZero (baseAlg D) a)).val = _
  rw [stageZero_apply]
  exact stageIntoLimit_entries e hD 0 (fun _ _ => a)

private theorem theta_const_eq (e : Embedding U) (a x : (baseAlg U).Elem)
    (hx : a.val = x.val) :
    theta e (k := 0) (fun _ _ => a) = theta e (k := 0) (fun _ _ => x) :=
  congrArg (fun b : (baseAlg U).Elem => theta e (k := 0) (fun _ _ => b)) (Subtype.ext hx)

set_option maxHeartbeats 600000 in
private theorem initialIntoLimit_spec (e : Embedding U) {D : Alg ι} (hD : D.set ⊆ U.set)
    (a : (baseAlg D).Elem) (x : (baseAlg U).Elem) (hx : a.val = x.val) :
    (initialIntoLimit e hD a).val = theta e (k := 0) (fun _ _ => x) := by
  exact (initialIntoLimit_entries e hD a).trans (theta_const_eq e ⟨a.val, base_mono hD a.property⟩ x hx)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 55000 in
private theorem initial_diagonal_fixes (e : Embedding U) {D : Alg ι} (hD : D.set ⊆ U.set)
    (σ : Qρ.Elem →⋆ₐ[ℂ] B (LimitIndex ι))
    (hσ : ∀ b, σ b = rightLeg ℕ (rightLeg (ι × ℕ) b.val))
    (E : (simpleLimit e D ⊗ₘ Qρ).Elem →⋆ₐ[ℂ] B (LimitIndex ι))
    (hE : ∀ a b, E (maxElem a b) = a.val * σ b) (i : ι) :
    E (initialMaxIntoLimit e hD (kazhdanElem (D ⊗ₛ N))) (delta (0,((i,0),(1 : Γ)))) =
      delta (0,((i,0),(1 : Γ))) := by
  let j := initialMaxIntoLimit e hD
  let f := initialIntoLimit e hD
  exact kazhdan_image_fixes (D ⊗ₛ N) (E.comp j) (delta (0,((i,0),(1 : Γ))))
    (diagonal_limit_fixes e D hD f (initialIntoLimit_spec e hD) j
      (initialMaxIntoLimit_pure e hD) σ hσ E hE (i,0))

set_option maxHeartbeats 420000 in
set_option synthInstance.maxHeartbeats 55000 in
private theorem initial_corner_model (e : Embedding U) {D : Alg ι} (hD : D.set ⊆ U.set) :
    ∃ E : (simpleLimit e D ⊗ₘ Qρ).Elem →⋆ₐ[ℂ] B (LimitIndex ι),
      (∀ a : (simpleLimit e D).Elem, E (maxElem a (1 : Qρ.Elem)) = a.val) ∧
      (∀ i : ι, E (initialMaxIntoLimit e hD (kazhdanElem (D ⊗ₛ N)))
        (delta (0,((i,0),(1 : Γ)))) = delta (0,((i,0),(1 : Γ)))) := by
  obtain ⟨σ, hσ, hcomm⟩ := limit_right_regular_pair e D hD
  obtain ⟨E, hE, _⟩ := max_universal (simpleLimit e D).alg.subtype σ hcomm
  refine ⟨E, fun a => ?_, initial_diagonal_fixes e hD σ hσ E hE⟩
  rw [hE, map_one, mul_one] <;> rfl

set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 55000 in
private theorem initial_corner_faithful (e : Embedding U) {D : Alg ι} (hD : D.set ⊆ U.set)
    (p : (baseAlg D ⊗ₘ Qρ).Elem)
    (hRange : (corner (baseAlg D ⊗ₘ Qρ).forget p.val).set = Set.range (baseCornerCoefficient D)) :
    ∀ x : (baseAlg D ⊗ₘ Qρ).Elem, x.val ∈ (corner (baseAlg D ⊗ₘ Qρ).forget p.val).set →
      initialMaxIntoLimit e hD x = 0 → x = 0 := by
  obtain ⟨E, hE, hfix⟩ := initial_corner_model e hD
  let f₀ (a : (baseAlg D).Elem) : (baseAlg U).Elem := ⟨a.val, base_mono hD a.property⟩
  exact base_corner_kernel_of_range e D (initialIntoLimit e hD) f₀ (fun _ => rfl)
    (initialIntoLimit_entries e hD) (initialMaxIntoLimit e hD)
    (fun a => initialMaxIntoLimit_pure e hD a 1) E hE hfix p hRange

set_option maxHeartbeats 300000 in
set_option synthInstance.maxHeartbeats 55000 in
private theorem second_stageLeg (e : Embedding U) {D : Alg ι} (hD : D.set ⊆ U.set) :
    ∃ t : (baseAlg D ⊗ₘ Qρ).Elem →⋆ₐ[ℂ] (baseAlg D ⊗ₘ Qρ).Elem,
      (∀ a b, t (maxElem a b) = maxElem (stageLeg e hD a) b) ∧
      ∀ x, kappa (baseAlg D) Qρ x = 0 → t x = 0 := by
  let B₀ := baseAlg D
  let M := B₀ ⊗ₘ Qρ
  obtain ⟨v,hv,hvzero⟩ := second_block_restrict e D hD
  obtain ⟨w,hw⟩ := (max_functor (psiLeg D) (StarAlgHom.id ℂ Qρ.Elem)).exists
  let t : M.Elem →⋆ₐ[ℂ] M.Elem := w.comp v
  have ht (a : B₀.Elem) (b : Qρ.Elem) : t (maxElem a b) = maxElem (stageLeg e hD a) b := by
    change w (v (maxElem a b)) = _
    rw [hv,hw] <;> rfl
  refine ⟨t, ht, fun x hx => ?_⟩
  change w (v x) = 0
  rw [hvzero x hx, map_zero]

set_option maxHeartbeats 620000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- Proposition 4.2(2), proof, the original corner survives under the map into the simple limit. -/
theorem corner_survives (e : Embedding U) (D : Alg ι) (hD : D.set ⊆ U.set) :
    let M := baseAlg D ⊗ₘ Qρ
    let L := simpleLimit e D ⊗ₘ Qρ
    ∃ (p : M.Elem) (f : (baseAlg D).Elem →⋆ₐ[ℂ] (simpleLimit e D).Elem)
      (j : M.Elem →⋆ₐ[ℂ] L.Elem), p.val = pTilde D ∧
      (∀ (d : (baseAlg D).Elem) (x : (baseAlg U).Elem), d.val = x.val →
        (f d).val = theta e (k := 0) (fun _ _ => x)) ∧
      (∀ a b, j (maxElem a b) = maxElem (f a) b) ∧
      {x : L.Elem | x.val ∈ (corner L.forget (j p).val).set} =
        j '' {x : M.Elem | x.val ∈ (corner M.forget p.val).set} ∧
      IsNIso (corner L.forget (j p).val) D.forget := by
  let B₀ := baseAlg D
  let S := simpleLimit e D
  let M := B₀ ⊗ₘ Qρ
  let L := S ⊗ₘ Qρ
  obtain ⟨p,hp,hP,_,hK,hRange,hIso⟩ := base_corner_with_range D
  let f : B₀.Elem →⋆ₐ[ℂ] S.Elem := initialIntoLimit e hD
  let j : M.Elem →⋆ₐ[ℂ] L.Elem := initialMaxIntoLimit e hD
  have hstage := initialIntoLimit_spec e hD
  have hj := initialMaxIntoLimit_pure e hD
  have hzero := initial_corner_faithful e hD p hRange
  have hpP : IsStarProjection p.val := ⟨congrArg Subtype.val hP.1,congrArg Subtype.val hP.2⟩
  have hH := cornerImageHom_injective hpP j hzero
  obtain ⟨t,ht,hkill⟩ := second_stageLeg e hD
  have ht0 := hkill p hK
  have hJ (k : ℕ) (c : M.Elem) (hc : t c = 0) :
      stageMaxIntoLimit e hD k (firstCorner k c) = j c := by
    rw [firstCorner_survives_stages e hD t ht c hc k]
    change _ = stageMaxIntoLimit e hD 0 (stageZero M c)
    rw [stageZero_eq_firstCorner]
  have hcover := stage_corner_covers e hD p hpP j t ht0 hJ hH
  obtain ⟨hset,hIso'⟩ := corner_transport hpP j hzero hcover
  obtain ⟨hIso'⟩ := hIso'
  obtain ⟨hIso⟩ := hIso
  exact ⟨p,f,j,hp,hstage,hj,hset,⟨hIso'.trans hIso⟩⟩

private theorem nonzero_of_niso_unital {α β : Type} [Nonempty β] (C : NAlg α) (D : Alg β)
    (hIso : IsNIso C D.forget) : ∃ x : C.Elem, x.val ≠ 0 := by
  letI : SMul ℂ C.Elem := C.alg.instModule.toSMul
  letI : SMul ℂ D.forget.Elem := D.forget.alg.instModule.toSMul
  by_contra! hz
  obtain ⟨E⟩ := hIso
  let d : D.forget.Elem := ⟨1,D.alg.one_mem⟩
  let d₀ : D.forget.Elem := ⟨0,D.alg.zero_mem⟩
  have h : E.symm d = E.symm d₀ := Subtype.ext ((hz (E.symm d)).trans (hz (E.symm d₀)).symm)
  have hd : d = d₀ := E.symm.injective h
  obtain ⟨i⟩ := ‹Nonempty β›
  have hc := congrArg (fun x : D.forget.Elem => x.val (delta i) i) hd
  change delta i i = 0 at hc
  classical
  simpa [delta] using hc

private theorem corner_projection_ne_zero {α β : Type} [Nonempty β]
    (L : Alg α) (D : Alg β) (p : L.Elem) (hP : IsStarProjection p.val)
    (hIso : IsNIso (corner L.forget p.val) D.forget) : p.val ≠ 0 := by
  intro hz
  obtain ⟨x, hx⟩ := nonzero_of_niso_unital (corner L.forget p.val) D hIso
  have hm := ((mem_projection_corner L.forget hP p.property).mp x.property).2.1
  have he := congrArg (fun q : B α => q * x.val) hz
  have h0 : x.val = 0 := hm.symm.trans (he.trans (zero_mul x.val))
  exact hx h0

private theorem prescribed_corner_invariant (e : Embedding U)
    (D : Alg ι) (hD : D.set ⊆ U.set) : PInvariant (simpleLimit e D) D.forget := by
  obtain ⟨p, f, j, hp, _, _, _, hIso⟩ := corner_survives e D hD
  obtain ⟨p₀, hp₀, hproj, _, _, _⟩ := base_corner D
  have he : p = p₀ := Subtype.ext (hp.trans hp₀.symm)
  have hproj' : IsStarProjection (j p).val := by
    have h : IsStarProjection p := he.symm ▸ hproj
    have h₁ : j p * j p = j p := (map_mul j p p).symm.trans (congrArg j h.1)
    have h₂ : star (j p) = j p := (map_star j p).symm.trans (congrArg j h.2)
    exact ⟨congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩
  have hnon := corner_projection_ne_zero (simpleLimit e D ⊗ₘ Qρ) D (j p) hproj' hIso
  exact ⟨⟨j p,hproj',hnon⟩,hIso⟩

end LimitCorner

/-- Proposition 4.2(2), the prescribed corner occurs in the invariant. -/
theorem simpleLimit_corner [Countable ι] [Nonempty ι] (U : Alg ι)
    [TopologicalSpace.SeparableSpace U.Elem] (hU : IsExact U) (e : Embedding U)
    (D : Alg ι) (hD : D.set ⊆ U.set) : PInvariant (simpleLimit e D) D.forget :=
  prescribed_corner_invariant e D hD

section LimitDistance

variable {ι κ : Type}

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

open Classical in
private theorem delta_as_single (i : ι) :
    delta i = lp.single (E := fun _ : ι => ℂ) 2 i 1 := by
  classical
  unfold delta
  rfl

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
      rw [delta_as_single, ← lp.single_smul (E := fun _ : ι × κ => ℂ) 2 p (x p) 1,
        smul_eq_mul, mul_one]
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

private theorem amp_norm_entryOp {α : Type} {n : ℕ}
    (a : Matrix (Fin n) (Fin n) (B α)) : ‖amp n a‖ = ‖entryOp a‖ := by
  let e := (columnsEquiv α n).symm.conjStarAlgEquiv
  have he : e (amp n a) = entryOp a :=
    entryRepresentation_apply (CStarMatrix.ofMatrix a)
  rw [← he]
  exact (StarAlgEquiv.norm_map e _).symm

private theorem reindex_delta_coord {α β : Type*} (e : α ≃ β) (i : α) :
    reindex e (delta i) = delta (e i) := by
  classical
  apply lp.ext
  funext j
  obtain ⟨j,rfl⟩ := e.surjective j
  rw [reindex_apply]
  by_cases h : j = i
  · subst j
    simp [delta]
  · simp [delta,lp.single_apply,h,e.injective.ne h]

private theorem conjugate_coeff {α β : Type*} (e : α ≃ β) (T : B α) (i j : α) :
    conjEquiv e T (delta (e j)) (e i) = T (delta j) i := by
  change reindex e (T ((reindex e).symm (delta (e j)))) (e i) = _
  rw [← reindex_delta_coord e j, (reindex e).symm_apply_apply, reindex_apply]

private noncomputable def finiteCoords {κ : Type} (F : Finset κ) : Fin (Fintype.card ↥F) ≃ ↥F :=
  (Fintype.equivFin ↥F).symm

private def coeffMatrix {α β : Type} {m : ℕ}
    (a : Fin m → B α) (b : Fin m → B β) (F : Finset β) :
    Matrix (Fin (Fintype.card ↥F)) (Fin (Fintype.card ↥F)) (B α) :=
  fun i j => ∑ l, (b l (delta (finiteCoords F j).val) (finiteCoords F i).val) • a l

private theorem compress_coeffMatrix {α β : Type} {m : ℕ}
    (a : Fin m → B α) (b : Fin m → B β) (F : Finset β) :
    ‖compress (∑ l, a l ⊗ₒ b l) F‖ = ‖entryOp (coeffMatrix a b F)‖ := by
  let E := ((finiteCoords F).prodCongr (Equiv.refl α)).trans (Equiv.prodComm ↥F α)
  have h : compress (∑ l, a l ⊗ₒ b l) F = conjEquiv E (entryOp (coeffMatrix a b F)) := by
    apply op_ext_basis
    intro x y
    obtain ⟨⟨j,v⟩,rfl⟩ := E.surjective x
    obtain ⟨⟨i,u⟩,rfl⟩ := E.surjective y
    rw [conjugate_coeff]
    let A := coeffMatrix a b F
    have hA : entryOp A (delta (j,v)) (i,u) = A i j (delta v) u :=
      (exists_entryOp A).choose_spec i j u v
    erw [hA]
    change restrictCoords (sectionIndex α F)
      ((∑ l, a l ⊗ₒ b l) (extendCoords (sectionIndex α F) (delta (v,finiteCoords F j))))
      (u,finiteCoords F i) = _
    rw [extendCoords_delta, restrictCoords_apply]
    change (∑ l, a l ⊗ₒ b l) (delta (v,(finiteCoords F j).val))
      (u,(finiteCoords F i).val) = A i j (delta v) u
    simp only [A,coeffMatrix,sum_apply,lp.coeFn_sum,Finset.sum_apply,tensor_coeff,
      smul_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [h,conj_norm]

private theorem cb_tensor_sum_le {α β γ : Type} {S : Alg α} {m : ℕ}
    (T : S.Elem →ₗ[ℂ] B γ) {η : ℝ} (hη : 0 ≤ η)
    (h : CBBound (X := S.set) T η) (a : Fin m → S.Elem) (b : Fin m → B β) :
    ‖∑ l, T (a l) ⊗ₒ b l‖ ≤ η * ‖∑ l, (a l).val ⊗ₒ b l‖ := by
  apply norm_le_of_compress _ (mul_nonneg hη (norm_nonneg _))
  intro F
  let X : Matrix (Fin (Fintype.card ↥F)) (Fin (Fintype.card ↥F)) S.Elem :=
    fun i j => ∑ l, (b l (delta (finiteCoords F j).val) (finiteCoords F i).val) • a l
  have hX : (fun i j => (X i j).val) = coeffMatrix (fun l => (a l).val) b F := by
    funext i j
    change (S.alg.subtype (X i j)) = _
    simp only [X,coeffMatrix,map_sum,map_smul] <;> rfl
  have hT : (fun i j => T (X i j)) = coeffMatrix (fun l => T (a l)) b F := by
    funext i j
    simp only [X,coeffMatrix,map_sum,map_smul]
  let Y := coeffMatrix (fun l => T (a l)) b F
  let Z := coeffMatrix (fun l => (a l).val) b F
  have hF : ‖amp _ Y‖ ≤ η * ‖amp _ Z‖ := by
    simpa only [hT,hX] using h.2 (Fintype.card ↥F) X
  rw [amp_norm_entryOp Y, amp_norm_entryOp Z] at hF
  calc
    _ = ‖entryOp (coeffMatrix (fun l => T (a l)) b F)‖ := compress_coeffMatrix _ _ _
    _ ≤ η * ‖entryOp (coeffMatrix (fun l => (a l).val) b F)‖ := hF
    _ = η * ‖compress (∑ l, (a l).val ⊗ₒ b l) F‖ := by rw [compress_coeffMatrix]
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_compress_le _ _) hη

private def tensorMatrixUnit {n : ℕ} (i j : Fin n) : B (Fin n) :=
  InnerProductSpace.rankOne ℂ (delta i) (delta j)

private theorem tensorMatrixUnit_coeff {n : ℕ} (i j k l : Fin n) :
    tensorMatrixUnit i j (delta k) l =
      (if i = l then if j = k then 1 else 0 else 0 : ℂ) := by
  classical
  have h : inner ℂ (delta j) (delta k) = delta k j := by
    simp [delta,lp.inner_single_left]
  change ((inner ℂ (delta j) (delta k)) • delta i : L2 (Fin n)) l = _
  rw [h]
  change delta k j * delta i l = _
  by_cases hi : i = l <;> by_cases hj : j = k <;>
    simp [delta,lp.single_apply,Pi.single_apply,hi,hj,eq_comm]

private theorem entry_tensor_sums {α β : Type} {n m : ℕ}
    (a : Fin n → Fin n → Fin m → B α) (b : Fin n → Fin n → Fin m → B β) :
    entryOp (fun i j => ∑ l, a i j l ⊗ₒ b i j l) =
      ∑ i, ∑ j, ∑ l, tensorMatrixUnit i j ⊗ₒ (a i j l ⊗ₒ b i j l) := by
  classical
  apply op_ext_basis
  rintro ⟨j,v⟩ ⟨i,u⟩
  have h := (exists_entryOp (fun i j => ∑ l, a i j l ⊗ₒ b i j l)).choose_spec i j u v
  erw [h]
  simp only [sum_apply,lp.coeFn_sum,Finset.sum_apply,tensor_coeff,tensorMatrixUnit_coeff]
  simp [ite_mul,Finset.sum_ite_eq,Finset.sum_ite_irrel,eq_comm]

private def ancillarySwap (I α β : Type) : I × (α × β) ≃ α × (I × β) where
  toFun p := (p.2.1,(p.1,p.2.2))
  invFun p := (p.2.1,(p.1,p.2.2))
  left_inv p := by rcases p with ⟨i,a,b⟩; rfl
  right_inv p := by rcases p with ⟨a,i,b⟩; rfl

private theorem ancillarySwap_tensor {I α β : Type} (e : B I) (a : B α) (b : B β) :
    conjEquiv (ancillarySwap I α β) (e ⊗ₒ (a ⊗ₒ b)) =
      a ⊗ₒ (e ⊗ₒ b) := by
  apply op_ext_basis
  intro j i
  obtain ⟨⟨j,v,t⟩,rfl⟩ := (ancillarySwap I α β).surjective j
  obtain ⟨⟨i,u,s⟩,rfl⟩ := (ancillarySwap I α β).surjective i
  rw [conjugate_coeff]
  change (e ⊗ₒ (a ⊗ₒ b)) (delta (j,(v,t))) (i,(u,s)) =
    (a ⊗ₒ (e ⊗ₒ b)) (delta (v,(j,t))) (u,(i,s))
  simp only [tensor_coeff]
  ring

private theorem cb_matrix_tensor_sums {α β γ : Type} {S : Alg α} {n m : ℕ}
    (T : S.Elem →ₗ[ℂ] B γ) {η : ℝ} (hη : 0 ≤ η)
    (hT : CBBound (X := S.set) T η)
    (a : Fin n → Fin n → Fin m → S.Elem) (b : Fin n → Fin n → Fin m → B β) :
    ‖entryOp (fun i j => ∑ l, T (a i j l) ⊗ₒ b i j l)‖ ≤
      η * ‖entryOp (fun i j => ∑ l, (a i j l).val ⊗ₒ b i j l)‖ := by
  let I := Fin n × Fin n × Fin m
  let N := Fintype.card I
  let r : Fin N ≃ I := (Fintype.equivFin I).symm
  let A (l : Fin N) := a (r l).1 (r l).2.1 (r l).2.2
  let W (l : Fin N) := tensorMatrixUnit (r l).1 (r l).2.1 ⊗ₒ b (r l).1 (r l).2.1 (r l).2.2
  have hNorm {μ : Type} (P : S.Elem → B μ) :
      ‖entryOp (fun i j => ∑ l, P (a i j l) ⊗ₒ b i j l)‖ =
        ‖∑ l, P (A l) ⊗ₒ W l‖ := by
    let E := ancillarySwap (Fin n) μ β
    rw [← conj_norm E (entryOp (fun i j => ∑ l, P (a i j l) ⊗ₒ b i j l))]
    rw [entry_tensor_sums]
    simp only [E, map_sum, ancillarySwap_tensor]
    congr 1
    let G (q : I) : B (μ × (Fin n × β)) :=
      P (a q.1 q.2.1 q.2.2) ⊗ₒ (tensorMatrixUnit q.1 q.2.1 ⊗ₒ b q.1 q.2.1 q.2.2)
    change (∑ i, ∑ j, ∑ l, G (i,j,l)) = ∑ l, G (r l)
    have hProd : (∑ q : I, G q) = ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin m, G (i,j,l) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => Fintype.sum_prod_type (fun q : Fin n × Fin m => G (i,q))
    exact hProd.symm.trans ((Fintype.sum_equiv r _ _ fun _ => rfl).symm)
  rw [hNorm T,hNorm (fun a : S.Elem => a.val)]
  exact cb_tensor_sum_le T hη hT A W

private def rightTensorCLM {α β : Type} (b : B β) : B α →L[ℂ] B (α × β) :=
  ({ toFun := fun a => a ⊗ₒ b
     map_add' := by
       intro a a'
       apply op_ext_basis
       rintro ⟨j,v⟩ ⟨i,u⟩
       simp only [tensor_coeff,add_apply,lp.coeFn_add,Pi.add_apply,add_mul]
     map_smul' := by
       intro z a
       apply op_ext_basis
       rintro ⟨j,v⟩ ⟨i,u⟩
       simp only [tensor_coeff,smul_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_assoc,RingHom.id_apply] } :
      B α →ₗ[ℂ] B (α × β)).mkContinuous ‖b‖ fun a => by
        change ‖a ⊗ₒ b‖ ≤ ‖b‖ * ‖a‖
        rw [tensor_norm,mul_comm]

private def tripleGenerators {α β γ : Type} (A : Alg α) (B' : Alg β) (C : Alg γ) :
    Set (B ((α × β) × γ)) :=
  {x | ∃ a ∈ A.set, ∃ b ∈ B'.set, ∃ c ∈ C.set, x = (a ⊗ₒ b) ⊗ₒ c}

private theorem spatial_triple_dense {α β γ : Type} (A : Alg α) (B' : Alg β) (C : Alg γ) :
    ((A ⊗ₛ B') ⊗ₛ C).set =
      closure (Submodule.span ℂ (tripleGenerators A B' C) : Set (B ((α × β) × γ))) := by
  let Z := tripleGenerators A B' C
  let R := (Submodule.span ℂ Z).topologicalClosure
  have hc : IsClosed (R : Set (B ((α × β) × γ))) := Submodule.isClosed_topologicalClosure _
  have htensor (y : B (α × β)) (hy : y ∈ (A ⊗ₛ B').set)
      (c : B γ) (hC : c ∈ C.set) : y ⊗ₒ c ∈ R := by
    let f : B (α × β) →L[ℂ] B ((α × β) × γ) := rightTensorCLM c
    change f y ∈ R
    have hclosed : IsClosed (↑(R.comap f.toLinearMap) : Set (B (α × β))) :=
      hc.preimage f.continuous
    have hle : Submodule.span ℂ (tensors A.set B'.set) ≤ R.comap f.toLinearMap := by
      apply Submodule.span_le.mpr
      intro z hz
      obtain ⟨a,ha,b,hb,rfl⟩ := hz
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨a,ha,b,hb,c,hC,rfl⟩)
    rw [spatial_dense] at hy
    exact closure_minimal hle hclosed hy
  apply Set.Subset.antisymm
  · rw [spatial_dense]
    apply closure_minimal _ hc
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact htensor a ha b hb
  · apply closure_minimal _ (((A ⊗ₛ B') ⊗ₛ C).closed)
    change Submodule.span ℂ Z ≤ ((A ⊗ₛ B') ⊗ₛ C).alg.toSubalgebra.toSubmodule
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,b,hb,c,hc,rfl⟩
    exact spatial_generator (spElem (⟨a,ha⟩ : A.Elem) (⟨b,hb⟩ : B'.Elem)) (⟨c,hc⟩ : C.Elem)

private def mapMatrixEquiv {A B' : Type*} [Semiring A] [StarRing A] [Algebra ℂ A]
    [Semiring B'] [StarRing B'] [Algebra ℂ B'] (n : ℕ) (e : A ≃⋆ₐ[ℂ] B') :
    Matrix (Fin n) (Fin n) A ≃⋆ₐ[ℂ] Matrix (Fin n) (Fin n) B' := by
  apply StarAlgEquiv.ofBijective (mapMatrix n e.toStarAlgHom)
  constructor
  · intro x y he
    apply Matrix.ext
    intro i j
    apply e.injective
    exact congrArg (fun z : Matrix (Fin n) (Fin n) B' => z i j) he
  · intro y
    refine ⟨y.map e.symm, ?_⟩
    apply Matrix.ext
    intro i j
    exact e.apply_symm_apply (y i j)

private def flattenMatrices {A : Type*} [Semiring A] [StarRing A] [Algebra ℂ A]
    (n m : ℕ) :
    Matrix (Fin n) (Fin n) (Matrix (Fin m) (Fin m) A) ≃⋆ₐ[ℂ]
      Matrix (Fin (n*m)) (Fin (n*m)) A := by
  let e : Fin n × Fin m ≃ Fin (n*m) := finProdFinEquiv
  let F := StarAlgEquiv.ofAlgEquiv (Matrix.compAlgEquiv (Fin n) (Fin m) A ℂ) (by
    intro a
    apply Matrix.ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    rfl)
  let G := StarAlgEquiv.ofAlgEquiv (Matrix.reindexAlgEquiv ℂ A e) (by
    intro a
    apply Matrix.ext
    intro i j
    rfl)
  exact F.trans G

private theorem flattenMatrices_apply {A : Type*} [Semiring A] [StarRing A] [Algebra ℂ A]
    (n m : ℕ) (x : Matrix (Fin n) (Fin n) (Matrix (Fin m) (Fin m) A))
    (i j : Fin n × Fin m) :
    flattenMatrices n m x (finProdFinEquiv i) (finProdFinEquiv j) = x i.1 j.1 i.2 j.2 := by
  change Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.comp (Fin n) (Fin n) (Fin m) (Fin m) A x)
    (finProdFinEquiv i) (finProdFinEquiv j) = _
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

private def flattenCStar {A : Type*} [Semiring A] [StarRing A] [Algebra ℂ A]
    (n m : ℕ) :
    CStarMatrix (Fin n) (Fin n) (CStarMatrix (Fin m) (Fin m) A) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (n*m)) (Fin (n*m)) A :=
  CStarMatrix.ofMatrixStarAlgEquiv.symm.trans
    ((mapMatrixEquiv n CStarMatrix.ofMatrixStarAlgEquiv.symm).trans
      ((flattenMatrices n m).trans CStarMatrix.ofMatrixStarAlgEquiv))

private theorem flattenCStar_apply {A : Type*} [Semiring A] [StarRing A] [Algebra ℂ A]
    (n m : ℕ) (x : Matrix (Fin n) (Fin n) (Matrix (Fin m) (Fin m) A)) :
    flattenCStar n m (CStarMatrix.ofMatrix (x.map CStarMatrix.ofMatrix)) =
      CStarMatrix.ofMatrix (flattenMatrices n m x) := by
  apply CStarMatrix.ext
  intro i j
  obtain ⟨i,rfl⟩ := (finProdFinEquiv (m := n) (n := m)).surjective i
  obtain ⟨j,rfl⟩ := (finProdFinEquiv (m := n) (n := m)).surjective j
  change flattenMatrices n m
      ((x.map CStarMatrix.ofMatrix).map CStarMatrix.ofMatrix.symm)
      (finProdFinEquiv i) (finProdFinEquiv j) =
    flattenMatrices n m x (finProdFinEquiv i) (finProdFinEquiv j)
  rw [flattenMatrices_apply,flattenMatrices_apply]
  rfl

private theorem cstar_entry_norm {α : Type} {n : ℕ} (a : CStarMatrix (Fin n) (Fin n) (B α)) :
    ‖a‖ = ‖entryOp (CStarMatrix.ofMatrix.symm a)‖ := by
  letI : PartialOrder (B α) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (B α) := CStarAlgebra.spectralOrderedRing _
  let f := entryRepresentation α n
  have he : f a = entryOp (CStarMatrix.ofMatrix.symm a) := entryRepresentation_apply a
  rw [← he]
  exact ((NonUnitalStarAlgHom.isometry f (entryRepresentation_injective α n)).norm_map_of_map_zero
    (map_zero f) a).symm

private theorem amp_theta_flat_norm {ι : Type} {U : Alg ι} (e : Embedding U) (n k : ℕ)
    (x : Matrix (Fin n) (Fin n) (Stage U k)) :
    ‖amp n (fun i j => theta e (x i j))‖ =
      ‖entryOp (fun i j => ((flattenMatrices n (2^k) x) i j).val)‖ := by
  letI : PartialOrder (baseAlg U).Elem := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (baseAlg U).Elem := CStarAlgebra.spectralOrderedRing _
  letI : PartialOrder (B (LimitIndex ι)) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (B (LimitIndex ι)) := CStarAlgebra.spectralOrderedRing _
  letI : PartialOrder (B (BaseIndex ι)) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (B (BaseIndex ι)) := CStarAlgebra.spectralOrderedRing _
  obtain ⟨f,hf,h⟩ := theta_embedding e k
  let F := f.comp CStarMatrix.ofMatrixStarAlgEquiv.symm.toStarAlgHom
  have hF : Function.Injective F := hf.comp CStarMatrix.ofMatrixStarAlgEquiv.symm.injective
  let X := CStarMatrix.ofMatrix (x.map CStarMatrix.ofMatrix)
  let T := CStarMatrix.mapₙₐ (n := Fin n) F.toNonUnitalStarAlgHom
  have hT : Function.Injective T := by
    intro a b he
    apply CStarMatrix.ext
    intro i j
    apply hF
    exact congrArg (fun z : CStarMatrix (Fin n) (Fin n) (B (LimitIndex ι)) => z i j) he
  have hFX : CStarMatrix.ofMatrix.symm (T X) = fun i j => theta e (x i j) := by
    apply Matrix.ext
    intro i j
    exact h (x i j)
  let G := flattenCStar (A := (baseAlg U).Elem) n (2^k)
  let H := CStarMatrix.mapₙₐ (n := Fin (n*2^k)) (baseAlg U).alg.subtype.toNonUnitalStarAlgHom
  have hH : Function.Injective H := by
    intro a b he
    apply CStarMatrix.ext
    intro i j
    exact Subtype.ext (congrArg (fun z : CStarMatrix (Fin (n*2^k)) (Fin (n*2^k))
      (B (BaseIndex ι)) => z i j) he)
  have hY : CStarMatrix.ofMatrix.symm (H (G X)) =
      fun i j => ((flattenMatrices n (2^k) x) i j).val := by
    have hx : G X = CStarMatrix.ofMatrix (flattenMatrices n (2^k) x) := flattenCStar_apply n (2^k) x
    rw [hx] <;> rfl
  rw [← hFX, amp_norm_entryOp (CStarMatrix.ofMatrix.symm (T X)), ← cstar_entry_norm (T X),
    ← hY, ← cstar_entry_norm (H (G X))]
  have eT := (NonUnitalStarAlgHom.isometry T hT).norm_map_of_map_zero (map_zero T) X
  have eG := (NonUnitalStarAlgHom.isometry G G.injective).norm_map_of_map_zero (map_zero G) X
  have eH := (NonUnitalStarAlgHom.isometry H hH).norm_map_of_map_zero (map_zero H) (G X)
  exact eT.trans (eH.trans eG).symm

private theorem entry_triple_assoc_norm {α β γ : Type} {n m : ℕ}
    (a : Fin n → Fin n → Fin m → B α) (b : Fin n → Fin n → Fin m → B β)
    (c : Fin n → Fin n → Fin m → B γ) :
    ‖entryOp (fun i j => ∑ l, (a i j l ⊗ₒ b i j l) ⊗ₒ c i j l)‖ =
      ‖entryOp (fun i j => ∑ l, a i j l ⊗ₒ (b i j l ⊗ₒ c i j l))‖ := by
  let E := (Equiv.refl (Fin n)).prodCongr (Equiv.prodAssoc α β γ)
  let X : Matrix (Fin n) (Fin n) (B ((α × β) × γ)) :=
    fun i j => ∑ l, (a i j l ⊗ₒ b i j l) ⊗ₒ c i j l
  let Y : Matrix (Fin n) (Fin n) (B (α × (β × γ))) :=
    fun i j => ∑ l, a i j l ⊗ₒ (b i j l ⊗ₒ c i j l)
  have h : conjEquiv E (entryOp X) = entryOp Y := by
    apply op_ext_basis
    intro p q
    obtain ⟨⟨j,⟨x,v⟩,w⟩,rfl⟩ := E.surjective p
    obtain ⟨⟨i,⟨y,u⟩,s⟩,rfl⟩ := E.surjective q
    rw [conjugate_coeff]
    change entryOp X (delta (j,((x,v),w))) (i,((y,u),s)) =
      entryOp Y (delta (j,(x,(v,w)))) (i,(y,(u,s)))
    erw [(exists_entryOp X).choose_spec i j ((y,u),s) ((x,v),w),
      (exists_entryOp Y).choose_spec i j (y,(u,s)) (x,(v,w))]
    simp only [X,Y,sum_apply,lp.coeFn_sum,Finset.sum_apply,tensor_coeff,mul_assoc]
  change ‖entryOp X‖ = ‖entryOp Y‖
  rw [← h,conj_norm]

private theorem cb_matrix_triple_sums {α β γ : Type} {S : Alg α} {n m : ℕ}
    (T : S.Elem →ₗ[ℂ] B α) {η : ℝ} (hη : 0 ≤ η)
    (hT : CBBound (X := S.set) T η)
    (a : Fin n → Fin n → Fin m → S.Elem) (b : Fin n → Fin n → Fin m → B β)
    (c : Fin n → Fin n → Fin m → B γ) :
    ‖entryOp (fun i j => ∑ l, (T (a i j l) ⊗ₒ b i j l) ⊗ₒ c i j l)‖ ≤
      η * ‖entryOp (fun i j => ∑ l, ((a i j l).val ⊗ₒ b i j l) ⊗ₒ c i j l)‖ := by
  rw [entry_triple_assoc_norm,entry_triple_assoc_norm]
  exact cb_matrix_tensor_sums T hη hT a (fun i j l => b i j l ⊗ₒ c i j l)

private theorem amp_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℕ) (x y : Matrix (Fin n) (Fin n) (Op E)) :
    amp n (x-y) = amp n x - amp n y := by
  ext1 v
  apply PiLp.ext
  intro i
  have h (z : Matrix (Fin n) (Fin n) (Op E)) :
      amp n z v i = ∑ j, z i j (v j) := (exists_amp n z).choose_spec v i
  change amp n (x-y) v i = amp n x v i - amp n y v i
  rw [h,h,h]
  simp [Matrix.sub_apply,sub_apply,Finset.sum_sub_distrib]

private theorem stage_triple_bound {ι : Type} {U D D' : Alg ι}
    (e : Embedding U) (T : D.Elem ≃ₗ[ℂ] D'.Elem) {η : ℝ} (hη : 0 ≤ η)
    (hT : NearInclusion T η) {n k m : ℕ}
    (x y : Matrix (Fin n) (Fin n) (Stage U k))
    (a : Fin (n*2^k) → Fin (n*2^k) → Fin m → D.Elem)
    (b : Fin (n*2^k) → Fin (n*2^k) → Fin m → B ℕ)
    (c : Fin (n*2^k) → Fin (n*2^k) → Fin m → B Γ)
    (hx : ∀ i j, ((flattenMatrices n (2^k) x) i j).val =
      ∑ l, ((a i j l).val ⊗ₒ b i j l) ⊗ₒ c i j l)
    (hy : ∀ i j, ((flattenMatrices n (2^k) y) i j).val =
      ∑ l, ((T (a i j l)).val ⊗ₒ b i j l) ⊗ₒ c i j l) :
    ‖amp n (fun i j => theta e (y i j)) - amp n (fun i j => theta e (x i j))‖ ≤
      η * ‖amp n (fun i j => theta e (x i j))‖ := by
  let Δ : D.Elem →ₗ[ℂ] B ι := (D'.alg.subtype.toAlgHom.toLinearMap.comp T.toLinearMap) -
    D.alg.subtype.toAlgHom.toLinearMap
  have hΔ : CBBound (X := D.set) Δ η := hT.1
  obtain ⟨f,_,hf⟩ := theta_embedding e k
  have hs : (fun i j => theta e (y i j) - theta e (x i j)) =
      fun i j => theta e ((y-x) i j) := by
    funext i j
    simp only [Matrix.sub_apply,← hf,map_sub]
  have hflat : (fun i j => ((flattenMatrices n (2^k) (y-x)) i j).val) =
      fun i j => ∑ l, (Δ (a i j l) ⊗ₒ b i j l) ⊗ₒ c i j l := by
    funext i j
    rw [map_sub, Matrix.sub_apply]
    change ((flattenMatrices n (2^k) y) i j).val - ((flattenMatrices n (2^k) x) i j).val = _
    rw [hx,hy,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    let f : B ι →L[ℂ] B (BaseIndex ι) := (rightTensorCLM (c i j l)).comp (rightTensorCLM (b i j l))
    change f (T (a i j l)).val - f (a i j l).val = f (Δ (a i j l))
    rw [← map_sub]
    rfl
  let X : Matrix (Fin n) (Fin n) (B (LimitIndex ι)) := fun i j => theta e (x i j)
  let Y : Matrix (Fin n) (Fin n) (B (LimitIndex ι)) := fun i j => theta e (y i j)
  change ‖amp n Y - amp n X‖ ≤ η * ‖amp n X‖
  rw [← amp_sub n Y X]
  have hsub : Y - X = fun i j => theta e ((y-x) i j) := hs
  rw [hsub, amp_theta_flat_norm e n k (y-x), amp_theta_flat_norm e n k x, hflat]
  have hx' : (fun i j => ((flattenMatrices n (2^k) x) i j).val) =
      fun i j => ∑ l, ((a i j l).val ⊗ₒ b i j l) ⊗ₒ c i j l := funext fun i => funext (hx i)
  rw [hx']
  exact cb_matrix_triple_sums Δ hη hΔ a b c


private theorem span_triple_representation {α β γ I : Type} [Fintype I]
    (A : Alg α) (B' : Alg β) (C : Alg γ) (x : I → B ((α × β) × γ))
    (hx : ∀ i, x i ∈ Submodule.span ℂ (tripleGenerators A B' C)) :
    ∃ m, ∃ (a : I → Fin m → A.Elem) (b : Fin m → B'.Elem) (c : Fin m → C.Elem),
      ∀ i, x i = ∑ l, ((a i l).val ⊗ₒ (b l).val) ⊗ₒ (c l).val := by
  classical
  let Z := tripleGenerators A B' C
  choose f hf using fun i => (Finsupp.mem_span_iff_linearCombination ℂ Z (x i)).mp (hx i)
  let F : Finset Z := Finset.univ.biUnion fun i => (f i).support
  let r := finiteCoords F
  have ht (z : Z) : ∃ (a : A.Elem) (b : B'.Elem) (c : C.Elem),
      z.val = (a.val ⊗ₒ b.val) ⊗ₒ c.val := by
    obtain ⟨a, ha, b, hb, c, hc, he⟩ := z.property
    exact ⟨⟨a,ha⟩, ⟨b,hb⟩, ⟨c,hc⟩, he⟩
  choose a b c h using ht
  let g (i : I) (z : Z) : B ((α × β) × γ) := (f i) z • z.val
  have hFull (i : I) : x i = ∑ z ∈ F, g i z := by
    rw [← hf i]
    change ∑ z ∈ (f i).support, g i z = ∑ z ∈ F, g i z
    apply Finset.sum_subset
    · intro z hz
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hz⟩
    · intro z _ hz
      change (f i) z • z.val = 0
      rw [Finsupp.notMem_support_iff.mp hz]
      exact zero_smul ℂ (z.val : B ((α × β) × γ))
  refine ⟨Fintype.card ↥F, fun i l => (f i) (r l).val • a (r l).val,
    fun l => b (r l).val, fun l => c (r l).val, fun i => ?_⟩
  calc
    x i = ∑ z ∈ F, g i z := hFull i
    _ = ∑ l, g i (r l).val := by
      rw [← Finset.sum_attach F, Finset.attach_eq_univ]
      exact (Fintype.sum_equiv r _ _ fun _ => rfl).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l _
      let z := (r l).val
      let G : B α →L[ℂ] B ((α × β) × γ) := (rightTensorCLM (c z).val).comp (rightTensorCLM (b z).val)
      have hG : z.val = G (a z).val := h z
      change (f i) z • z.val = G ((f i) z • (a z).val)
      rw [map_smul, ← hG]
private theorem amp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℕ) (x : Matrix (Fin n) (Fin n) (Op E)) (c : ℂ) :
    amp n (fun i j => c • x i j) = c • amp n x := by
  ext1 v
  apply PiLp.ext
  intro i
  have h (y : Matrix (Fin n) (Fin n) (Op E)) :
      amp n y v i = ∑ j, y i j (v j) := (exists_amp n y).choose_spec v i
  let y : Matrix (Fin n) (Fin n) (Op E) := fun i j => c • x i j
  change amp n y v i = c • (amp n x v i)
  rw [h y, h x, Finset.smul_sum] <;> rfl

private theorem Mn_smul {ι : Type} (D : Alg ι) (n : ℕ)
    (c : ℂ) (x : Op (Col n (L2 ι))) (hx : x ∈ Mn n D.set) : c • x ∈ Mn n D.set := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨fun i j => c • a i j, fun i j => SMulMemClass.smul_mem c (ha i j), amp_smul n a c⟩

private theorem scale_comparison {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {η : ℝ} (hη : 0 ≤ η) {u v : E} (hu : ‖u‖ ≤ 1) (huv : ‖u-v‖ ≤ η) :
    ‖((↑((1+η)⁻¹) : ℂ) • v)‖ ≤ 1 ∧ ‖u-((↑((1+η)⁻¹) : ℂ) • v)‖ ≤ 2*η := by
  let r : ℝ := (1+η)⁻¹
  let w := (↑r : ℂ) • v
  have hden : 0 < 1+η := by linarith
  have hr0 : 0 ≤ r := inv_nonneg.mpr hden.le
  have hrmul : r*(1+η) = 1 := inv_mul_cancel₀ (ne_of_gt hden)
  have hr1 : r ≤ 1 := by
    have hl : r ≤ r*(1+η) := by nlinarith [mul_nonneg hr0 hη]
    simpa only [hrmul] using hl
  have hv : ‖v‖ ≤ 1+η := by
    exact (norm_le_norm_add_norm_sub u v).trans (add_le_add hu huv)
  have hw : ‖w‖ ≤ 1 := by
    change ‖(↑r : ℂ) • v‖ ≤ 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0]
    exact (mul_le_mul_of_nonneg_left hv hr0).trans_eq hrmul
  have hvw : ‖v-w‖ ≤ η := by
    have hsub : v-w = (↑(1-r) : ℂ) • v := by
      change v - (↑r : ℂ) • v = _
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hr1)]
    have hh := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hr1)
    nlinarith
  refine ⟨hw, ?_⟩
  change ‖u-w‖ ≤ 2*η
  have hh := dist_triangle u v w
  simp only [dist_eq_norm] at hh
  linarith

private theorem hausdorff_of_stage_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (X Y : Set E) {η : ℝ} (hη : 0 ≤ η)
    (hX : ∀ c : ℂ, ∀ x ∈ X, c • x ∈ X)
    (hY : ∀ c : ℂ, ∀ y ∈ Y, c • y ∈ Y)
    (hXY : ∀ x ∈ X ∩ Metric.closedBall 0 1, ∀ ε > 0, ∃ u v : E,
      ‖u‖ ≤ 1 ∧ dist x u ≤ ε ∧ v ∈ Y ∧ dist u v ≤ η)
    (hYX : ∀ y ∈ Y ∩ Metric.closedBall 0 1, ∀ ε > 0, ∃ u v : E,
      ‖u‖ ≤ 1 ∧ dist y u ≤ ε ∧ v ∈ X ∧ dist u v ≤ η) :
    Metric.hausdorffDist (X ∩ Metric.closedBall 0 1) (Y ∩ Metric.closedBall 0 1) ≤ 2*η := by
  have side (S T : Set E) (hT : ∀ c : ℂ, ∀ x ∈ T, c • x ∈ T)
      (hST : ∀ x ∈ S ∩ Metric.closedBall 0 1, ∀ ε > 0, ∃ u v : E,
        ‖u‖ ≤ 1 ∧ dist x u ≤ ε ∧ v ∈ T ∧ dist u v ≤ η)
      (ε : ℝ) (hε : 0 < ε) :
      ∀ x ∈ S ∩ Metric.closedBall 0 1, ∃ y ∈ T ∩ Metric.closedBall 0 1,
        dist x y ≤ 2*η+ε := by
    intro x hx
    obtain ⟨u,v,hu,hxu,hv,huv⟩ := hST x hx ε hε
    have hs := scale_comparison hη hu (by simpa only [dist_eq_norm] using huv)
    let w := (↑((1+η)⁻¹) : ℂ) • v
    have hwb : w ∈ Metric.closedBall 0 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hs.1
    have huw : dist u w ≤ 2*η := by simpa only [dist_eq_norm] using hs.2
    exact ⟨w, ⟨hT _ v hv,hwb⟩, le_trans (dist_triangle x u w) (by linarith)⟩
  exact le_of_forall_pos_le_add fun ε hε => Metric.hausdorffDist_le_of_mem_dist (by positivity)
    (side X Y hY hXY ε hε) (side Y X hX hYX ε hε)


private theorem matrix_closure_approx {E F : Type*} [TopologicalSpace E] [PseudoMetricSpace F]
    {n : ℕ} (f : (Fin n → Fin n → E) → F) (hf : Continuous f) (S : Set E)
    (a : Fin n → Fin n → E) (ha : ∀ i j, a i j ∈ closure S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Fin n → Fin n → E, (∀ i j, b i j ∈ S) ∧ dist (f a) (f b) < ε := by
  let X : Set (Fin n → Fin n → E) := Set.univ.pi (fun _ => Set.univ.pi (fun _ => S))
  have hc : a ∈ closure X :=
    mem_closure_pi.mpr (fun i _ => mem_closure_pi.mpr (fun j _ => ha i j))
  obtain ⟨_, ⟨b, hb, rfl⟩, hd⟩ :=
    Metric.mem_closure_iff.mp (mem_closure_image hf.continuousAt hc) ε hε
  exact ⟨b, fun i j => hb i (Set.mem_univ i) j (Set.mem_univ j), hd⟩

private theorem stage_matrix_approx {α : Type} {n : ℕ}
    (hAmp : Continuous (amp (E := L2 α) n)) (S : ℕ → Set (B α))
    (hS : Monotone S) (a : Matrix (Fin n) (Fin n) (B α))
    (ha : ∀ i j, a i j ∈ closure (⋃ k, S k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, ∃ b : Matrix (Fin n) (Fin n) (B α), (∀ i j, b i j ∈ S k) ∧
      dist (amp n a) (amp n b) < ε := by
  classical
  obtain ⟨b, hb, hd⟩ := matrix_closure_approx (amp n) hAmp (⋃ k, S k) a ha hε
  choose k hk using fun i j => Set.mem_iUnion.mp (hb i j)
  let K := Finset.univ.sup (fun q : Fin n × Fin n => k q.1 q.2)
  refine ⟨K, b, fun i j => hS ?_ (hk i j), hd⟩
  exact Finset.le_sup (f := fun q : Fin n × Fin n => k q.1 q.2) (Finset.mem_univ (i,j))
private theorem theta_continuous {ι : Type} {U : Alg ι} (e : Embedding U) (k : ℕ) :
    Continuous (theta e (k := k)) := by
  letI : PartialOrder (baseAlg U).Elem := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (baseAlg U).Elem := CStarAlgebra.spectralOrderedRing _
  letI : PartialOrder (B (LimitIndex ι)) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (B (LimitIndex ι)) := CStarAlgebra.spectralOrderedRing _
  obtain ⟨f, _, hf⟩ := theta_embedding e k
  let F := f.comp CStarMatrix.ofMatrixStarAlgEquiv.symm.toStarAlgHom
  have h : theta e (k := k) = F ∘ CStarMatrix.ofMatrix := funext fun x => (hf x).symm
  rw [h]
  exact (map_continuous F).comp
    CStarMatrix.uniformEmbedding_ofMatrix.isUniformInducing.uniformContinuous.continuous

private theorem amp_continuous {α : Type} (n : ℕ) : Continuous (amp (E := L2 α) n) := by
  change Continuous (ampHom α n ∘ CStarMatrix.ofMatrix)
  exact (map_continuous (ampHom α n)).comp
    CStarMatrix.uniformEmbedding_ofMatrix.isUniformInducing.uniformContinuous.continuous

private theorem theta_triple_approx {ι : Type} {U D : Alg ι} (e : Embedding U)
    (hD : D.set ⊆ U.set) (k : ℕ) (u : B (LimitIndex ι))
    (hu : u ∈ (representedStage e hD k).set) :
    u ∈ closure (theta e '' {x : Stage U k | ∀ i j, (x i j).val ∈
      Submodule.span ℂ (tripleGenerators D N Q)}) := by
  rw [representedStage_set] at hu
  obtain ⟨x, hx, rfl⟩ := hu
  let R : Set (B (BaseIndex ι)) := Submodule.span ℂ (tripleGenerators D N Q)
  let S : Set (baseAlg U).Elem := {a | a.val ∈ R}
  have hR : R ⊆ (baseAlg U).set := by
    apply Set.Subset.trans subset_closure
    rw [← spatial_triple_dense D N Q]
    exact base_mono hD
  have hS : Subtype.val '' S = R := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hz
      exact ⟨⟨z, hR hz⟩, hz, rfl⟩
  have hcl (i j : Fin (2^k)) : x i j ∈ closure S := by
    rw [closure_subtype, hS, ← spatial_triple_dense D N Q]
    exact hx i j
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨y, hy, hd⟩ := matrix_closure_approx (theta e) (theta_continuous e k) S x hcl hε
  exact ⟨theta e y, ⟨y, hy, rfl⟩, hd⟩

private theorem limit_triple_approx {ι : Type} {U D : Alg ι} (e : Embedding U)
    (hD : D.set ⊆ U.set) {n : ℕ} (a : Matrix (Fin n) (Fin n) (B (LimitIndex ι)))
    (ha : ∀ i j, a i j ∈ (simpleLimit e D).set) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, ∃ x : Matrix (Fin n) (Fin n) (Stage U k),
      (∀ i j r s, (x i j r s).val ∈ Submodule.span ℂ (tripleGenerators D N Q)) ∧
      dist (amp n a) (amp n (fun i j => theta e (x i j))) < ε := by
  have hm : Monotone (fun k => (representedStage e hD k).set) :=
    monotone_nat_of_le_succ (representedStage_mono e hD)
  have ha' (i j : Fin n) : a i j ∈ closure (⋃ k, (representedStage e hD k).set) :=
    representedLimit_carrier e hD ▸ ha i j
  obtain ⟨k, b, hb, hab⟩ := stage_matrix_approx (amp_continuous (α := LimitIndex ι) n)
    (fun k => (representedStage e hD k).set) hm a ha' (half_pos hε)
  let S := theta e '' {x : Stage U k | ∀ i j, (x i j).val ∈
    Submodule.span ℂ (tripleGenerators D N Q)}
  have hb' (i j : Fin n) : b i j ∈ closure S := theta_triple_approx e hD k _ (hb i j)
  obtain ⟨c, hc, hbc⟩ := matrix_closure_approx (amp n) (amp_continuous n) S b hb' (half_pos hε)
  choose x hx he using fun i j => hc i j
  have hce : c = fun i j => theta e (x i j) := (Matrix.ext fun i j => he i j).symm
  refine ⟨k, x, hx, ?_⟩
  rw [← hce]
  have ht := dist_triangle (amp n a) (amp n b) (amp n c)
  linarith

private theorem flattenEntries_mem {A : Type} [Semiring A] [StarRing A] [Algebra ℂ A]
    {n m : ℕ} (x : Matrix (Fin n) (Fin n) (Matrix (Fin m) (Fin m) A))
    (S : Set A) (hx : ∀ i j r s, x i j r s ∈ S) :
    ∀ i j, flattenMatrices n m x i j ∈ S := by
  intro i j
  obtain ⟨i,rfl⟩ := (finProdFinEquiv (m := n) (n := m)).surjective i
  obtain ⟨j,rfl⟩ := (finProdFinEquiv (m := n) (n := m)).surjective j
  rw [flattenMatrices_apply]
  exact hx i.1 j.1 i.2 j.2

private theorem flattenLift {A C : Type} [Semiring A] [StarRing A] [Algebra ℂ A]
    (f : C → A) {n m : ℕ} (Y : Matrix (Fin (n*m)) (Fin (n*m)) C) :
    ∃ y : Matrix (Fin n) (Fin n) (Matrix (Fin m) (Fin m) A),
      (∀ i j r s, y i j r s = f (Y (finProdFinEquiv (i,r)) (finProdFinEquiv (j,s)))) ∧
      ∀ i j, flattenMatrices n m y i j = f (Y i j) := by
  let y : Matrix (Fin n) (Fin n) (Matrix (Fin m) (Fin m) A) :=
    fun i j r s => f (Y (finProdFinEquiv (i,r)) (finProdFinEquiv (j,s)))
  refine ⟨y, fun _ _ _ _ => rfl, fun i j => ?_⟩
  obtain ⟨i,rfl⟩ := (finProdFinEquiv (m := n) (n := m)).surjective i
  obtain ⟨j,rfl⟩ := (finProdFinEquiv (m := n) (n := m)).surjective j
  rw [flattenMatrices_apply] <;> rfl

set_option maxHeartbeats 410000 in
private theorem stage_from_flat {ι : Type} {U D : Alg ι} (e : Embedding U)
    (hD : D.set ⊆ U.set) (n k : ℕ)
    (Y : Matrix (Fin (n*2^k)) (Fin (n*2^k)) (baseAlg D).Elem) :
    ∃ y : Matrix (Fin n) (Fin n) (Stage U k),
      (∀ i j, theta e (y i j) ∈ (simpleLimit e D).set) ∧
      ∀ i j, ((flattenMatrices n (2^k) y) i j).val = (Y i j).val := by
  let f (a : (baseAlg D).Elem) : (baseAlg U).Elem := ⟨a.val, base_mono hD a.property⟩
  obtain ⟨x,hx,hZ⟩ := flattenLift f Y
  refine ⟨x, ?_, fun i j => congrArg (fun z : (baseAlg U).Elem => z.val) (hZ i j)⟩
  intro i j
  apply subset_closure
  apply StarAlgebra.subset_adjoin ℂ
  refine ⟨k, x i j, fun r s => ?_, rfl⟩
  have he := congrArg (fun z : (baseAlg U).Elem => z.val) (hx i j r s)
  change (x i j r s).val = (Y (finProdFinEquiv (i,r)) (finProdFinEquiv (j,s))).val at he
  rw [he]
  exact (Y (finProdFinEquiv (i,r)) (finProdFinEquiv (j,s))).property

set_option maxHeartbeats 320000 in
private theorem stage_substitute {ι : Type} {U D D' : Alg ι} (e : Embedding U)
    (hD' : D'.set ⊆ U.set) (T : D.Elem ≃ₗ[ℂ] D'.Elem) {η : ℝ} (hη : 0 ≤ η)
    (hT : NearInclusion T η) {n k : ℕ} (x : Matrix (Fin n) (Fin n) (Stage U k))
    (hx : ∀ i j r s, (x i j r s).val ∈ Submodule.span ℂ (tripleGenerators D N Q)) :
    ∃ v ∈ Mn n (simpleLimit e D').set,
      ‖amp n (fun i j => theta e (x i j)) - v‖ ≤ η * ‖amp n (fun i j => theta e (x i j))‖ := by
  let I := Fin (n*2^k)
  let X := flattenMatrices n (2^k) x
  have hX (i j : I) : (X i j).val ∈ Submodule.span ℂ (tripleGenerators D N Q) :=
    flattenEntries_mem x {b : (baseAlg U).Elem | b.val ∈ Submodule.span ℂ (tripleGenerators D N Q)}
      hx i j
  obtain ⟨m,a,b,c,ha⟩ := span_triple_representation D N Q
    (fun q : I × I => (X q.1 q.2).val) (fun q => hX q.1 q.2)
  let Y : Matrix I I (baseAlg D').Elem :=
    fun i j => ∑ l, spElem (spElem (T (a (i,j) l)) (b l)) (c l)
  obtain ⟨y, hy, hZ⟩ := stage_from_flat e hD' n k Y
  have hsum (i j : I) : ((flattenMatrices n (2^k) y) i j).val =
      ∑ l, ((T (a (i,j) l)).val ⊗ₒ (b l).val) ⊗ₒ (c l).val :=
    (hZ i j).trans (map_sum (baseAlg D').alg.subtype _ _)
  let u := amp n (fun i j => theta e (x i j))
  let v := amp n (fun i j => theta e (y i j))
  have hclose : ‖v - u‖ ≤ η * ‖u‖ :=
    stage_triple_bound e T hη hT x y (fun i j l => a (i,j) l)
      (fun _ _ l => (b l).val) (fun _ _ l => (c l).val) (fun i j => ha (i,j)) hsum
  exact ⟨v, ⟨fun i j => theta e (y i j), hy, rfl⟩, (norm_sub_rev u v).le.trans hclose⟩

private theorem limit_near_side {ι : Type} {U D D' : Alg ι} (e : Embedding U)
    (hD : D.set ⊆ U.set) (hD' : D'.set ⊆ U.set) (T : D.Elem ≃ₗ[ℂ] D'.Elem)
    {η : ℝ} (hη : 0 ≤ η) (hT : NearInclusion T η) (n : ℕ)
    (x : Op (Col n (L2 (LimitIndex ι)))) (hx : x ∈ Mn n (simpleLimit e D).set ∩
      Metric.closedBall 0 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ u v : Op (Col n (L2 (LimitIndex ι))),
      ‖u‖ ≤ 1 ∧ dist x u ≤ ε ∧ v ∈ Mn n (simpleLimit e D').set ∧ dist u v ≤ η := by
  obtain ⟨⟨a,ha,rfl⟩,hx⟩ := hx
  obtain ⟨k, X, hX, hclose⟩ := limit_triple_approx e hD a ha (half_pos hε)
  let A := amp n a
  let B := amp n (fun i j => theta e (X i j))
  obtain ⟨C, hC, hBC⟩ := stage_substitute e hD' T hη hT X hX
  let r : ℝ := (1 + ε/2)⁻¹
  have hr : 0 ≤ r := inv_nonneg.mpr (by positivity)
  have hA : ‖A‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hc : ‖A - B‖ ≤ ε/2 := by simpa only [dist_eq_norm] using hclose.le
  obtain ⟨hB, hAB⟩ := scale_comparison (half_pos hε).le hA hc
  refine ⟨(↑r : ℂ) • B, (↑r : ℂ) • C, hB, ?_, Mn_smul _ n _ _ hC, ?_⟩
  · rw [dist_eq_norm]
    linarith
  · rw [dist_eq_norm, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr]
    have hh := mul_le_mul_of_nonneg_left hBC hr
    have hn : r * ‖B‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr] at hB
      exact hB
    nlinarith [mul_nonneg hη (sub_nonneg.mpr hn)]

private theorem limit_distance {ι : Type} [Nonempty ι] {U D D' : Alg ι} (e : Embedding U)
    (hD : D.set ⊆ U.set) (hD' : D'.set ⊆ U.set) (T : D.Elem ≃ₗ[ℂ] D'.Elem)
    {η : ℝ} (h : NearInclusion T η) :
    dKKcb (simpleLimit e D).set (simpleLimit e D').set ≤ 2*η := by
  have hη := h.1.1
  have hInv : NearInclusion T.symm η := ⟨h.2,h.1⟩
  apply ciSup_le
  intro n
  exact hausdorff_of_stage_approx _ _ hη (fun c x => Mn_smul _ n c x) (fun c y => Mn_smul _ n c y)
    (limit_near_side e hD hD' T hη h n) (limit_near_side e hD' hD T.symm hη hInv n)


end LimitDistance

/-- Proposition 4.2(3), the stagewise completely bounded distance estimate. -/
theorem simpleLimit_distance [Countable ι] [Nonempty ι] (U : Alg ι)
    [TopologicalSpace.SeparableSpace U.Elem] (hU : IsExact U) (e : Embedding U)
    (D D' : Alg ι) (hD : D.set ⊆ U.set) (hD' : D'.set ⊆ U.set)
    (T : D.Elem ≃ₗ[ℂ] D'.Elem) {η : ℝ} (h : NearInclusion T η) :
    dKKcb (simpleLimit e D).set (simpleLimit e D').set ≤ 2*η :=
  limit_distance e hD hD' T h

end CloseCStarAlgebras
