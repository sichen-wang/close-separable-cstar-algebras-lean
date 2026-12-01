module

public import CloseCStarAlgebras.Kazhdan.Projection

/-! # Naturality of the Kazhdan projection

The right regular copy `Qρ` is the opposite algebra of `Q`; the base Kazhdan projection and its
image under coefficient maps.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

open Filter
open scoped InnerProductSpace Topology CStarAlgebra
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

private theorem op_ext_coeff {ι : Type} {T U : B ι}
    (h : ∀ i j, T (delta i) j = U (delta i) j) : T = U := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num)
  intro i
  ext1
  have hi : T (delta i) = U (delta i) := lp.ext (funext (h i))
  simpa only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply, delta] using hi

private def conjugateVector {ι : Type} (x : L2 ι) : L2 ι :=
  ⟨fun i => star (x i), memℓp_gen (by simpa only [norm_star] using
    (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp x.property)⟩

private theorem conjugateVector_apply {ι : Type} (x : L2 ι) (i : ι) :
    conjugateVector x i = star (x i) := rfl

private theorem conjugateVector_involutive {ι : Type} (x : L2 ι) :
    conjugateVector (conjugateVector x) = x := by
  apply lp.ext
  funext i
  simp only [conjugateVector_apply, star_star]

private theorem conjugateVector_norm {ι : Type} (x : L2 ι) :
    ‖conjugateVector x‖ = ‖x‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [conjugateVector_apply, norm_star]

private theorem conjugateVector_delta {ι : Type} (i : ι) : conjugateVector (delta i) = delta i := by
  classical
  apply lp.ext
  funext j
  by_cases h : j = i <;> simp [conjugateVector_apply, delta, lp.single_apply, h]

private theorem conjugateVector_add {ι : Type} (x y : L2 ι) :
    conjugateVector (x+y) = conjugateVector x + conjugateVector y := by
  apply lp.ext
  funext i
  exact star_add (x i) (y i)

private theorem conjugateVector_smul {ι : Type} (z : ℂ) (x : L2 ι) :
    conjugateVector (z • x) = star z • conjugateVector x := by
  apply lp.ext
  funext i
  exact star_smul z (x i)

private def transposeOp {ι : Type} (a : B ι) : B ι :=
  ({ toFun := fun x => conjugateVector ((star a) (conjugateVector x))
     map_add' := fun x y => by rw [conjugateVector_add, map_add, conjugateVector_add]
     map_smul' := fun z x => by
       change conjugateVector ((star a) (conjugateVector (z • x))) =
         z • conjugateVector ((star a) (conjugateVector x))
       rw [conjugateVector_smul, map_smul, conjugateVector_smul, star_star] } :
        L2 ι →ₗ[ℂ] L2 ι).mkContinuous ‖a‖ (fun x => by
          change ‖conjugateVector ((star a) (conjugateVector x))‖ ≤ ‖a‖ * ‖x‖
          rw [conjugateVector_norm, ← conjugateVector_norm x, ← norm_star a]
          exact (star a).le_opNorm _)

private theorem transposeOp_apply {ι : Type} (a : B ι) (x : L2 ι) :
    transposeOp a x = conjugateVector ((star a) (conjugateVector x)) := rfl

private theorem adjoint_coeff {ι : Type} (a : B ι) (i j : ι) :
    star a (delta i) j = star (a (delta j) i) := by
  have h (k : ι) (x : L2 ι) : ⟪delta k, x⟫_ℂ = x k := by
    classical
    rw [delta, lp.inner_single_left]
    simp [RCLike.inner_apply]
  rw [← h, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, h]
  rfl

private theorem transposeOp_coeff {ι : Type} (a : B ι) (i j : ι) :
    transposeOp a (delta i) j = a (delta j) i := by
  rw [transposeOp_apply, conjugateVector_delta, conjugateVector_apply, adjoint_coeff, star_star]

private def transposeEquiv (ι : Type) : (B ι)ᵐᵒᵖ ≃⋆ₐ[ℂ] B ι where
  toFun a := transposeOp (MulOpposite.unop a)
  invFun a := MulOpposite.op (transposeOp a)
  left_inv a := by
    apply MulOpposite.unop_injective
    apply op_ext_coeff
    intro i j
    change transposeOp (transposeOp a.unop) (delta i) j = _
    exact (transposeOp_coeff _ _ _).trans (transposeOp_coeff _ _ _)
  right_inv a := by
    apply op_ext_coeff
    intro i j
    change transposeOp (transposeOp a) (delta i) j = _
    exact (transposeOp_coeff _ _ _).trans (transposeOp_coeff _ _ _)
  map_mul' a b := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [MulOpposite.unop_mul, transposeOp_apply, star_mul, mul_apply_eq_comp,
      conjugateVector_involutive]
  map_add' a b := by
    apply op_ext_coeff
    intro i j
    simp only [MulOpposite.unop_add, ContinuousLinearMap.add_apply, lp.coeFn_add, Pi.add_apply,
      transposeOp_coeff]
  map_smul' z a := by
    apply op_ext_coeff
    intro i j
    simp only [MulOpposite.unop_smul, ContinuousLinearMap.smul_apply, lp.coeFn_smul, Pi.smul_apply,
      transposeOp_coeff]
  map_star' a := by
    apply op_ext_coeff
    intro i j
    simp only [MulOpposite.unop_star, transposeOp_coeff, adjoint_coeff]

private def regularOppositeEquiv : (B Γ)ᵐᵒᵖ ≃⋆ₐ[ℂ] B Γ :=
  (transposeEquiv Γ).trans (conjEquiv (Equiv.inv Γ))

private theorem regularOppositeEquiv_generator (g : Γ) :
    regularOppositeEquiv (MulOpposite.op (leftReg Γ g).val) = (rightReg Γ g⁻¹).val := by
  classical
  have hcoeff (i j : Γ) : delta i j = if j = i then 1 else 0 := by
    by_cases h : j = i <;> simp [delta, lp.single_apply, h]
  have hδ (e : Γ ≃ Γ) (i : Γ) : reindex e (delta i) = delta (e i) := by
    apply lp.ext
    funext j
    obtain ⟨k, rfl⟩ := e.surjective j
    refine ((exists_reindex e).choose_spec (delta i) k).trans ?_
    simp only [hcoeff, e.injective.eq_iff]
  have hreg (x y : Γ) : (leftReg Γ x).val (delta y) = delta (x*y) := by
    change ((regular_exists (Λ := Γ) true).choose x).val (delta y) = _
    simpa only [ite_true] using (regular_exists (Λ := Γ) true).choose_spec x y
  have htrans : transposeOp (leftReg Γ g).val = (leftReg Γ g⁻¹).val := by
    apply op_ext_coeff
    intro i j
    rw [transposeOp_coeff, hreg, hreg]
    simp only [hcoeff]
    by_cases h : i = g*j
    · have hj : j = g⁻¹*i := by rw [h, inv_mul_cancel_left]
      simp only [if_pos h, if_pos hj]
    · have hj : j ≠ g⁻¹*i := fun hj => h (by rw [hj, mul_inv_cancel_left])
      simp only [if_neg h, if_neg hj]
  apply op_ext_coeff
  intro i j
  have he : reindex (Equiv.inv Γ) (delta i⁻¹) = delta i := by simpa using hδ (Equiv.inv Γ) i⁻¹
  have hei : (reindex (Equiv.inv Γ)).symm (delta i) = delta i⁻¹ :=
    (LinearIsometryEquiv.symm_apply_eq _).2 he.symm
  have hr : (rightReg Γ g⁻¹).val (delta i) = delta (i*g) := by
    change ((regular_exists (Λ := Γ) false).choose g⁻¹).val (delta i) = _
    simpa only [Bool.false_eq_true, ↓reduceIte, inv_inv] using
      (regular_exists (Λ := Γ) false).choose_spec g⁻¹ i
  change (conjEquiv (Equiv.inv Γ) (transposeOp (leftReg Γ g).val)) (delta i) j = _
  rw [htrans]
  change reindex (Equiv.inv Γ) ((leftReg Γ g⁻¹).val ((reindex (Equiv.inv Γ)).symm (delta i))) j = _
  rw [hei, hreg, hδ, hr]
  simp

private theorem closed_generated_preimage {ι κ : Type}
    (f : (B ι)ᵐᵒᵖ ≃⋆ₐ[ℂ] B κ) (s : Set (B ι)) (C : Alg κ)
    (h : ∀ a ∈ s, f (MulOpposite.op a) ∈ C.set) :
    ∀ a ∈ (cstarGen s).set, f (MulOpposite.op a) ∈ C.set := by
  let T : StarSubalgebra ℂ (B ι) :=
    { carrier := {a | f (MulOpposite.op a) ∈ C.set}
      zero_mem' := by
        change f (MulOpposite.op 0) ∈ C.alg
        rw [MulOpposite.op_zero, map_zero]
        exact C.alg.zero_mem
      one_mem' := by
        change f (MulOpposite.op 1) ∈ C.alg
        rw [MulOpposite.op_one, map_one]
        exact C.alg.one_mem
      add_mem' := fun ha hb => by
        change f (MulOpposite.op (_ + _)) ∈ C.alg
        rw [MulOpposite.op_add, map_add]
        exact C.alg.add_mem ha hb
      mul_mem' := fun ha hb => by
        change f (MulOpposite.op (_ * _)) ∈ C.alg
        rw [MulOpposite.op_mul, map_mul]
        exact C.alg.mul_mem hb ha
      algebraMap_mem' := fun z => by
        change f (MulOpposite.op (algebraMap ℂ (B ι) z)) ∈ C.alg
        rw [← MulOpposite.algebraMap_apply, AlgHomClass.commutes]
        exact C.alg.algebraMap_mem z
      star_mem' := fun ha => by
        change f (MulOpposite.op (star _)) ∈ C.alg
        rw [MulOpposite.op_star, map_star]
        exact C.alg.star_mem' ha }
  have hc : IsClosed (T : Set (B ι)) :=
    C.closed.preimage ((map_continuous f).comp MulOpposite.continuous_op)
  intro a ha
  exact closure_minimal (StarAlgebra.adjoin_le (S := T) h) hc ha

private def restrictRegularOpposite (f : (B Γ)ᵐᵒᵖ ≃⋆ₐ[ℂ] B Γ)
    (hf : ∀ a : Q.Elem, f (MulOpposite.op a.val) ∈ Qρ.set)
    (hg : ∀ b : Qρ.Elem, (f.symm b.val).unop ∈ Q.set) :
    Q.Elemᵐᵒᵖ ≃⋆ₐ[ℂ] Qρ.Elem where
  toFun a := ⟨f (MulOpposite.op a.unop.val), hf a.unop⟩
  invFun b := MulOpposite.op ⟨(f.symm b.val).unop, hg b⟩
  left_inv a := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    exact congrArg MulOpposite.unop (f.symm_apply_apply (MulOpposite.op a.unop.val))
  right_inv b := by
    apply Subtype.ext
    exact f.apply_symm_apply b.val
  map_mul' a b := by
    apply Subtype.ext
    exact map_mul f (MulOpposite.op a.unop.val) (MulOpposite.op b.unop.val)
  map_add' a b := by
    apply Subtype.ext
    exact map_add f (MulOpposite.op a.unop.val) (MulOpposite.op b.unop.val)
  map_star' a := by
    apply Subtype.ext
    exact map_star f (MulOpposite.op a.unop.val)
  map_smul' z a := by
    apply Subtype.ext
    change f (z • MulOpposite.op a.unop.val) = z • f (MulOpposite.op a.unop.val)
    exact map_smul f z (MulOpposite.op a.unop.val)

theorem opposite_regular :
    ∃ e : Q.Elemᵐᵒᵖ ≃⋆ₐ[ℂ] Qρ.Elem, ∀ g, e (MulOpposite.op (uΓ g)) = vΓ (g⁻¹) := by
  let f := regularOppositeEquiv
  have hf (a : Q.Elem) : f (MulOpposite.op a.val) ∈ Qρ.set := by
    apply closed_generated_preimage f _ Qρ _ _ a.property
    rintro _ ⟨g, rfl⟩
    rw [regularOppositeEquiv_generator]
    exact (regular_mem _).2
  let g : (B Γ)ᵐᵒᵖ ≃⋆ₐ[ℂ] B Γ :=
    { toFun := fun a => MulOpposite.unop (f.symm (MulOpposite.unop a))
      invFun := fun a => MulOpposite.op (f (MulOpposite.op a))
      left_inv := fun a => by simp
      right_inv := fun a => by simp
      map_mul' := fun a b => by simp
      map_add' := fun a b => by simp
      map_star' := fun a => by
        change (f.symm (star a.unop)).unop = star (f.symm a.unop).unop
        rw [map_star]
        rfl
      map_smul' := fun z a => by simp }
  have hg (b : Qρ.Elem) : (MulOpposite.unop (f.symm b.val)) ∈ Q.set := by
    change g (MulOpposite.op b.val) ∈ Q.set
    apply closed_generated_preimage g _ Q _ _ b.property
    rintro _ ⟨x, rfl⟩
    have hx : f (MulOpposite.op (leftReg Γ x⁻¹).val) = (rightReg Γ x).val := by
      simpa only [inv_inv] using regularOppositeEquiv_generator x⁻¹
    change (f.symm ((rightReg Γ) x).val).unop ∈ Q.set
    rw [← hx, f.symm_apply_apply]
    exact (regular_mem _).1
  refine ⟨restrictRegularOpposite f hf hg, ?_⟩
  intro x
  exact Subtype.ext (regularOppositeEquiv_generator x)
theorem exists_base_diagonal : ∃ π : Rep Γ (MaxIndex Q Qρ), ∀ g,
    (π g).val = maxOp (uΓ g) (vΓ g) := by
  have hu (g : Γ) : uΓ g ∈ unitary Q.Elem :=
    ⟨Subtype.ext (leftReg Γ g).property.1, Subtype.ext (leftReg Γ g).property.2⟩
  have hv (g : Γ) : vΓ g ∈ unitary Qρ.Elem :=
    ⟨Subtype.ext (rightReg Γ g).property.1, Subtype.ext (rightReg Γ g).property.2⟩
  have hum (g h : Γ) : uΓ (g*h) = uΓ g * uΓ h :=
    Subtype.ext (congrArg (fun w : unitary (B Γ) => w.val) (map_mul (leftReg Γ) g h))
  have hvm (g h : Γ) : vΓ (g*h) = vΓ g * vΓ h :=
    Subtype.ext (congrArg (fun w : unitary (B Γ) => w.val) (map_mul (rightReg Γ) g h))
  let U (g : Γ) (p : Pairs Q Qρ) : unitary (B (PairIndex Q Qρ)) :=
    ⟨p.first (uΓ g) * p.second (vΓ g),
      (unitary (B (PairIndex Q Qρ))).mul_mem
        ⟨by rw [← map_star, ← map_mul, (hu g).1, map_one],
         by rw [← map_star, ← map_mul, (hu g).2, map_one]⟩
        ⟨by rw [← map_star, ← map_mul, (hv g).1, map_one],
         by rw [← map_star, ← map_mul, (hv g).2, map_one]⟩⟩
  let w (g : Γ) : unitary (B (MaxIndex Q Qρ)) :=
    ⟨maxOp (uΓ g) (vΓ g), blockDiag_unitary (U g) (pair_bounded (uΓ g) (vΓ g))⟩
  have hw (g h : Γ) : w (g*h) = w g * w h := by
    apply Subtype.ext
    change maxOp (uΓ (g*h)) (vΓ (g*h)) = maxOp (uΓ g) (vΓ g) * maxOp (uΓ h) (vΓ h)
    have he : (fun p : Pairs Q Qρ =>
        (p.first (uΓ g) * p.second (vΓ g)) * (p.first (uΓ h) * p.second (vΓ h))) =
        fun p => p.first (uΓ (g*h)) * p.second (vΓ (g*h)) := by
      funext p
      rw [hum, hvm, map_mul, map_mul, mul_assoc, ← mul_assoc (p.second _),
        ← (p.commute (uΓ h) (vΓ g)).eq]
      simp only [mul_assoc]
    unfold maxOp
    rw [blockDiag_mul _ _ _ _ (he.symm ▸ pair_bounded (uΓ (g*h)) (vΓ (g*h)))]
    congr 1
    exact he.symm
  refine ⟨{ toFun := w, map_one' := ?_, map_mul' := hw }, fun _ => rfl⟩
  have h₁ : w 1 * w 1 = w 1 := by rw [← hw, one_mul]
  have h₂ := congrArg (fun u : unitary (B (MaxIndex Q Qρ)) => (w 1)⁻¹ * u) h₁
  simpa only [← mul_assoc, inv_mul_cancel, one_mul] using h₂

def baseProjection := invariantProjection exists_base_diagonal.choose

private theorem powers_tendsto {ι : Type} {S : Finset Γ} {ε : ℝ}
    (h : IsKazhdanPair S ε) (π : Rep Γ ι) :
    Tendsto (fun n : ℕ => average S π ^ n) atTop (𝓝 (invariantProjection π)) := by
  obtain ⟨q, hq, hb⟩ := uniform_spectral_gap h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (hb ι π)
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (by rw [abs_of_nonneg hq.1]; exact hq.2))

private theorem average_mem {ι : Type} (M : Alg ι) (S : Finset Γ) (π : Rep Γ ι)
    (h : ∀ g, (π g).val ∈ M.set) : average S π ∈ M.set := by
  apply M.alg.add_mem
  · exact M.alg.smul_mem (x := (1 : B ι)) M.alg.one_mem (↑(1/2 : ℝ) : ℂ)
  · exact M.alg.smul_mem
      (M.alg.sum_mem fun g _ =>
        M.alg.add_mem (h g) (M.alg.star_mem' (h g)))
      (↑(1/(4*S.card) : ℝ) : ℂ)

theorem baseProjection_mem : baseProjection ∈ (Q ⊗ₘ Qρ).set := by
  obtain ⟨S, ε, h⟩ := kazhdan_pair
  let M := Q ⊗ₘ Qρ
  have ha := average_mem M S exists_base_diagonal.choose
    (fun g => exists_base_diagonal.choose_spec g ▸ maxOp_mem (uΓ g) (vΓ g))
  exact M.closed.mem_of_tendsto (powers_tendsto h _) <|
    Eventually.of_forall fun n => M.alg.pow_mem ha n

private theorem tensor_left_one {ι κ : Type} : (1 : B ι) ⊗ₒ (1 : B κ) = 1 := by
  classical
  apply op_ext_coeff
  rintro ⟨i, k⟩ ⟨j, l⟩
  rw [tensor_coeff]
  change delta i j * delta k l = delta (i,k) (j,l)
  by_cases hij : j = i <;> by_cases hkl : l = k <;>
    simp [delta, lp.single_apply, Prod.mk.injEq, hij, hkl]

private def spatial_right {ι : Type} (D : Alg ι) : Q.Elem →⋆ₐ[ℂ] (D ⊗ₛ Q).Elem :=
  { toFun := spElem (1 : D.Elem)
    map_one' := Subtype.ext tensor_left_one
    map_mul' := fun a b => by
      apply Subtype.ext
      change (1 : B ι) ⊗ₒ (a.val * b.val) =
        ((1 : B ι) ⊗ₒ a.val) * ((1 : B ι) ⊗ₒ b.val)
      rw [tensor_mul, mul_one]
    map_zero' := by
      apply Subtype.ext
      change (1 : B ι) ⊗ₒ (0 : B Γ) = 0
      apply op_ext_coeff
      rintro ⟨i,k⟩ ⟨j,l⟩
      rw [tensor_coeff]
      simp
    map_add' := fun a b => by
      apply Subtype.ext
      change (1 : B ι) ⊗ₒ (a.val + b.val) = ((1 : B ι) ⊗ₒ a.val) + ((1 : B ι) ⊗ₒ b.val)
      apply op_ext_coeff
      rintro ⟨i,k⟩ ⟨j,l⟩
      simp only [ContinuousLinearMap.add_apply, lp.coeFn_add, Pi.add_apply, tensor_coeff, mul_add]
    commutes' := fun z => by
      apply Subtype.ext
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      change (1 : B ι) ⊗ₒ (z • (1 : B Γ)) = z • (1 : B (ι × Γ))
      rw [← tensor_left_one]
      apply op_ext_coeff
      rintro ⟨i,k⟩ ⟨j,l⟩
      simp only [ContinuousLinearMap.smul_apply, lp.coeFn_smul, Pi.smul_apply, tensor_coeff,
        smul_eq_mul, mul_left_comm]
    map_star' := fun a => by
      apply Subtype.ext
      change (1 : B ι) ⊗ₒ star a.val = star ((1 : B ι) ⊗ₒ a.val)
      rw [tensor_star, star_one] }

private def bundled_average {ι : Type} (M : Alg ι) (S : Finset Γ) (π : Rep Γ ι)
    (h : ∀ g, (π g).val ∈ M.set) : M.Elem :=
  ⟨average S π, average_mem M S π h⟩

private theorem bundled_average_eq {ι : Type} (M : Alg ι) (S : Finset Γ) (π : Rep Γ ι)
    (h : ∀ g, (π g).val ∈ M.set) :
    bundled_average M S π h = (↑(1/2 : ℝ) : ℂ) • (1 : M.Elem) +
      (↑(1/(4*S.card) : ℝ) : ℂ) • ∑ g ∈ S,
        ((⟨(π g).val, h g⟩ : M.Elem) + star ⟨(π g).val, h g⟩) := by
  let r : M.Elem := (↑(1/2 : ℝ) : ℂ) • (1 : M.Elem) +
    (↑(1/(4*S.card) : ℝ) : ℂ) • ∑ g ∈ S,
      ((⟨(π g).val, h g⟩ : M.Elem) + star ⟨(π g).val, h g⟩)
  change bundled_average M S π h = r
  apply Subtype.ext
  change average S π = M.alg.subtype r
  dsimp only [r]
  simp only [map_add, map_smul, map_one, map_sum, map_star]
  rfl

theorem projection_natural {ι : Type} (D : Alg ι) :
    ∃ f : (Q ⊗ₘ Qρ).Elem →⋆ₐ[ℂ] ((D ⊗ₛ Q) ⊗ₘ Qρ).Elem,
      (∀ a b, f (maxElem a b) = maxElem (spElem (1 : D.Elem) a) b) ∧
      f ⟨baseProjection, baseProjection_mem⟩ = kazhdanElem D := by
  obtain ⟨f, hf, _⟩ := max_functor (spatial_right D) (StarAlgHom.id ℂ Qρ.Elem)
  refine ⟨f, hf, ?_⟩
  obtain ⟨S, ε, h⟩ := kazhdan_pair
  let M := Q ⊗ₘ Qρ
  let N := (D ⊗ₛ Q) ⊗ₘ Qρ
  let π := exists_base_diagonal.choose
  let σ := diagonalRep D
  have hπ (g : Γ) : (π g).val ∈ M.set :=
    exists_base_diagonal.choose_spec g ▸ maxOp_mem (uΓ g) (vΓ g)
  have hσe (g : Γ) : (σ g).val = (diagElem D g).val := (diagonal_rep_exists D).choose_spec g
  have hσ (g : Γ) : (σ g).val ∈ N.set := hσe g ▸ (diagElem D g).property
  let a := bundled_average M S π hπ
  let b := bundled_average N S σ hσ
  have hab : f a = b := by
    change f (bundled_average M S π hπ) = bundled_average N S σ hσ
    rw [bundled_average_eq, bundled_average_eq, map_add, map_smul, map_smul, map_one, map_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro g _
    have he₁ : (⟨(π g).val, hπ g⟩ : M.Elem) = maxElem (uΓ g) (vΓ g) :=
      Subtype.ext (exists_base_diagonal.choose_spec g)
    have he₂ : (⟨(σ g).val, hσ g⟩ : N.Elem) = diagElem D g := Subtype.ext (hσe g)
    rw [he₁, he₂, map_add, map_star, hf]
    rfl
  have ha : Tendsto (fun n : ℕ => a^n) atTop (𝓝 (⟨baseProjection, baseProjection_mem⟩ : M.Elem)) :=
    tendsto_subtype_rng.2 (powers_tendsto h π)
  have hb : Tendsto (fun n : ℕ => b^n) atTop (𝓝 (kazhdanElem D)) :=
    tendsto_subtype_rng.2 (powers_tendsto h σ)
  have hc := (map_continuous f).continuousAt.tendsto.comp ha
  have he : (⇑f ∘ fun n : ℕ => a^n) = fun n : ℕ => b^n := by
    funext n
    change f (a^n) = b^n
    rw [map_pow, hab]
  rw [he] at hc
  exact tendsto_nhds_unique hc hb

end CloseCStarAlgebras
