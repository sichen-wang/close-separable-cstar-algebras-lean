module

public import CloseCStarAlgebras.Algebras.IdealApproximation
public import CloseCStarAlgebras.Algebras.NotIsomorphic
public import CloseCStarAlgebras.FreeGroup.Amenability

/-! # The bijections T_t

The unital linear bijections `deformationMap` from `F 0` onto `F t`, which are the identity on `I0`
and conjugation by `W t` on the amplified copy of `P 0`, their completely bounded distance from the
inclusions (Proposition 3.4), and the parts of Remark 3.5 that follow from them.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

open Filter
open scoped Pointwise
def ActsOnSplit {t : ℝ} (T : (F 0).Elem ≃ₗ[ℂ] (F t).Elem) :=
  ∀ (x : (F 0).Elem) (k : I0.Elem) (p : (P 0).Elem), x.val = k.val + amplifyP p.val →
    (T x).val = k.val + amplifyP (W t * p.val * star (W t))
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

private def amplifiedRep : B (G × G) →⋆ₐ[ℂ] B HIndex :=
  (conjEquiv (Equiv.prodAssoc G G ℕ)).toStarAlgHom.comp
    ((conjEquiv (Equiv.prodComm ℕ (G × G))).toStarAlgHom.comp (rightAmplification ℕ))

private theorem zero_twist : W 0 = 1 := by
  have hb : twistBlock 0 = fun _ => 1 := by
    funext x
    have hp : piDef 0 = leftReg G := by simp [piDef]
    rw [twistBlock, hp]
    exact Unitary.mul_star_self_of_mem (leftReg G x).property
  have h : ∀ (U : G → B G) (hU : UniformBound U), U = (fun _ => 1) →
      blockDiag U hU = 1 := by
    intro U hU he
    subst U
    exact block_one hU
  exact h _ _ hb

private theorem transport_generated {ι : Type*} (e : B ι ≃⋆ₐ[ℂ] B ι)
    (S T : Set (B ι)) (h : e '' S = T) :
    ∀ x ∈ (cstarGen S).set, e x ∈ (cstarGen T).set := by
  have he : Continuous (e : B ι → B ι) :=
    (NonUnitalStarAlgHom.isometry e.toStarAlgHom.toNonUnitalStarAlgHom e.injective).continuous
  have hle : (cstarGen S).alg ≤ (cstarGen T).alg.comap e.toStarAlgHom := by
    apply StarSubalgebra.topologicalClosure_minimal
    · refine StarAlgebra.adjoin_le ?_
      intro x hx
      change e x ∈ (cstarGen T).set
      apply StarSubalgebra.le_topologicalClosure
      exact StarAlgebra.subset_adjoin ℂ T (h ▸ Set.mem_image_of_mem e hx)
    · exact (cstarGen T).closed.preimage he
  exact fun x hx => hle hx

private theorem deformationUnitary {t : ℝ} (ht : t ∈ Set.Ico 0 1) :
    W t ∈ unitary _ ∧ (∀ g, W t * generator 0 g * star (W t) = generator t g) ∧
      ‖W t - 1‖ ≤ c t := by
  rcases ht.1.eq_or_lt with h | h
  · subst t
    rw [zero_twist]
    simp [c, r]
  · exact W_conjugates ⟨h, ht.2⟩

private def deformationEquiv {t : ℝ} (ht : t ∈ Set.Ico 0 1) :
    (P 0).Elem ≃⋆ₐ[ℂ] (P t).Elem := by
  let e := Unitary.conjStarAlgAut ℂ (B (G × G)) ⟨W t, (deformationUnitary ht).1⟩
  have he : e '' Set.range (generator 0) = Set.range (generator t) := by
    rw [← Set.range_comp]
    congr 1
    funext g
    exact (deformationUnitary ht).2.1 g
  have he' : e.symm '' Set.range (generator t) = Set.range (generator 0) := by
    rw [← he, Set.image_image]
    simp
  exact
    { toFun := fun p => ⟨e p.val, transport_generated e _ _ he p.val p.property⟩
      invFun := fun q => ⟨e.symm q.val, transport_generated e.symm _ _ he' q.val q.property⟩
      left_inv := fun p => Subtype.ext (e.symm_apply_apply p.val)
      right_inv := fun q => Subtype.ext (e.apply_symm_apply q.val)
      map_mul' := fun x y => Subtype.ext (map_mul e x.val y.val)
      map_add' := fun x y => Subtype.ext (map_add e x.val y.val)
      map_star' := fun x => Subtype.ext (map_star e x.val)
      map_smul' := fun a x => Subtype.ext (map_smul e a x.val) }

private def addSplit (a : ℝ) : I0.Elem × (P a).Elem →ₗ[ℂ] (F a).Elem where
  toFun kp := ⟨kp.1.val + amplifyP kp.2.val, by
    apply (F a).alg.add_mem
    · apply StarSubalgebra.le_topologicalClosure
      exact StarAlgebra.subset_adjoin ℂ _ (Or.inl kp.1.property)
    · apply StarSubalgebra.le_topologicalClosure
      exact StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨_, kp.2.property, rfl⟩)⟩
  map_add' x y := by
    apply Subtype.ext
    change x.1.val + y.1.val + amplifiedRep (x.2.val + y.2.val) =
      (x.1.val + amplifiedRep x.2.val) + (y.1.val + amplifiedRep y.2.val)
    rw [map_add]
    abel
  map_smul' a x := by
    apply Subtype.ext
    change a • x.1.val + amplifiedRep (a • x.2.val) = a • (x.1.val + amplifiedRep x.2.val)
    rw [map_smul, smul_add]

private def splitEquiv {a : ℝ} (ha : a ∈ Set.Ico 0 1) :
    (I0.Elem × (P a).Elem) ≃ₗ[ℂ] (F a).Elem :=
  LinearEquiv.ofBijective (addSplit a) (by
    constructor
    · intro x y h
      obtain ⟨kp, _, hu⟩ := decomposition ha (addSplit a x)
      exact (hu x rfl).trans (hu y (congrArg Subtype.val h)).symm
    · intro x
      obtain ⟨kp, hkp, _⟩ := decomposition ha x
      exact ⟨kp, Subtype.ext hkp.symm⟩)

theorem exists_splitMap {t : ℝ} (ht : t ∈ Set.Ico 0 1) :
    ∃ T : (F 0).Elem ≃ₗ[ℂ] (F t).Elem, ActsOnSplit T := by
  let e₀ := splitEquiv (show (0 : ℝ) ∈ Set.Ico 0 1 by norm_num)
  let e₁ := splitEquiv ht
  let e : (P 0).Elem ≃ₗ[ℂ] (P t).Elem := (deformationEquiv ht).toAlgEquiv.toLinearEquiv
  let T := e₀.symm.trans ((LinearEquiv.refl ℂ I0.Elem).prodCongr e |>.trans e₁)
  refine ⟨T, ?_⟩
  intro x k p hx
  have h : e₀ (k, p) = x := Subtype.ext hx.symm
  change (e₁ ((LinearEquiv.refl ℂ I0.Elem).prodCongr e (e₀.symm x))).val = _
  rw [← h, e₀.symm_apply_apply]
  rfl
def deformationMap {t : ℝ} (ht : t ∈ Set.Ico 0 1) := (exists_splitMap ht).choose
private theorem amp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℕ) (x : Matrix (Fin n) (Fin n) (Op E)) (v : Col n E) (i : Fin n) :
    (amp n x v) i = ∑ j, x i j (v j) :=
  (exists_amp n x).choose_spec v i

private theorem amp_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℕ) (x y : Matrix (Fin n) (Fin n) (Op E)) :
    amp n (fun i j => x i j - y i j) = amp n x - amp n y := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  change (amp n _ v) i = (amp n x v) i - (amp n y v) i
  rw [amp_apply n (fun i j => x i j - y i j) v i, amp_apply n x v i, amp_apply n y v i]
  simp only [sub_apply, Finset.sum_sub_distrib]

private theorem amp_real_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℕ) (a : ℝ) (x : Matrix (Fin n) (Fin n) (Op E)) :
    amp n (fun i j => a • x i j) = a • amp n x := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  change (amp n _ v) i = a • (amp n x v) i
  rw [amp_apply n (fun i j => a • x i j) v i, amp_apply n x v i]
  simp only [smul_apply, Finset.smul_sum]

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

private theorem amp_rep_norm_le {ι κ : Type*} (D : B ι →⋆ₐ[ℂ] B κ)
    (n : ℕ) (x : Matrix (Fin n) (Fin n) (B ι)) :
    ‖amp n (fun i j => D (x i j))‖ ≤ ‖amp n x‖ := by
  let X := CStarMatrix.ofMatrix x
  let Dn := CStarMatrix.mapₙₐ (n := Fin n) D.toNonUnitalStarAlgHom
  change ‖ampHom κ n (Dn X)‖ ≤ ‖ampHom ι n X‖
  rw [NonUnitalStarAlgHom.norm_map _ (ampHom_injective κ n),
    NonUnitalStarAlgHom.norm_map _ (ampHom_injective ι n)]
  exact NonUnitalStarAlgHom.norm_apply_le Dn X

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

private theorem diagonalAmp_sub_one {ι : Type*} (n : ℕ) (u : B ι) :
    diagonalAmp n u - 1 = diagonalAmp n (u - 1) := by
  ext1 v
  apply PiLp.ext
  intro i
  change (diagonalAmp n u v) i - v i = (diagonalAmp n (u - 1) v) i
  rw [diagonalAmp_apply, diagonalAmp_apply]
  rfl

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

private theorem matrix_conjugation_bound (w : B (G × G)) (hw : w ∈ unitary _)
    {d : ℝ} (hn : ‖w - 1‖ ≤ d) (n : ℕ) (p : Matrix (Fin n) (Fin n) (B (G × G))) :
    ‖amp n (fun i j => amplifyP (w * p i j * star w - p i j))‖ ≤
      (2*d) * ‖amp n p‖ := by
  let X := amp n p
  let U := diagonalAmp n w
  let V := diagonalAmp n (star w)
  have hv : ‖V‖ ≤ 1 := by
    refine (diagonalAmp_norm n _).trans ?_
    have hstar : ‖(star w : B (G × G))‖ = ‖w‖ := norm_star w
    have hu := CStarRing.norm_mul_coe_unitary (1 : B (G × G)) (⟨w, hw⟩ : unitary _)
    change ‖(1 : B (G × G)) * w‖ = ‖(1 : B (G × G))‖ at hu
    rw [one_mul] at hu
    exact hstar.le.trans (hu.le.trans ContinuousLinearMap.norm_id_le)
  have hU : ‖U - 1‖ ≤ d :=
    by
    rw [diagonalAmp_sub_one]
    exact (diagonalAmp_norm n _).trans hn
  have hV : ‖V - 1‖ ≤ d := by
    rw [diagonalAmp_sub_one]
    have he : (star w : B (G × G)) - 1 = star (w - 1) := by
      have hh := star_sub w (1 : B (G × G))
      rw [star_one] at hh
      exact hh.symm
    exact (diagonalAmp_norm n _).trans (by rw [he, norm_star (w - 1)]; exact hn)
  have h : ‖U*X*V - X‖ ≤ (2*d) * ‖X‖ := by
    have he : U*X*V - X = (U - 1)*X*V + X*(V - 1) := by noncomm_ring
    rw [he]
    calc
      _ ≤ ‖(U - 1)*X*V‖ + ‖X*(V - 1)‖ := norm_add_le _ _
      _ ≤ (‖U - 1‖ * ‖X‖) * ‖V‖ + ‖X‖ * ‖V - 1‖ :=
        add_le_add ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_mul_le _ _)
      _ ≤ (d * ‖X‖) * 1 + ‖X‖ * d :=
        add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right hU (norm_nonneg _)) hv
          (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans hU) (norm_nonneg _)))
          (mul_le_mul_of_nonneg_left hV (norm_nonneg _))
      _ = _ := by ring
  refine (amp_rep_norm_le amplifiedRep n (fun i j => w * p i j * star w - p i j)).trans ?_
  rw [amp_sub n (fun i j => w * p i j * star w) p, amp_conjugation]
  exact h

private theorem deformation_inverse_apply {t : ℝ} (ht : t ∈ Set.Ico 0 1)
    (y : (F t).Elem) (k : I0.Elem) (q : (P t).Elem) (hy : y.val = k.val + amplifyP q.val) :
    ((deformationMap ht).symm y).val =
      k.val + amplifyP (star (W t) * q.val * W t) := by
  let e := deformationEquiv ht
  let x := addSplit 0 (k, e.symm q)
  have hx : x.val = k.val + amplifyP (e.symm q).val := rfl
  have hT : deformationMap ht x = y := by
    apply Subtype.ext
    have h := (exists_splitMap ht).choose_spec x k (e.symm q) hx
    change (deformationMap ht x).val = _ at h
    rw [h, hy]
    have he : W t * (e.symm q).val * star (W t) = q.val :=
      congrArg Subtype.val (e.apply_symm_apply q)
    rw [he]
  rw [← hT, LinearEquiv.symm_apply_apply]
  rfl

/-- Proposition 3.4 with the constant `2 c t` in place of `8t`, for `0 ≤ t < 1`. -/
theorem deformation_bounds {t : ℝ} (ht : t ∈ Set.Ico 0 1) :
    ActsOnSplit (deformationMap ht) ∧ deformationMap ht 1 = 1 ∧
    NearInclusion (deformationMap ht) (2*c t) := by
  let T := deformationMap ht
  have hT : ActsOnSplit T := (exists_splitMap ht).choose_spec
  refine ⟨hT, ?_, ?_⟩
  · have h₁ : (1 : (F 0).Elem).val = (0 : I0.Elem).val + amplifyP (1 : (P 0).Elem).val := by
      change 1 = 0 + amplifiedRep 1
      rw [map_one, zero_add]
    apply Subtype.ext
    rw [hT 1 0 1 h₁]
    change 0 + amplifiedRep (W t * 1 * star (W t)) = 1
    rw [mul_one, Unitary.mul_star_self_of_mem (deformationUnitary ht).1, map_one, zero_add]
  · rw [NearInclusion]
    let h₀ : (0 : ℝ) ∈ Set.Ico 0 1 := by norm_num
    obtain ⟨q₀, _, _, hq₀, _, hcb₀⟩ := split_quotient h₀
    obtain ⟨q₁, _, _, hq₁, _, hcb₁⟩ := split_quotient ht
    have hu := deformationUnitary ht
    have hc : 0 ≤ 2*c t := mul_nonneg (by norm_num) ((norm_nonneg _).trans hu.2.2)
    refine ⟨⟨hc, ?_⟩, ⟨hc, ?_⟩⟩
    · intro n x
      have hd (i j : Fin n) : (T (x i j)).val - (x i j).val =
          amplifyP (W t * (q₀ (x i j)).val * star (W t) - (q₀ (x i j)).val) := by
        obtain ⟨⟨k,p⟩, hk, _⟩ := decomposition h₀ (x i j)
        rw [hT (x i j) k p hk, hq₀ _ k p hk]
        rw [show (x i j).val = k.val + amplifyP p.val from hk]
        change _ = amplifiedRep _
        rw [map_sub]
        abel
      let p : Fin n → Fin n → B (G × G) := fun i j => (q₀ (x i j)).val
      have he : (fun i j => (T (x i j)).val - (x i j).val) =
          (fun i j => amplifyP (W t * p i j * star (W t) - p i j)) :=
        funext fun i => funext (hd i)
      change ‖amp n (fun i j => (T (x i j)).val - (x i j).val)‖ ≤ _
      rw [he]
      have hp : ‖amp n p‖ ≤ ‖amp n (fun i j => (x i j).val)‖ := by
        simpa only [one_mul] using hcb₀.2 n x
      exact (matrix_conjugation_bound (W t) hu.1 hu.2.2 n p).trans
        (mul_le_mul_of_nonneg_left hp hc)
    · intro n y
      let p : Matrix (Fin n) (Fin n) (B (G × G)) := fun i j => (q₁ (y i j)).val
      have hd (i j : Fin n) : (T.symm (y i j)).val - (y i j).val =
          amplifyP (star (W t) * p i j * W t - p i j) := by
        obtain ⟨⟨k,q⟩, hk, _⟩ := decomposition ht (y i j)
        rw [deformation_inverse_apply ht (y i j) k q hk]
        have hqp : p i j = q.val := congrArg Subtype.val (hq₁ _ k q hk)
        rw [hqp, show (y i j).val = k.val + amplifyP q.val from hk]
        change _ = amplifiedRep _
        rw [map_sub]
        abel
      have he : (fun i j => (T.symm (y i j)).val - (y i j).val) =
          (fun i j => amplifyP (star (W t) * p i j * W t - p i j)) :=
        funext fun i => funext (hd i)
      change ‖amp n (fun i j => (T.symm (y i j)).val - (y i j).val)‖ ≤ _
      rw [he]
      have hu' : star (W t) ∈ unitary _ := Unitary.star_mem hu.1
      have hn : ‖star (W t) - 1‖ ≤ c t := by
        have h := star_sub (W t) (1 : B (G × G))
        rw [star_one] at h
        exact (congrArg norm h).symm.le.trans
          ((norm_star (W t - 1)).le.trans hu.2.2)
      have hb := matrix_conjugation_bound _ hu' hn n p
      rw [star_star] at hb
      refine hb.trans (mul_le_mul_of_nonneg_left ?_ hc)
      simpa only [one_mul] using hcb₁.2 n y
private def splitSection (a : ℝ) : (P a).Elem →⋆ₐ[ℂ] (F a).Elem where
  toFun p := addSplit a (0, p)
  map_zero' := by
    apply Subtype.ext
    change 0 + amplifiedRep 0 = 0
    rw [map_zero, zero_add]
  map_one' := by
    apply Subtype.ext
    change 0 + amplifiedRep 1 = 1
    rw [map_one, zero_add]
  map_add' p q := by
    apply Subtype.ext
    change 0 + amplifiedRep (p.val + q.val) =
      (0 + amplifiedRep p.val) + (0 + amplifiedRep q.val)
    simp only [zero_add, map_add]
  map_mul' p q := by
    apply Subtype.ext
    change 0 + amplifiedRep (p.val * q.val) =
      (0 + amplifiedRep p.val) * (0 + amplifiedRep q.val)
    simp only [zero_add, map_mul]
  map_star' p := by
    apply Subtype.ext
    change 0 + amplifiedRep (star p.val) = star (0 + amplifiedRep p.val)
    simp only [zero_add, map_star]
  commutes' z := by
    apply Subtype.ext
    change 0 + amplifiedRep (algebraMap ℂ (B (G × G)) z) = algebraMap ℂ (B HIndex) z
    simp only [zero_add, AlgHomClass.commutes]

private def cpOfStarHom {X Y : Type*} [CStarAlgebra X] [CStarAlgebra Y]
    (f : X →⋆ₐ[ℂ] Y) : CP X Y := by
  letI := CStarAlgebra.spectralOrder X
  letI := CStarAlgebra.spectralOrder Y
  letI := CStarAlgebra.spectralOrderedRing X
  letI := CStarAlgebra.spectralOrderedRing Y
  exact CompletelyPositiveMapClass.toCompletelyPositiveLinearMap f

private def cpComp {X Y Z : Type*} [NonUnitalCStarAlgebra X] [NonUnitalCStarAlgebra Y]
    [NonUnitalCStarAlgebra Z] (g : CP Y Z) (f : CP X Y) : CP X Z := by
  letI := CStarAlgebra.spectralOrder X
  letI := CStarAlgebra.spectralOrder Y
  letI := CStarAlgebra.spectralOrder Z
  letI := CStarAlgebra.spectralOrderedRing X
  letI := CStarAlgebra.spectralOrderedRing Y
  letI := CStarAlgebra.spectralOrderedRing Z
  exact
    { toLinearMap := (cpLinear g).comp (cpLinear f)
      map_cstarMatrix_nonneg' := fun k M hM =>
        g.map_cstarMatrix_nonneg' k (M.map (cpLinear f)) (f.map_cstarMatrix_nonneg' k M hM) }

private theorem nuclear_of_retract {S : Alg ι} {C : Alg κ}
    (q : S.Elem →⋆ₐ[ℂ] C.Elem) (s : C.Elem →⋆ₐ[ℂ] S.Elem)
    (h : ∀ x : C.Elem, q (s x) = x) (hS : IsNuclear S) : IsNuclear C := by
  classical
  intro F ε hε
  obtain ⟨n, φ, ψ, hφ, hψ, ha⟩ := hS (F.image s) ε hε
  refine ⟨n, cpComp φ (cpOfStarHom s), cpComp (cpOfStarHom q) ψ, ?_, ?_, ?_⟩
  · intro x
    change ‖cpLinear φ (s x)‖ ≤ ‖x‖
    exact (hφ (s x)).trans (NonUnitalStarAlgHom.norm_apply_le s.toNonUnitalStarAlgHom x)
  · intro y
    change ‖q (cpLinear ψ y)‖ ≤ ‖y‖
    exact (NonUnitalStarAlgHom.norm_apply_le q.toNonUnitalStarAlgHom _).trans (hψ y)
  · intro x hx
    change ‖q (cpLinear ψ (cpLinear φ (s x))) - x‖ < ε
    have he : q (cpLinear ψ (cpLinear φ (s x))) - x =
        q (cpLinear ψ (cpLinear φ (s x)) - s x) := by rw [map_sub, h]
    rw [he]
    exact (NonUnitalStarAlgHom.norm_apply_le q.toNonUnitalStarAlgHom _).trans_lt
      (ha (s x) (Finset.mem_image_of_mem s hx))

private theorem F_nonnuclear {a : ℝ} (ha : a ∈ Set.Ico 0 1) : ¬ IsNuclear (F a) := by
  intro hn
  obtain ⟨q, _, _, hq, ⟨e⟩, _⟩ := split_quotient ha
  have hqs (p : (P a).Elem) : q (splitSection a p) = p := by
    apply hq _ 0 p
    rfl
  have hA : IsNuclear A := nuclear_of_retract
    (e.toStarAlgHom.comp q) ((splitSection a).comp e.symm.toStarAlgHom)
    (fun x => by change e (q (splitSection a (e.symm x))) = x; rw [hqs, e.apply_symm_apply]) hn
  exact free_nonamenable (nuclear_amenable G hA)

private theorem starHom_cb {ι κ : Type*} {D : Alg ι} {C : Alg κ} (q : D.Elem →⋆ₐ[ℂ] C.Elem) :
    CBBound (X := D.set) (fun x => (q x).val) 1 := by
  refine ⟨zero_le_one, ?_⟩
  intro n x
  rw [one_mul]
  let _ : PartialOrder D.Elem := CStarAlgebra.spectralOrder _
  let _ : PartialOrder C.Elem := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing D.Elem := CStarAlgebra.spectralOrderedRing _
  let _ : StarOrderedRing C.Elem := CStarAlgebra.spectralOrderedRing _
  let X : CStarMatrix (Fin n) (Fin n) D.Elem := CStarMatrix.ofMatrix x
  let iD := CStarMatrix.mapₙₐ (n := Fin n) D.alg.subtype.toNonUnitalStarAlgHom
  let iC := CStarMatrix.mapₙₐ (n := Fin n) C.alg.subtype.toNonUnitalStarAlgHom
  let Q := CStarMatrix.mapₙₐ (n := Fin n) q.toNonUnitalStarAlgHom
  have hD : Function.Injective ((ampHom ι n).comp iD) := by
    apply (ampHom_injective ι n).comp
    intro M N h
    ext1 i j
    exact Subtype.ext (congrArg (fun Y : CStarMatrix (Fin n) (Fin n) (B ι) => Y i j) h)
  have hC : Function.Injective ((ampHom κ n).comp iC) := by
    apply (ampHom_injective κ n).comp
    intro M N h
    ext1 i j
    exact Subtype.ext (congrArg (fun Y : CStarMatrix (Fin n) (Fin n) (B κ) => Y i j) h)
  change ‖((ampHom κ n).comp iC) (Q X)‖ ≤ ‖((ampHom ι n).comp iD) X‖
  rw [NonUnitalStarAlgHom.norm_map _ hD, NonUnitalStarAlgHom.norm_map _ hC]
  exact NonUnitalStarAlgHom.norm_apply_le Q X

private theorem cmap_of_iso {D : Alg ι} {C : Alg κ}
    (e : D.Elem ≃⋆ₐ[ℂ] C.Elem) (hD : HasCMAP D.forget) : HasCMAP C.forget := by
  classical
  intro S ε hε
  change Finset C.Elem at S
  let f : D.Elem ≃ₗ[ℂ] C.Elem := e.toAlgEquiv.toLinearEquiv
  obtain ⟨φ,hφdim,hφcb,hφ⟩ := hD (S.image e.symm) ε hε
  let φ' : D.Elem →ₗ[ℂ] D.Elem := φ
  let ψ : C.Elem →ₗ[ℂ] C.Elem := f.toLinearMap.comp (φ'.comp f.symm.toLinearMap)
  have hcb₁ := starHom_cb e.toStarAlgHom
  have hcb₂ := starHom_cb e.symm.toStarAlgHom
  refine ⟨ψ, ?_, ?_, ?_⟩
  · letI : FiniteDimensional ℂ (LinearMap.range φ) := hφdim
    let g : LinearMap.range φ →ₗ[ℂ] C.Elem := f.toLinearMap.comp (LinearMap.range φ).subtype
    have hle : LinearMap.range ψ ≤ LinearMap.range g := by
      rintro _ ⟨x,rfl⟩
      exact ⟨⟨φ (e.symm x), ⟨e.symm x,rfl⟩⟩,rfl⟩
    have hg : FiniteDimensional ℂ (LinearMap.range g) := LinearMap.finiteDimensional_range g
    exact FiniteDimensional.of_injective
      (Submodule.inclusion hle : LinearMap.range ψ →ₗ[ℂ] LinearMap.range g)
      (Submodule.inclusion_injective hle)
  · refine ⟨zero_le_one, ?_⟩
    intro n x
    change Matrix (Fin n) (Fin n) C.Elem at x
    let y : Fin n → Fin n → D.Elem := fun i j => e.symm (x i j)
    let z : Fin n → Fin n → D.Elem := fun i j => φ' (y i j)
    have h₁ : ‖amp n (fun i j => (e (z i j)).val)‖ ≤ ‖amp n (fun i j => (z i j).val)‖ :=
      (hcb₁.2 n z).trans_eq (one_mul _)
    have h₂ : ‖amp n (fun i j => (z i j).val)‖ ≤ ‖amp n (fun i j => (y i j).val)‖ :=
      (hφcb.2 n y).trans_eq (one_mul _)
    have h₃ : ‖amp n (fun i j => (y i j).val)‖ ≤ ‖amp n (fun i j => (x i j).val)‖ :=
      (hcb₂.2 n x).trans_eq (one_mul _)
    change ‖amp n (fun i j => (e (z i j)).val)‖ ≤ 1 * ‖amp n (fun i j => (x i j).val)‖
    rw [one_mul]
    exact h₁.trans (h₂.trans h₃)
  · intro x hx
    change C.Elem at x
    have h : ‖φ' (e.symm x) - e.symm x‖ < ε :=
      hφ (e.symm x) (Finset.mem_image_of_mem e.symm hx)
    change ‖e (φ' (e.symm x)) - x‖ < ε
    have he : e (φ' (e.symm x)) - x = e (φ' (e.symm x) - e.symm x) := by
      rw [map_sub e, e.apply_symm_apply]
    rw [he]
    exact (NonUnitalStarAlgHom.norm_map e.toStarAlgHom.toNonUnitalStarAlgHom e.injective _).trans_lt h

private theorem amplifiedRep_injective :
    Function.Injective (amplifiedRep : B (G × G) → B HIndex) := by
  have hNorm (x : B (G × G)) : ‖amplifiedRep x‖ = ‖x‖ := by
    change ‖conjEquiv (Equiv.prodAssoc G G ℕ)
      (conjEquiv (Equiv.prodComm ℕ (G × G)) (rightLeg ℕ x))‖ = _
    rw [StarAlgEquiv.norm_map, StarAlgEquiv.norm_map]
    exact (norm_blockDiag (fun _ : ℕ => x) ⟨‖x‖, fun _ => le_rfl⟩).trans ciSup_const
  exact (AddMonoidHomClass.isometry_of_norm amplifiedRep hNorm).injective

private theorem cmap_of_split {a : ℝ} (ha : a ∈ Set.Ico 0 1) (hI0 : HasCMAP I0) :
    HasCMAP (F a).forget := by
  let f := amplifiedRep.comp (P a).alg.subtype
  have hf : Function.Injective f := amplifiedRep_injective.comp Subtype.val_injective
  let C : Alg HIndex :=
    ⟨f.range, (NonUnitalStarAlgHom.isometry f.toNonUnitalStarAlgHom hf).isClosedEmbedding.isClosed_range⟩
  have hC : C.set = amplifyP '' (P a).set := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨p.val,p.property,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,hp⟩,rfl⟩
  have hI := (ideals_F ha I0.set).mpr (Or.inr (Or.inl rfl))
  have hsum : (F a).set = I0.set + C.set := by
    rw [hC]
    ext x
    constructor
    · intro hx
      obtain ⟨⟨k,p⟩, h, _⟩ := decomposition ha ⟨x,hx⟩
      exact ⟨k.val,k.property,amplifyP p.val,⟨p.val,p.property,rfl⟩,h.symm⟩
    · rintro ⟨k,hk,_,⟨p,hp,rfl⟩,rfl⟩
      exact (addSplit a (⟨k,hk⟩,⟨p,hp⟩)).property
  have hdisj : I0.set ∩ C.set = {0} := by rw [hC, amplified_disjoint ha]
  obtain ⟨_, _, _, _, ⟨e⟩, _⟩ := split_quotient ha
  have hCM : HasCMAP C.forget :=
    cmap_of_iso (e.symm.trans (StarAlgEquiv.ofInjective f hf)) deCanniereHaagerup
  exact split_cmap (F a) C I0 hI hsum hdisj hI0 hCM

/-- Remark 3.5, the algebras `F a` are not nuclear and have the completely bounded approximation
property with constant one. -/
theorem F_approximation {a : ℝ} (ha : a ∈ Set.Ico 0 1) :
    ¬ IsNuclear (F a) ∧ HasCMAP (F a).forget := by
  exact ⟨F_nonnuclear ha, cmap_of_split ha ideal_quotient_approximation.1⟩
private theorem norm_of_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x y : Op E) {η : ℝ} (h : ‖y - x‖ ≤ η * ‖x‖) :
    ‖y‖ ≤ (1 + η) * ‖x‖ := by
  calc
    ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
    _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
    _ ≤ (1 + η) * ‖x‖ := by linarith [add_mul 1 η ‖x‖]

private theorem rescale_of_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x y : Op E) {η : ℝ} (hη : 0 ≤ η) (hx : ‖x‖ ≤ 1)
    (h : ‖y - x‖ ≤ η * ‖x‖) :
    ‖(1 + η)⁻¹ • y‖ ≤ 1 ∧ ‖x - (1 + η)⁻¹ • y‖ ≤ 2 * η := by
  have hpos : 0 < 1 + η := by positivity
  have hy : ‖y‖ ≤ 1 + η := (norm_of_near x y h).trans
    (mul_le_of_le_one_right hpos.le hx)
  have hy' : ‖(1 + η)⁻¹ • y‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hpos.le)).trans_eq
      (inv_mul_cancel₀ hpos.ne')
  refine ⟨hy', ?_⟩
  have hy_sub : y - (1 + η)⁻¹ • y = η • ((1 + η)⁻¹ • y) := by
    calc
      y - (1 + η)⁻¹ • y = ((1 : ℝ) - (1 + η)⁻¹) • y := by rw [sub_smul, one_smul]
      _ = η • ((1 + η)⁻¹ • y) := by rw [smul_smul]; congr 1; field_simp; ring
  calc
    ‖x - (1 + η)⁻¹ • y‖ = ‖(x - y) + (y - (1 + η)⁻¹ • y)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ ‖x-y‖ + ‖y - (1 + η)⁻¹ • y‖ := norm_add_le _ _
    _ ≤ 2 * η := by
      rw [hy_sub, norm_smul, Real.norm_of_nonneg hη, norm_sub_rev]
      linarith [h.trans (mul_le_of_le_one_right hη hx), mul_le_of_le_one_right hη hy']

private theorem cb_norm_of_near {S C : Alg HIndex} (f : S.Elem → C.Elem)
    {η : ℝ} (h : CBBound (X := S.set) (fun x => (f x).val - x.val) η) :
    CBBound (X := S.set) (fun x => (f x).val) (1 + η) := by
  refine ⟨add_nonneg zero_le_one h.1, ?_⟩
  intro n x
  have h' := h.2 n x
  rw [amp_sub n (fun i j => (f (x i j)).val) (fun i j => (x i j).val)] at h'
  exact norm_of_near _ _ h'

private theorem approximate_matrix_ball {S C : Alg HIndex} (f : S.Elem → C.Elem)
    {η : ℝ} (hη : 0 ≤ η)
    (h : CBBound (X := S.set) (fun x => (f x).val - x.val) η)
    (n : ℕ) {X : Op (Col n (L2 HIndex))}
    (hX : X ∈ Mn n S.set ∩ Metric.closedBall 0 1) :
    ∃ Y ∈ Mn n C.set ∩ Metric.closedBall 0 1, dist X Y ≤ 2 * η := by
  obtain ⟨⟨x, hx, rfl⟩, hball⟩ := hX
  let p : Matrix (Fin n) (Fin n) S.Elem := fun i j => ⟨x i j, hx i j⟩
  let y : Fin n → Fin n → B HIndex := fun i j => (f (p i j)).val
  let a : ℝ := (1 + η)⁻¹
  have h' := h.2 n p
  change ‖amp n (fun i j => y i j - x i j)‖ ≤ η * ‖amp n x‖ at h'
  rw [amp_sub n y x] at h'
  have hball' : ‖amp n x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hball
  obtain ⟨hy, hxy⟩ := rescale_of_near (amp n x) (amp n y) hη hball' h'
  let y' : Matrix (Fin n) (Fin n) (B HIndex) := fun i j => a • y i j
  have hy' : amp n y' = a • amp n y := amp_real_smul n a y
  refine ⟨amp n y', ⟨⟨y', ?_, rfl⟩, ?_⟩, ?_⟩
  · intro i j
    change a • y i j ∈ C.set
    exact (algebraMap_smul ℂ a (y i j)) ▸
      C.alg.smul_mem (f (p i j)).property (algebraMap ℝ ℂ a)
  · rw [Metric.mem_closedBall, dist_zero_right, hy']
    exact hy
  · rw [dist_eq_norm, hy']
    exact hxy

/-- Remark 3.5, the distances between `F 0` and `F t` with the constant `c t`. -/
theorem F_distances {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    dKKcb (F 0).set (F t).set ≤ 4*c t ∧
    dcbLE (F 0) (F t) ((1+2*c t)^2) ∧ ¬ IsIso (F 0) (F t) := by
  let h₀ : t ∈ Set.Ico 0 1 := ⟨ht.1.le, ht.2⟩
  let T := deformationMap h₀
  obtain ⟨hT, hTinv⟩ := (deformation_bounds h₀).2.2
  have hη : 0 ≤ 2 * c t := mul_nonneg (by norm_num)
    ((norm_nonneg _).trans (W_conjugates ht).2.2)
  refine ⟨?_, ?_, F_not_iso ht⟩
  · apply ciSup_le
    intro n
    unfold dKK
    have hh := Metric.hausdorffDist_le_of_mem_dist (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hη)
      (fun _ hx => approximate_matrix_ball T hη hT n hx)
      (fun _ hy => approximate_matrix_ball T.symm hη hTinv n hy)
    convert hh using 1
    ring
  · intro ε hε
    refine ⟨T, 1 + 2*c t, 1 + 2*c t, by linarith, by linarith,
      cb_norm_of_near T hT, cb_norm_of_near T.symm hTinv, ?_⟩
    rw [← pow_two]
    linarith
/-- Remark 3.5, `F t` tends to `F 0` in completely bounded Kadison–Kastler distance, and no
completely bounded Banach–Mazur radius around `F 0` forces isomorphism. -/
theorem F_no_radius :
    Tendsto (fun t => dKKcb (F 0).set (F t).set) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    ∀ ε : ℝ, 0 < ε → ∃ t ∈ Set.Ioo 0 1, ∃ b < 1+ε,
      dcbLE (F 0) (F t) b ∧ ¬ IsIso (F 0) (F t) := by
  have hmem : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioo (0 : ℝ) 1 := by
    have h₁ : Set.Iio (1 : ℝ) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, h₁] with t ht₀ ht₁
    exact ⟨ht₀, ht₁⟩
  constructor
  · have hlim : Tendsto (fun t => 4 * c t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa only [mul_zero] using deformation_constant.2.const_mul (4 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · exact Eventually.of_forall fun t => Real.iSup_nonneg fun _ => Metric.hausdorffDist_nonneg
    · exact hmem.mono fun _ ht => (F_distances ht).1
  · intro ε hε
    have hlim : Tendsto (fun t => (1 + 2 * c t)^2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa only [mul_zero, add_zero, one_pow] using
        ((deformation_constant.2.const_mul (2 : ℝ)).const_add 1).pow 2
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        t ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 + 2*c t)^2 < 1+ε :=
      hmem.and (hlim.eventually_lt_const (by linarith))
    obtain ⟨t, ht, hlt⟩ := hev.exists
    exact ⟨t, ht, _, hlt, (F_distances ht).2⟩

/-- Proposition 3.4. -/
theorem T_bounds {t : ℝ} (ht : t ∈ Set.Icc 0 (1/2)) :
    ∃ T : (F 0).Elem ≃ₗ[ℂ] (F t).Elem, ActsOnSplit T ∧ T 1 = 1 ∧ NearInclusion T (8 * t) := by
  have ht' : t ∈ Set.Ico 0 1 := ⟨ht.1, ht.2.trans_lt (by norm_num)⟩
  have hle : 2 * c t ≤ 8 * t := by linarith [c_le_four_mul ht]
  obtain ⟨hsplit, hone, hnear⟩ := deformation_bounds ht'
  have widen {X : Set (B HIndex)} {f : X → B HIndex}
      (hf : CBBound f (2 * c t)) : CBBound f (8 * t) := by
    refine ⟨hf.1.trans hle, fun n x => ?_⟩
    exact (hf.2 n x).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  exact ⟨deformationMap ht', hsplit, hone, widen hnear.1, widen hnear.2⟩

end CloseCStarAlgebras
