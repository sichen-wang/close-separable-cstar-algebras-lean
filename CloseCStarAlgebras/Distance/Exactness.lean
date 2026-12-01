module

public import CloseCStarAlgebras.Axioms
public import CloseCStarAlgebras.MaxTensor.Matrix

/-! # Exactness

Exactness passes to countable representations, isomorphic algebras, subalgebras, unitizations by
compact operators, matrix algebras and the unitized c₀-sums of Section 5.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

open Filter
open scoped ComplexOrder ENNReal InnerProductSpace Topology

variable {ι κ : Type}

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

private theorem nuclear_precomp {X Y Z : Type*} [CStarAlgebra X] [CStarAlgebra Y]
    [CStarAlgebra Z] {g : Y → Z} (hg : NuclearMap g) (f : X →⋆ₐ[ℂ] Y)
    (hf : Function.Injective f) : NuclearMap (g ∘ f) := by
  classical
  intro F ε hε
  obtain ⟨n, φ, ψ, hφ, hψ, happrox⟩ := hg (F.image f) ε hε
  refine ⟨n, cpComp φ (cpOfStarHom f), ψ, ?_, hψ, ?_⟩
  · intro x
    change ‖cpLinear φ (f x)‖ ≤ ‖x‖
    exact (hφ (f x)).trans_eq (NonUnitalStarAlgHom.norm_map f hf x)
  · intro x hx
    exact happrox (f x) (Finset.mem_image_of_mem f hx)

private theorem exact_of_embedding {S : Alg ι} {C : Alg κ} (f : S.Elem →⋆ₐ[ℂ] C.Elem)
    (hf : Function.Injective f) (he : IsExact C) : IsExact S := by
  obtain ⟨μ, π, hπ, hn⟩ := he
  exact ⟨μ, π.comp f, hπ.comp hf, nuclear_precomp hn f hf⟩

private theorem extend_normed_functional {X Y : Type*} [CStarAlgebra X] [CStarAlgebra Y]
    (j : X →⋆ₐ[ℂ] Y) (hj : Function.Injective j) (f : X →L[ℂ] ℂ)
    (hf : ((‖f‖ : ℝ) : ℂ) = f 1) :
    ∃ g : Y →L[ℂ] ℂ, ((‖g‖ : ℝ) : ℂ) = g 1 ∧ ∀ x, g (j x) = f x := by
  let i : X →ₗᵢ[ℂ] Y :=
    ⟨j.toAlgHom.toLinearMap, NonUnitalStarAlgHom.norm_map j hj⟩
  let e := i.equivRange
  let F := f.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hF : ‖F‖ = ‖f‖ :=
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv f e.symm
  obtain ⟨g, hg, hnorm⟩ := exists_extension_norm_eq (LinearMap.range i.toLinearMap) F
  have hrest (x : X) : g (j x) = f x := by
    have h := hg (e x)
    change g (j x) = f (e.symm (e x)) at h
    simpa only [e.symm_apply_apply] using h
  refine ⟨g, ?_, hrest⟩
  rw [hnorm, hF, hf, ← hrest 1, map_one]

private def matrixStarHom {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] (n : ℕ)
    (f : A →⋆ₐ[ℂ] B) : CStarMatrix (Fin n) (Fin n) A →⋆ₐ[ℂ] CStarMatrix (Fin n) (Fin n) B := by
  let g := CStarMatrix.mapₙₐ (n := Fin n) (NonUnitalStarAlgHom.ofClass f)
  have hg₁ : g 1 = 1 := by
    ext i j
    change f ((1 : CStarMatrix (Fin n) (Fin n) A) i j) = _
    by_cases hij : i = j
    · subst j
      simp only [CStarMatrix.one_apply_eq, map_one]
    · simp only [CStarMatrix.one_apply_ne hij, map_zero]
  let gLin : CStarMatrix (Fin n) (Fin n) A →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) B := g
  let gAlg : CStarMatrix (Fin n) (Fin n) A →ₐ[ℂ] CStarMatrix (Fin n) (Fin n) B :=
    AlgHom.ofLinearMap gLin hg₁ (fun x y => map_mul g x y)
  exact { gAlg with map_star' := fun x => map_star g x }

private theorem matrixStarHom_injective {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (n : ℕ) (f : A →⋆ₐ[ℂ] B) (hf : Function.Injective f) :
    Function.Injective (matrixStarHom n f) := by
  intro x y h
  ext i j
  have h' := congrArg (fun M : CStarMatrix (Fin n) (Fin n) B => M i j) h
  change f (x i j) = f (y i j) at h'
  exact hf h'

private def choiFunctional {A : Type*} [CStarAlgebra A] {n : ℕ}
    (f : A →ₗ[ℂ] Mat n) : CStarMatrix (Fin n) (Fin n) A →ₗ[ℂ] ℂ where
  toFun M := ∑ i, ∑ j, f (M i j) i j
  map_add' M N := by simp [map_add, Finset.sum_add_distrib]
  map_smul' r M := by simp [map_smul, Finset.mul_sum]

private theorem cstarMat_sum_apply {A I J T : Type*} [AddCommMonoid A]
    (s : Finset T) (f : T → CStarMatrix I J A) (i : I) (j : J) :
    (∑ t ∈ s, f t) i j = ∑ t ∈ s, f t i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert t s ht ih => simp [Finset.sum_insert ht, ih]

private theorem diagonalVector_nonneg {n : ℕ}
    (M : CStarMatrix (Fin n) (Fin n) (Mat n)) (hM : 0 ≤ M) :
    0 ≤ ∑ i, ∑ j, M i j i j := by
  suffices ∀ R : CStarMatrix (Fin n) (Fin n) (Mat n),
      0 ≤ ∑ i, ∑ j, (star R * R) i j i j by
    refine AddSubmonoid.closure_induction ?_ ?_ ?_ (StarOrderedRing.nonneg_iff.mp hM)
    · rintro _ ⟨R,rfl⟩
      exact this R
    · simp
    · intro x y _ _ hx hy
      simpa [Finset.sum_add_distrib] using add_nonneg hx hy
  intro R
  let term (p q : Fin n × Fin n) := star (R q.1 p.1 q.2 p.1) * R q.1 p.2 q.2 p.2
  calc
    0 ≤ ∑ q : Fin n × Fin n, star (∑ i, R q.1 i q.2 i) * (∑ i, R q.1 i q.2 i) :=
      Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _
    _ = ∑ q : Fin n × Fin n, ∑ p : Fin n × Fin n, term p q := by
      apply Finset.sum_congr rfl
      intro q _
      rw [Fintype.sum_prod_type, star_sum, Finset.sum_mul]
      simp only [term, Finset.mul_sum]
    _ = ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n, term p q := Finset.sum_comm
    _ = _ := by
      simp only [Fintype.sum_prod_type, CStarMatrix.mul_apply, CStarMatrix.star_apply,
        cstarMat_sum_apply, term]

private theorem choiFunctional_nonneg {A : Type*} [CStarAlgebra A] {n : ℕ} (f : CP A (Mat n)) :
    letI := CStarAlgebra.spectralOrder A
    letI := CStarAlgebra.spectralOrderedRing A
    ∀ M : CStarMatrix (Fin n) (Fin n) A, 0 ≤ M → 0 ≤ choiFunctional (cpLinear f) M := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  intro M hM
  exact diagonalVector_nonneg (M.map (cpLinear f)) (f.map_cstarMatrix_nonneg' n M hM)

private theorem extend_choiFunctional {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {n : ℕ} (j : A →⋆ₐ[ℂ] B) (hj : Function.Injective j) (f : CP A (Mat n)) :
    letI := CStarAlgebra.spectralOrder B
    letI := CStarAlgebra.spectralOrderedRing B
    ∃ G : CStarMatrix (Fin n) (Fin n) B →L[ℂ] ℂ,
      Monotone G ∧ ∀ M, G (matrixStarHom n j M) = choiFunctional (cpLinear f) M := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  let := CStarAlgebra.spectralOrder B
  let := CStarAlgebra.spectralOrderedRing B
  let F := choiFunctional (cpLinear f)
  have hF : Monotone F := (monotone_iff_map_nonneg F).mpr (choiFunctional_nonneg f)
  let posF : CStarMatrix (Fin n) (Fin n) A →ₚ[ℂ] ℂ := { __ := F, monotone' := hF }
  let L : CStarMatrix (Fin n) (Fin n) A →L[ℂ] ℂ := ⟨F, map_continuous posF⟩
  have hL : Monotone L := hF
  obtain ⟨G,hG,hrest⟩ := extend_normed_functional (matrixStarHom n j)
    (matrixStarHom_injective n j hj) L (ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mp hL)
  exact ⟨G, ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mpr hG, hrest⟩

private def singleCStar {A : Type*} [AddCommMonoid A] [Module ℂ A] {n : ℕ}
    (i j : Fin n) : A →ₗ[ℂ] CStarMatrix (Fin n) (Fin n) A :=
  CStarMatrix.ofMatrixₗ.comp (Matrix.singleLinearMap ℂ i j)

private theorem matrixStarHom_single {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {n : ℕ} (j : A →⋆ₐ[ℂ] B) (i k : Fin n) (a : A) :
    matrixStarHom n j (singleCStar i k a) = singleCStar i k (j a) := by
  ext s t
  change j (Matrix.single i k a s t) = Matrix.single i k (j a) s t
  by_cases h : i = s ∧ k = t <;> simp [h]

private theorem choiFunctional_single {A : Type*} [CStarAlgebra A] {n : ℕ}
    (f : A →ₗ[ℂ] Mat n) (i j : Fin n) (a : A) :
    choiFunctional f (singleCStar i j a) = f a i j := by
  change (∑ k, ∑ l, f (Matrix.single i j a k l) k l) = _
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

private def recoverChoiLinear {B : Type*} [CStarAlgebra B] {n : ℕ}
    (G : CStarMatrix (Fin n) (Fin n) B →ₗ[ℂ] ℂ) : B →ₗ[ℂ] Mat n where
  toFun x := CStarMatrix.ofMatrix fun i j => G (singleCStar i j x)
  map_add' x y := by
    ext i j
    change G (singleCStar i j (x+y)) = G (singleCStar i j x) + G (singleCStar i j y)
    simp
  map_smul' r x := by
    ext i j
    change G (singleCStar i j (r • x)) = r • G (singleCStar i j x)
    simp

private theorem recoverChoi_agrees {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {n : ℕ}
    (j : A →⋆ₐ[ℂ] B) (f : A →ₗ[ℂ] Mat n)
    (G : CStarMatrix (Fin n) (Fin n) B →ₗ[ℂ] ℂ)
    (hG : ∀ M, G (matrixStarHom n j M) = choiFunctional f M) (a : A) :
    recoverChoiLinear G (j a) = f a := by
  ext i k
  change G (singleCStar i k (j a)) = f a i k
  rw [← matrixStarHom_single, hG, choiFunctional_single]

private def flattenMat (k n : ℕ) :
    CStarMatrix (Fin k) (Fin k) (Mat n) ≃⋆ₐ[ℂ]
      Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ := by
  let e : CStarMatrix (Fin k) (Fin k) (Mat n) ≃ₐ[ℂ]
      Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ :=
    Matrix.compAlgEquiv (Fin k) (Fin n) ℂ ℂ
  exact { e.toRingEquiv with
    map_smul' := fun r a => map_smul e r a
    map_star' := fun _ => rfl }

private theorem rectangular_gram_nonneg {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {k n : ℕ} (S : Matrix (Fin k) (Fin n) A) :
    0 ≤ CStarMatrix.ofMatrix (S.conjTranspose * S) := by
  cases n with
  | zero =>
    have h : CStarMatrix.ofMatrix (S.conjTranspose * S) = 0 := by
      ext i
      exact Fin.elim0 i
    rw [h]
  | succ n =>
    let Z (p : Fin k) : CStarMatrix (Fin (n+1)) (Fin (n+1)) A :=
      CStarMatrix.ofMatrix (Matrix.of fun q j => if q = 0 then S p j else 0)
    have he : CStarMatrix.ofMatrix (S.conjTranspose * S) = ∑ p : Fin k, star (Z p) * Z p := by
      ext i j
      simp only [CStarMatrix.ofMatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        cstarMat_sum_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_eq_single (0 : Fin (n+1))]
      · simp [Z, CStarMatrix.ofMatrix_apply]
      · intro q _ hq
        simp [Z, CStarMatrix.ofMatrix_apply, hq]
      · simp
    rw [he]
    exact Finset.sum_nonneg fun _ _ => star_mul_self_nonneg _

private theorem positive_matrix_conjugation {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {k n : ℕ}
    (M : CStarMatrix (Fin k) (Fin k) A) (hM : 0 ≤ M) (V : Matrix (Fin k) (Fin n) A) :
    0 ≤ CStarMatrix.ofMatrix (V.conjTranspose * CStarMatrix.ofMatrix.symm M * V) := by
  let C (X : CStarMatrix (Fin k) (Fin k) A) :=
    CStarMatrix.ofMatrix (V.conjTranspose * CStarMatrix.ofMatrix.symm X * V)
  change 0 ≤ C M
  refine AddSubmonoid.closure_induction ?_ ?_ ?_ (StarOrderedRing.nonneg_iff.mp hM)
  · rintro _ ⟨R,rfl⟩
    let S := CStarMatrix.ofMatrix.symm R * V
    have h : C (star R * R) = CStarMatrix.ofMatrix (S.conjTranspose * S) := by
      apply CStarMatrix.ofMatrix.symm.injective
      change V.conjTranspose * ((CStarMatrix.ofMatrix.symm R).conjTranspose *
        CStarMatrix.ofMatrix.symm R) * V =
        (CStarMatrix.ofMatrix.symm R * V).conjTranspose * (CStarMatrix.ofMatrix.symm R * V)
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h]
    exact rectangular_gram_nonneg S
  · change 0 ≤ CStarMatrix.ofMatrix (V.conjTranspose * (0 : Matrix (Fin k) (Fin k) A) * V)
    simp
  · intro x y _ _ hx hy
    have h : C (x + y) = C x + C y := by
      apply CStarMatrix.ofMatrix.symm.injective
      change V.conjTranspose * (CStarMatrix.ofMatrix.symm x + CStarMatrix.ofMatrix.symm y) * V =
        V.conjTranspose * CStarMatrix.ofMatrix.symm x * V +
          V.conjTranspose * CStarMatrix.ofMatrix.symm y * V
      rw [Matrix.mul_add, Matrix.add_mul]
    rw [h]
    exact add_nonneg hx hy

private theorem choi_decompose {A : Type*} [CStarAlgebra A] {n : ℕ}
    (M : CStarMatrix (Fin n) (Fin n) A) : M = ∑ i, ∑ j, singleCStar i j (M i j) := by
  ext i j
  symm
  simp only [cstarMat_sum_apply]
  change (∑ k, ∑ l, Matrix.single k l (M k l) i j) = M i j
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [hl]
    · simp
  · intro k _ hk
    simp [hk]
  · simp

private theorem choi_quadratic {A : Type*} [CStarAlgebra A] {n k : ℕ}
    (G : CStarMatrix (Fin n) (Fin n) A →ₗ[ℂ] ℂ)
    (M : CStarMatrix (Fin k) (Fin k) A) (v : Fin k × Fin n → ℂ) :
    let V : Matrix (Fin k) (Fin n) A := Matrix.of fun p i => algebraMap ℂ A (v (p,i))
    dotProduct (star v) ((flattenMat k n (M.map (recoverChoiLinear G))).mulVec v) =
      G (CStarMatrix.ofMatrix (V.conjTranspose * CStarMatrix.ofMatrix.symm M * V)) := by
  intro V
  let b (p : Fin k) (i : Fin n) (q : Fin k) (j : Fin n) :=
    star (v (p,i)) * (G (singleCStar i j (M p q)) * v (q,j))
  have hleft :
      dotProduct (star v) ((flattenMat k n (M.map (recoverChoiLinear G))).mulVec v) =
        ∑ p, ∑ i, ∑ q, ∑ j, b p i q j := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Finset.mul_sum]
    rfl
  have hright :
      G (CStarMatrix.ofMatrix (V.conjTranspose * CStarMatrix.ofMatrix.symm M * V)) =
        ∑ i, ∑ j, ∑ p, ∑ q, b p i q j := by
    rw [choi_decompose (CStarMatrix.ofMatrix (V.conjTranspose * CStarMatrix.ofMatrix.symm M * V))]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [CStarMatrix.ofMatrix_apply, Matrix.mul_assoc, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    change G (singleCStar i j
      (star (algebraMap ℂ A (v (p,i))) * (M p q * algebraMap ℂ A (v (q,j))))) = _
    rw [← algebraMap_star_comm, ← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def,
      map_smul, map_smul, map_smul, map_smul]
    simp [b, mul_comm]
  rw [hleft, hright, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    (∑ p, ∑ q, ∑ j, b p i q j) = ∑ p, ∑ j, ∑ q, b p i q j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem selfAdjointDecompose_unital {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] : SelfAdjointDecompose A := by
  refine ⟨fun {a} ha => ?_⟩
  let u := algebraMap ℝ A ‖a‖
  have hu : 0 ≤ u := by
    dsimp only [u]
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_nonneg (norm_nonneg a) zero_le_one
  exact ⟨u, u - a, hu, sub_nonneg.mpr (ha.le_algebraMap_norm_self), (sub_sub_cancel _ _).symm⟩

open scoped MatrixOrder in
private theorem recoverChoi_cp {A : Type*} [CStarAlgebra A] {n : ℕ}
    (G : CStarMatrix (Fin n) (Fin n) A →ₗ[ℂ] ℂ) :
    letI := CStarAlgebra.spectralOrder A
    letI := CStarAlgebra.spectralOrderedRing A
    Monotone G → ∃ g : CP A (Mat n), cpLinear g = recoverChoiLinear G := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  intro hG
  let : CStarAlgebra (CStarMatrix (Fin n) (Fin n) A) := CStarMatrix.instCStarAlgebra
  let : SelfAdjointDecompose (CStarMatrix (Fin n) (Fin n) A) := selfAdjointDecompose_unital
  let P : CStarMatrix (Fin n) (Fin n) A →ₚ[ℂ] ℂ := { __ := G, monotone' := hG }
  refine ⟨{ toLinearMap := recoverChoiLinear G, map_cstarMatrix_nonneg' := ?_ },rfl⟩
  intro k M hM
  let K := flattenMat k n (M.map (recoverChoiLinear G))
  have hK : K.IsHermitian := by
    change star K = K
    rw [← map_star]
    congr 1
    ext i j u v
    change star (G (singleCStar v u (M j i))) = G (singleCStar u v (M i j))
    have hs : G (star (singleCStar v u (M j i))) = star (G (singleCStar v u (M j i))) :=
      map_star P (singleCStar v u (M j i))
    rw [← hs]
    congr 1
    ext p q
    have hMstar := congrArg (fun X : CStarMatrix (Fin k) (Fin k) A => X i j) hM.isSelfAdjoint.star_eq
    change star (M j i) = M i j at hMstar
    change star (Matrix.single v u (M j i) q p) = Matrix.single u v (M i j) p q
    by_cases h : u = p ∧ v = q
    · simp [h,hMstar]
    · have h' : ¬(v = q ∧ u = p) := fun h' => h ⟨h'.2,h'.1⟩
      simp [h,h']
  have hpos : K.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hK fun v => by
    let V : Matrix (Fin k) (Fin n) A := Matrix.of fun p i => algebraMap ℂ A (v (p,i))
    change 0 ≤ dotProduct (star v) ((flattenMat k n (M.map (recoverChoiLinear G))).mulVec v)
    rw [choi_quadratic G M v]
    exact (monotone_iff_map_nonneg G).mp hG _ (positive_matrix_conjugation M hM V)
  have h := map_nonneg (flattenMat k n).symm hpos.nonneg
  change 0 ≤ (flattenMat k n).symm ((flattenMat k n) (M.map (recoverChoiLinear G))) at h
  rwa [(flattenMat k n).symm_apply_apply] at h

private theorem extend_cp_finite {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {n : ℕ}
    (j : A →⋆ₐ[ℂ] B) (hj : Function.Injective j) (f : CP A (Mat n)) :
    ∃ g : CP B (Mat n), ∀ a, cpLinear g (j a) = cpLinear f a := by
  let := CStarAlgebra.spectralOrder B
  let := CStarAlgebra.spectralOrderedRing B
  obtain ⟨G,hG,hrest⟩ := extend_choiFunctional j hj f
  obtain ⟨g,hg⟩ := recoverChoi_cp G.toLinearMap hG
  exact ⟨g, fun a => (congrArg (fun t : B →ₗ[ℂ] Mat n => t (j a)) hg).trans
    (recoverChoi_agrees j (cpLinear f) G.toLinearMap hrest a)⟩

open scoped Matrix in
private theorem cp_unital_contractive {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (f : CP A B) (h₁ : cpLinear f 1 = 1) (a : A) : ‖cpLinear f a‖ ≤ ‖a‖ := by
  let := CStarAlgebra.spectralOrder A
  let := CStarAlgebra.spectralOrderedRing A
  let := CStarAlgebra.spectralOrder B
  let := CStarAlgebra.spectralOrderedRing B
  let : SelfAdjointDecompose A := selfAdjointDecompose_unital
  let g := cpLinear f
  let P : A →ₚ[ℂ] B := { __ := g, monotone' := OrderHomClass.mono f }
  have hstar : g (star a) = star (g a) := map_star P a
  let R : CStarMatrix (Fin 2) (Fin 2) A := CStarMatrix.ofMatrix !![a, 1; 0, 0]
  let Q : CStarMatrix (Fin 2) (Fin 2) B := (star R * R).map g
  have hQ : 0 ≤ Q := f.map_cstarMatrix_nonneg' 2 _ (star_mul_self_nonneg R)
  let V : Matrix (Fin 2) (Fin 1) B := !![1; -(g a)]
  have entry_nonneg (X : CStarMatrix (Fin 1) (Fin 1) B) (hX : 0 ≤ X) : 0 ≤ X 0 0 := by
    refine AddSubmonoid.closure_induction ?_ ?_ ?_ (StarOrderedRing.nonneg_iff.mp hX)
    · rintro _ ⟨U,rfl⟩
      simpa only [CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_one] using
        star_mul_self_nonneg (U 0 0)
    · simp
    · intro x y _ _ hx hy
      exact add_nonneg hx hy
  have hpos := entry_nonneg _ (positive_matrix_conjugation Q hQ V)
  change 0 ≤ (V.conjTranspose * CStarMatrix.ofMatrix.symm Q * V) 0 0 at hpos
  have hQeq : Q = CStarMatrix.ofMatrix !![g (star a * a), star (g a); g a, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, R, CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply,
        Fin.sum_univ_two, hstar, g, h₁]
  have hV : (V.conjTranspose * CStarMatrix.ofMatrix.symm Q * V) 0 0 =
      g (star a * a) - star (g a) * g a := by
    rw [hQeq]
    simp [V, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    noncomm_ring
  rw [hV, sub_nonneg] at hpos
  have hnorm := (CStarAlgebra.norm_le_norm_of_le_of_nonneg hpos
    (star_mul_self_nonneg (g a))).trans (P.norm_apply_le_of_nonneg (star a * a)
      (star_mul_self_nonneg a))
  change ‖star (g a) * g a‖ ≤ ‖g 1‖ * ‖star a * a‖ at hnorm
  rw [show g 1 = 1 from h₁, CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self] at hnorm
  have hone : ‖(1 : B)‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial B with hB | hB
    · rw [Subsingleton.elim (1 : B) 0, norm_zero]
      positivity
    · exact CStarRing.norm_one.le
  have hsq := hnorm.trans (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hone)
  by_contra! h
  exact (not_lt_of_ge hsq) (mul_self_lt_mul_self (norm_nonneg a) h)

private theorem extend_ucp_finite {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {n : ℕ}
    (j : A →⋆ₐ[ℂ] B) (hj : Function.Injective j) (f : CP A (Mat n))
    (hf : cpLinear f 1 = 1) :
    ∃ g : CP B (Mat n), cpLinear g 1 = 1 ∧ (∀ x, ‖cpLinear g x‖ ≤ ‖x‖) ∧
      ∀ a, cpLinear g (j a) = cpLinear f a := by
  obtain ⟨g, hrest⟩ := extend_cp_finite j hj f
  have h₁ : cpLinear g 1 = 1 := by simpa only [map_one, hf] using hrest 1
  exact ⟨g, h₁, cp_unital_contractive g h₁, hrest⟩

section HilbertCompression
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] in
private theorem hilbertAmp_apply (n : ℕ) (a : CStarMatrix (Fin n) (Fin n) (Op H))
    (v : Col n H) (i : Fin n) :
    (amp n (fun i j => a i j) v) i = ∑ j, a i j (v j) :=
  (exists_amp n (fun i j => a i j)).choose_spec v i

private def hilbertAmp (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) (Op H) →⋆ₐ[ℂ] Op (Col n H) := by
  let T (a : CStarMatrix (Fin n) (Fin n) (Op H)) := amp n (fun i j => a i j)
  have hT (a : CStarMatrix (Fin n) (Fin n) (Op H)) (v : Col n H) (i : Fin n) :
      (T a v) i = ∑ j, a i j (v j) := hilbertAmp_apply n a v i
  refine
    { toFun := T
      map_one' := ?hone
      map_mul' := ?hmul
      map_zero' := ?hzero
      map_add' := ?hadd
      commutes' := ?hscalar
      map_star' := ?hstar }
  case hzero =>
    ext v i
    rw [hT]
    simp
  case hone =>
    ext v i
    rw [hT, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [CStarMatrix.one_apply_ne (Ne.symm hj)]
    · simp
  case hadd =>
    intro a b
    ext v i
    change (T (a + b) v) i = (T a v) i + (T b v) i
    simp [hT, Finset.sum_add_distrib]
  case hmul =>
    intro a b
    ext v i
    change (T (a * b) v) i = (T a (T b v)) i
    simp only [hT, CStarMatrix.mul_apply, sum_apply, mul_apply_eq_comp, map_sum]
    exact Finset.sum_comm
  case hscalar =>
    intro z
    ext v i
    change (T (algebraMap ℂ _ z) v) i = z • v i
    rw [hT, Finset.sum_eq_single i]
    · simp [CStarMatrix.algebraMap_apply]
    · intro j _ hj
      simp [CStarMatrix.algebraMap_apply, Ne.symm hj]
    · simp
  case hstar =>
    intro a
    change T (star a) = (T a).adjoint
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
    intro x y
    simp only [PiLp.inner_apply, hT, sum_inner, inner_sum, CStarMatrix.star_apply,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    exact Finset.sum_comm

private theorem hilbertAmp_injective (n : ℕ) : Function.Injective (hilbertAmp (H := H) n) := by
  classical
  intro a b h
  ext i j x
  let v : Col n H := PiLp.single 2 j x
  have hrow (c : CStarMatrix (Fin n) (Fin n) (Op H)) :
      (amp n (fun k l => c k l) v) i = c i j x := by
    rw [hilbertAmp_apply, Finset.sum_eq_single j]
    · simp [v, PiLp.single_eq_same]
    · intro k _ hk
      simp [v, hk]
    · simp
  have h' := congrArg (fun T : Op (Col n H) => (T v) i) h
  change (amp n (fun i j => a i j) v) i = (amp n (fun i j => b i j) v) i at h'
  rwa [hrow, hrow] at h'

private theorem hilbertAmp_nonneg_iff [PartialOrder (Op H)] [StarOrderedRing (Op H)] (n : ℕ)
    (a : CStarMatrix (Fin n) (Fin n) (Op H)) :
    0 ≤ a ↔ ∀ v : Col n H, 0 ≤ ∑ i, ∑ j, ⟪v i, a i j (v j)⟫_ℂ := by
  have hmap : 0 ≤ (hilbertAmp (H := H) n) a ↔ 0 ≤ a := by
    rw [← map_zero (hilbertAmp (H := H) n)]
    exact NonUnitalStarAlgHom.map_le_map_iff (hilbertAmp (H := H) n) (hilbertAmp_injective n)
  rw [← hmap, ContinuousLinearMap.nonneg_iff_isPositive]
  constructor
  · intro h v
    have hv := h.inner_nonneg_right v
    change 0 ≤ ⟪v, amp n (fun i j => a i j) v⟫_ℂ at hv
    simpa only [PiLp.inner_apply, hilbertAmp_apply, inner_sum] using hv
  · intro h
    -- The quadratic-form characterization uses the complex scalar order.
    apply (ContinuousLinearMap.isPositive_iff_complex _).mpr
    intro v
    have hv : 0 ≤ ⟪v, (hilbertAmp (H := H) n) a v⟫_ℂ := by
      change 0 ≤ ⟪v, amp n (fun i j => a i j) v⟫_ℂ
      simpa only [PiLp.inner_apply, hilbertAmp_apply, inner_sum] using h v
    have hv' : 0 ≤ ⟪(hilbertAmp (H := H) n) a v, v⟫_ℂ := by
      simpa only [RCLike.star_def, inner_conj_symm] using star_nonneg_iff.mpr hv
    exact ⟨by rw [Complex.ext_iff]; exact ⟨by simp, by simpa using hv'.2⟩, hv'.1⟩

private def compressCP (J : H →L[ℂ] K) : CP (Op K) (Op H) := by
  letI := CStarAlgebra.spectralOrder (Op K)
  letI := CStarAlgebra.spectralOrderedRing (Op K)
  letI := CStarAlgebra.spectralOrder (Op H)
  letI := CStarAlgebra.spectralOrderedRing (Op H)
  let f : Op K →ₗ[ℂ] Op H :=
    { toFun := fun A => J.adjoint.comp (A.comp J)
      map_add' := by intro A B; ext1 x; simp
      map_smul' := by intro r A; ext1 x; simp }
  refine { toLinearMap := f, map_cstarMatrix_nonneg' := ?_ }
  intro n M hM
  apply (hilbertAmp_nonneg_iff n _).mpr
  intro v
  let w : Col n K := WithLp.toLp 2 fun i => J (v i)
  have hw := (hilbertAmp_nonneg_iff n M).mp hM w
  simpa only [f, CStarMatrix.map_apply, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, w,
    PiLp.toLp_apply] using hw

private theorem compressCP_contract (J : H →L[ℂ] K) (hJ : ‖J‖ ≤ 1) (A : Op K) :
    ‖cpLinear (compressCP J) A‖ ≤ ‖A‖ := by
  change ‖J.adjoint.comp (A.comp J)‖ ≤ ‖A‖
  calc
    _ ≤ ‖J.adjoint‖ * ‖A.comp J‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖A‖ * 1) := by
      apply mul_le_mul
      · exact (LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint J).trans_le hJ
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left hJ (norm_nonneg _))
      · exact norm_nonneg _
      · norm_num
    _ = _ := by simp

end HilbertCompression

/-- Contractive operator-valued linear maps have a pointwise weak operator cluster map. -/
private theorem operatorLimit {α X H : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (l : Filter α) [l.NeBot] (f : α → X →ₗ[ℂ] Op H) (hf : ∀ i a, ‖f i a‖ ≤ ‖a‖) :
    ∃ u : Ultrafilter α, (u : Filter α) ≤ l ∧ ∃ T : X →ₗ[ℂ] Op H,
      (∀ a, ‖T a‖ ≤ ‖a‖) ∧
      ∀ a x y, Tendsto (fun i => ⟪f i a x, y⟫_ℂ) u (𝓝 ⟪T a x, y⟫_ℂ) := by
  let I := X × H × H
  let Ball (q : I) := Metric.closedBall (0 : ℂ) (‖q.1‖ * ‖q.2.1‖ * ‖q.2.2‖)
  let (q : I) : CompactSpace (Ball q) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let F (i : α) (q : I) : Ball q := ⟨⟪f i q.1 q.2.1, q.2.2⟫_ℂ, by
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((f i q.1).le_of_opNorm_le (hf i q.1) q.2.1)
        (norm_nonneg q.2.2))⟩
  let u := Ultrafilter.of l
  let G := (u.map F).lim
  have hF : Tendsto F (u : Filter α) (𝓝 G) := (u.map F).le_nhds_lim
  let c (a : X) (x y : H) : ℂ := (G (a,x,y)).val
  have hc (a : X) (x y : H) : Tendsto (fun i => ⟪f i a x, y⟫_ℂ) u (𝓝 (c a x y)) := by
    exact ((continuous_subtype_val.comp (continuous_apply ((a,x,y) : I))).tendsto G).comp hF
  have hbound (a : X) (x y : H) : ‖c a x y‖ ≤ ‖a‖ * ‖x‖ * ‖y‖ := by
    have hh : dist (c a x y) (0 : ℂ) ≤ ‖a‖ * ‖x‖ * ‖y‖ :=
      Metric.mem_closedBall.mp (G (a,x,y)).property
    simpa only [dist_zero_right] using hh
  let b₀ (a : X) (x : H) : H →ₗ[ℂ] ℂ :=
    { toFun := c a x
      map_add' := fun y z => tendsto_nhds_unique (hc a x (y+z))
        (by simpa only [inner_add_right] using (hc a x y).add (hc a x z))
      map_smul' := fun r y => tendsto_nhds_unique (hc a x (r • y))
        (by simpa only [RingHom.id_apply, inner_smul_right, smul_eq_mul] using
          (hc a x y).const_mul r) }
  let b (a : X) (x : H) : H →L[ℂ] ℂ := (b₀ a x).mkContinuous (‖a‖ * ‖x‖) (hbound a x)
  let t (a : X) (x : H) : H := (InnerProductSpace.toDual ℂ H).symm (b a x)
  have hinner (a : X) (x y : H) : ⟪t a x,y⟫_ℂ = c a x y :=
    InnerProductSpace.toDual_symm_apply
  have ht (a : X) (x : H) : ‖t a x‖ ≤ ‖a‖ * ‖x‖ := by
    change ‖(InnerProductSpace.toDual ℂ H).symm (b a x)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact (b₀ a x).mkContinuous_norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _
  let T₀ (a : X) : H →ₗ[ℂ] H :=
    { toFun := t a
      map_add' := by
        intro x z
        apply ext_inner_right ℂ
        intro y
        rw [inner_add_left, hinner, hinner, hinner]
        exact tendsto_nhds_unique (hc a (x+z) y)
          (by simpa only [map_add, inner_add_left] using (hc a x y).add (hc a z y))
      map_smul' := by
        intro r x
        apply ext_inner_right ℂ
        intro y
        rw [RingHom.id_apply, inner_smul_left, hinner, hinner]
        exact tendsto_nhds_unique (hc a (r • x) y)
          (by simpa only [map_smul, inner_smul_left] using
            (hc a x y).const_mul ((starRingEnd ℂ) r)) }
  let T₁ (a : X) : Op H := (T₀ a).mkContinuous ‖a‖ (ht a)
  let T : X →ₗ[ℂ] Op H :=
    { toFun := T₁
      map_add' := by
        intro a b
        ext1 x
        apply ext_inner_right ℂ
        intro y
        change ⟪t (a+b) x,y⟫_ℂ = ⟪t a x + t b x,y⟫_ℂ
        rw [inner_add_left, hinner, hinner, hinner]
        exact tendsto_nhds_unique (hc (a+b) x y)
          (by simpa only [map_add, add_apply, inner_add_left] using
            (hc a x y).add (hc b x y))
      map_smul' := by
        intro r a
        ext1 x
        apply ext_inner_right ℂ
        intro y
        change ⟪t (r • a) x,y⟫_ℂ = ⟪r • t a x,y⟫_ℂ
        rw [inner_smul_left, hinner, hinner]
        exact tendsto_nhds_unique (hc (r • a) x y)
          (by simpa only [map_smul, smul_apply, inner_smul_left] using
            (hc a x y).const_mul ((starRingEnd ℂ) r)) }
  refine ⟨u, Ultrafilter.of_le _, T, ?_, ?_⟩
  · intro a
    exact (T₀ a).mkContinuous_norm_le (norm_nonneg _) (ht a)
  · intro a x y
    change Tendsto _ _ (𝓝 ⟪t a x,y⟫_ℂ)
    rw [hinner]
    exact hc a x y

private theorem finiteMatchingCP {X Y H : Type*} [CStarAlgebra X] [CStarAlgebra Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (j : X →⋆ₐ[ℂ] Y) (hj : Function.Injective j) (π : X →⋆ₐ[ℂ] Op H) (F : Finset H) :
    ∃ T : CP Y (Op H), (∀ a, ‖cpLinear T a‖ ≤ ‖a‖) ∧
      ∀ a x y, x ∈ F → y ∈ F →
        ⟪cpLinear T (j a) x, y⟫_ℂ = ⟪π a x, y⟫_ℂ := by
  let W := Submodule.span ℂ (↑F : Set H)
  let : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ F.finite_toSet
  let : CompleteSpace W := FiniteDimensional.complete ℂ W
  let J : W →ₗᵢ[ℂ] H := W.subtypeₗᵢ
  let V := J.toContinuousLinearMap
  let m := Module.finrank ℂ W
  let e₀ : (W →ₗ[ℂ] W) ≃⋆ₐ[ℂ] Op W :=
    { LinearMap.toContinuousLinearMap with
      map_mul' := fun _ _ => rfl
      map_star' := LinearMap.adjoint_toContinuousLinearMap }
  let e : Op W ≃⋆ₐ[ℂ] Mat m :=
    e₀.symm.trans ((LinearMap.toMatrixOrthonormal (stdOrthonormalBasis ℂ W)).trans
      CStarMatrix.ofMatrixStarAlgEquiv)
  let f := cpComp (cpOfStarHom e.toStarAlgHom)
    (cpComp (compressCP V) (cpOfStarHom π))
  have hf : cpLinear f 1 = 1 := by
    change e (V.adjoint.comp ((π 1).comp V)) = 1
    rw [map_one π, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
      J.adjoint_comp_self, map_one e]
  obtain ⟨g, _, hgnorm, hrest⟩ := extend_ucp_finite j hj f hf
  let T := cpComp (compressCP V.adjoint) (cpComp (cpOfStarHom e.symm.toStarAlgHom) g)
  refine ⟨T, ?_, ?_⟩
  · intro a
    have hV : ‖V.adjoint‖ ≤ 1 :=
      (LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint V).trans_le
        J.norm_toContinuousLinearMap_le
    change ‖cpLinear (compressCP V.adjoint) (e.symm (cpLinear g a))‖ ≤ ‖a‖
    exact (compressCP_contract V.adjoint hV _).trans
      ((NonUnitalStarAlgHom.norm_map e.symm.toStarAlgHom e.symm.injective _).le.trans (hgnorm a))
  · intro a x y hx hy
    let xW : W := ⟨x, Submodule.subset_span hx⟩
    let yW : W := ⟨y, Submodule.subset_span hy⟩
    have hX : V.adjoint x = xW := by
      have hh := congrArg (fun T : Op W => T xW) J.adjoint_comp_self
      exact hh
    have hY : V.adjoint y = yW := by
      have hh := congrArg (fun T : Op W => T yW) J.adjoint_comp_self
      exact hh
    change ⟪V.adjoint.adjoint (e.symm (cpLinear g (j a)) (V.adjoint x)),y⟫_ℂ =
      ⟪π a x,y⟫_ℂ
    rw [hrest a]
    change ⟪V.adjoint.adjoint (e.symm (e (V.adjoint.comp ((π a).comp V))) (V.adjoint x)),y⟫_ℂ =
      ⟪π a x,y⟫_ℂ
    rw [ContinuousLinearMap.adjoint_adjoint, e.symm_apply_apply, ← V.adjoint_inner_right,
      hX, hY]
    change ⟪V.adjoint (π a x), yW⟫_ℂ = ⟪π a x,y⟫_ℂ
    exact V.adjoint_inner_left yW (π a x)

private theorem cpExtendRepresentation {X Y H : Type*} [CStarAlgebra X] [CStarAlgebra Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (j : X →⋆ₐ[ℂ] Y) (hj : Function.Injective j) (π : X →⋆ₐ[ℂ] Op H) :
    ∃ T : CP Y (Op H), (∀ a, ‖cpLinear T a‖ ≤ ‖a‖) ∧ ∀ a, cpLinear T (j a) = π a := by
  classical
  let := CStarAlgebra.spectralOrder Y
  let := CStarAlgebra.spectralOrderedRing Y
  let := CStarAlgebra.spectralOrder (Op H)
  let := CStarAlgebra.spectralOrderedRing (Op H)
  choose T hT hmatch using finiteMatchingCP j hj π
  obtain ⟨u,hu,L,hL,hlim⟩ := operatorLimit (atTop : Filter (Finset H))
    (fun F => cpLinear (T F)) hT
  refine ⟨{ toLinearMap := L, map_cstarMatrix_nonneg' := ?_ },hL,?_⟩
  · intro n M hM
    apply (hilbertAmp_nonneg_iff n _).mpr
    intro v
    have hsum : Tendsto
        (fun F => ∑ i, ∑ k, ⟪v i, cpLinear (T F) (M i k) (v k)⟫_ℂ)
        u (𝓝 (∑ i, ∑ k, ⟪v i, L (M i k) (v k)⟫_ℂ)) := by
      apply tendsto_finsetSum
      intro i _
      apply tendsto_finsetSum
      intro k _
      have hh := (continuous_star.tendsto _).comp (hlim (M i k) (v k) (v i))
      simpa only [Function.comp_def, RCLike.star_def, inner_conj_symm] using hh
    apply isClosed_Ici.mem_of_tendsto hsum
    exact Filter.Eventually.of_forall fun F => (hilbertAmp_nonneg_iff n _).mp
      ((T F).map_cstarMatrix_nonneg' n M hM) v
  · intro a
    ext1 x
    apply ext_inner_right ℂ
    intro y
    change ⟪L (j a) x,y⟫_ℂ = ⟪π a x,y⟫_ℂ
    apply tendsto_nhds_unique (hlim (j a) x y)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(eventually_ge_atTop ({x,y} : Finset H)).filter_mono hu] with F hF
    exact (hmatch F a x y (hF (by simp)) (hF (by simp))).symm


/-- A countably acting algebra may take its faithful nuclear representation on a countable index. -/
theorem exact_iff_countable_representation [Countable ι] (S : Alg ι) :
    IsExact S ↔ ∃ (κ : Type) (_ : Countable κ) (π : S.Elem →⋆ₐ[ℂ] B κ),
      Function.Injective π ∧ NuclearMap π := by
  constructor
  · rintro ⟨μ, π, hπ, hn⟩
    refine ⟨ι, inferInstance, S.alg.subtype, Subtype.val_injective, ?_⟩
    suffices ∃ T : CP (B μ) (B ι), (∀ y, ‖cpLinear T y‖ ≤ ‖y‖) ∧
        ∀ x : S.Elem, cpLinear T (π x) = x.val by
      obtain ⟨T, hT, hTπ⟩ := this
      intro F ε hε
      obtain ⟨n, φ, ψ, hφ, hψ, happrox⟩ := hn F ε hε
      refine ⟨n, φ, cpComp T ψ, hφ, fun y => (hT _).trans (hψ y), ?_⟩
      intro x hx
      change ‖cpLinear T (cpLinear ψ (cpLinear φ x)) - x.val‖ < ε
      rw [← hTπ x, ← map_sub]
      exact (hT _).trans_lt (happrox x hx)
    exact cpExtendRepresentation π hπ S.alg.subtype
  · rintro ⟨μ, _, π, hπ, hn⟩
    exact ⟨μ, π, hπ, hn⟩

theorem exact_iff_of_iso {S : Alg ι} {C : Alg κ} (h : IsIso S C) :
    IsExact S ↔ IsExact C := by
  obtain ⟨e⟩ := h
  exact ⟨exact_of_embedding e.symm.toStarAlgHom e.symm.injective,
    exact_of_embedding e.toStarAlgHom e.injective⟩

theorem exact_subalgebra (S C : Alg ι) (h : S.set ⊆ C.set) (he : IsExact C) :
    IsExact S :=
  exact_of_embedding (StarSubalgebra.inclusion h) (fun _ _ hxy =>
    Subtype.ext (congrArg (fun x : C.Elem => x.val) hxy)) he

private def coordinateBasis (α : Type) [Fintype α] : OrthonormalBasis α ℂ (L2 α) :=
  (HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (L2 α))).toOrthonormalBasis

private def finiteMatrixEquiv (n : ℕ) : B (Fin n) ≃⋆ₐ[ℂ] Mat n :=
  let _ : FiniteDimensional ℂ (L2 (Fin n)) :=
    (coordinateBasis (Fin n)).toBasis.finiteDimensional_of_finite
  let e : (L2 (Fin n) →ₗ[ℂ] L2 (Fin n)) ≃⋆ₐ[ℂ] B (Fin n) :=
    { LinearMap.toContinuousLinearMap with
      map_mul' := fun _ _ => rfl
      map_star' := LinearMap.adjoint_toContinuousLinearMap }
  e.symm.trans ((LinearMap.toMatrixOrthonormal (coordinateBasis (Fin n))).trans
    CStarMatrix.ofMatrixStarAlgEquiv)

private theorem exact_of_finite_rep {S : Alg ι} {n : ℕ}
    (π : S.Elem →⋆ₐ[ℂ] B (Fin n)) (hπ : Function.Injective π) : IsExact S := by
  let e := finiteMatrixEquiv n
  let φ := e.toStarAlgHom.comp π
  refine ⟨Fin n, π, hπ, fun F ε hε => ?_⟩
  refine ⟨n, cpOfStarHom φ, cpOfStarHom e.symm.toStarAlgHom, ?_, ?_, ?_⟩
  · intro x
    exact (NonUnitalStarAlgHom.norm_map φ (e.injective.comp hπ) x).le
  · intro x
    exact (NonUnitalStarAlgHom.norm_map e.symm.toStarAlgHom e.symm.injective x).le
  · intro x _
    change ‖e.symm (e (π x)) - π x‖ < ε
    simpa only [e.symm_apply_apply, sub_self, norm_zero] using hε

private def fullMatrix (n : ℕ) : Alg (Fin n) := ⟨⊤, isClosed_univ⟩

private theorem cstarGen_le {α : Type*} (X : Set (B α)) (S : Alg α) (h : X ⊆ S.set) :
    (cstarGen X).set ⊆ S.set := by
  apply closure_minimal _ S.closed
  exact StarAlgebra.adjoin_le_iff.mpr h

private theorem mem_cstarGen {α : Type*} {X : Set (B α)} {x : B α} (h : x ∈ X) :
    x ∈ (cstarGen X).set :=
  subset_closure (StarAlgebra.subset_adjoin ℂ X h)

private def scalarRep (α : Type) : ℂ →⋆ₐ[ℂ] B α :=
  { Algebra.ofId ℂ (B α) with
    map_star' := fun r => algebraMap_star_comm (A := B α) r }

private theorem scalarRep_injective (α : Type) [Nonempty α] : Function.Injective (scalarRep α) := by
  classical
  let i := Classical.choice (inferInstance : Nonempty α)
  intro x y h
  have hxy := congrArg (fun T : B α => T (delta i) i) h
  change (algebraMap ℂ (B α) x (delta i)) i = (algebraMap ℂ (B α) y (delta i)) i at hxy
  simpa [ContinuousLinearMap.algebraMap_apply, delta, lp.coeFn_smul] using hxy

private def scalarAlg (α : Type) [Nonempty α] : Alg α :=
  let f := scalarRep α
  ⟨f.range, (NonUnitalStarAlgHom.isometry f (scalarRep_injective α)).isClosedEmbedding.isClosed_range⟩

private theorem exact_scalarAlg (α : Type) [Nonempty α] : IsExact (scalarAlg α) := by
  let f : ℂ →⋆ₐ[ℂ] (scalarAlg α).Elem := (scalarRep α).rangeRestrict
  have hf : Function.Bijective f :=
    ⟨fun x y h => scalarRep_injective α (congrArg Subtype.val h), fun ⟨_, x, hx⟩ =>
      ⟨x, Subtype.ext hx⟩⟩
  let e : ℂ ≃⋆ₐ[ℂ] (scalarAlg α).Elem :=
    { Equiv.ofBijective f hf with
      map_add' := f.map_add
      map_mul' := f.map_mul
      map_star' := map_star f
      map_smul' := fun r x => map_smul f.toAlgHom r x }
  exact exact_of_finite_rep ((scalarRep (Fin 1)).comp e.symm.toStarAlgHom)
    ((scalarRep_injective (Fin 1)).comp e.symm.injective)

private theorem scalar_compact_disjoint (α : Type) [Infinite α] :
    (scalarAlg α).set ∩ (compactOps α).set = {0} := by
  classical
  ext x
  constructor
  · rintro ⟨⟨z, rfl⟩, hx⟩
    apply Set.mem_singleton_iff.mpr
    by_contra hz
    have hz₀ : z ≠ 0 := fun h => hz (h.symm ▸ map_zero (scalarRep α))
    have hx' := (mem_compactOps (scalarRep α z)).mp hx
    have hid : IsCompactOperator (1 : B α) := by
      have h : z⁻¹ • scalarRep α z = (1 : B α) := by
        change z⁻¹ • algebraMap ℂ (B α) z = _
        rw [Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hz₀, one_smul]
      rw [← h]
      exact hx'.smul z⁻¹
    have : FiniteDimensional ℂ (L2 α) :=
      (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mp hid
    let b := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (L2 α))
    exact Module.Finite.not_linearIndependent_of_infinite _ b.orthonormal.linearIndependent
  · intro hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨(scalarAlg α).alg.zero_mem, (compactOps α).alg.zero_mem⟩

theorem exact_unitized_compacts (ι : Type) [Countable ι] :
    IsExact (cstarGen (compactOps ι).set) := by
  classical
  rcases finite_or_infinite ι with h | h
  · let _ := Fintype.ofFinite ι
    let e := conjEquiv (Fintype.equivFin ι)
    exact exact_of_finite_rep (e.toStarAlgHom.comp (cstarGen (compactOps ι).set).alg.subtype)
      (e.injective.comp Subtype.val_injective)
  · let S := scalarAlg ι
    refine exact_subalgebra _ (splitCompacts S) (cstarGen_le _ _ ?_) ?_
    · intro x hx
      exact mem_cstarGen (Or.inr hx : x ∈ S.set ∪ (compactOps ι).set)
    · exact exact_split_compacts S (exact_scalarAlg ι) (scalar_compact_disjoint ι)

private def matrixUnit {n : ℕ} (i j : Fin n) : B (Fin n) :=
  InnerProductSpace.rankOne ℂ (delta i) (delta j)

open Classical in
private theorem delta_coord {α : Type*} (i j : α) :
    delta i j = (if i = j then 1 else 0 : ℂ) := by
  by_cases h : i = j
  · subst j
    simp [delta]
  · rw [ite_eq_right h, delta, lp.single_apply_ne _ _ _ (Ne.symm h)]

private theorem operator_ext_coeff {α : Type} {T U : B α}
    (h : ∀ p q, T (delta p) q = U (delta p) q) : T = U := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  intro p
  ext1
  have hδ : lp.singleContinuousLinearMap ℂ (fun _ : α => ℂ) 2 p 1 = delta p := by
    apply lp.ext
    funext q
    rw [lp.singleContinuousLinearMap_apply, delta_coord]
    by_cases hp : p = q
    · subst q
      simp only [lp.single_apply_self, ite_true]
    · rw [lp.single_apply_ne _ _ _ (Ne.symm hp), ite_eq_right hp]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hδ]
  exact lp.ext (funext (h p))

private theorem entryOp_sum_tensor {n : ℕ} (a : Matrix (Fin n) (Fin n) (B ι)) :
    entryOp a = ∑ i, ∑ j, matrixUnit i j ⊗ₒ a i j := by
  classical
  apply operator_ext_coeff
  rintro ⟨j,v⟩ ⟨i,u⟩
  refine ((exists_entryOp a).choose_spec i j u v).trans ?_
  simp only [sum_apply, lp.coeFn_sum, Finset.sum_apply, tensor_coeff]
  have hc (k l : Fin n) : matrixUnit k l (delta j) i =
      ((if k = i then 1 else 0 : ℂ) * (if l = j then 1 else 0 : ℂ)) := by
    have hl : ⟪delta l, delta j⟫_ℂ = delta j l := by
      let b : HilbertBasis (Fin n) ℂ (L2 (Fin n)) :=
        HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ (L2 (Fin n)))
      exact (b.repr_apply_apply (delta j) l).symm
    by_cases hlj : l = j
    · subst l
      have hn : ‖delta j‖ = 1 := by
        simp [delta, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
      simp [matrixUnit, InnerProductSpace.rankOne_apply, delta_coord, hn]
    · simp [matrixUnit, InnerProductSpace.rankOne_apply, hl, delta_coord, hlj, Ne.symm hlj]
  simp [hc, apply_ite, Finset.sum_ite_eq']

theorem exact_matrix [Countable ι] (n : ℕ) (S : Alg ι) (h : IsExact S) :
    IsExact (matrixAlg n S) := by
  let T := fullMatrix n
  have hT : IsExact T := exact_of_finite_rep T.alg.subtype Subtype.val_injective
  refine exact_subalgebra _ (T ⊗ₛ S) (cstarGen_le _ _ ?_) (exact_spatial T S hT h)
  rintro _ ⟨a, ha, rfl⟩
  rw [entryOp_sum_tensor]
  exact (T ⊗ₛ S).alg.sum_mem fun i _ => (T ⊗ₛ S).alg.sum_mem fun j _ =>
    mem_cstarGen ⟨matrixUnit i j, Set.mem_univ _, a i j, ha i j, rfl⟩

private theorem compact_starSpace (n : ℕ) : CompactSpace (StarSpace n) := by
  apply isCompact_iff_compactSpace.mp
  have h : starSet n = ⋃ j : Fin (n+4), ray n j '' Set.Icc (0 : ℝ) 1 := by
    ext z
    simp only [starSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    exact ⟨fun ⟨j, r, hr, hz⟩ => ⟨j, r, hr, hz.symm⟩,
      fun ⟨j, r, hr, hz⟩ => ⟨j, r, hr, hz.symm⟩⟩
  rw [h]
  apply isCompact_iUnion
  intro j
  exact isCompact_Icc.image (by unfold ray; fun_prop)

private theorem star_net (k n : ℕ) :
    ∃ C : Set (StarSpace n), C.Finite ∧
      ∀ x : StarSpace n, ∃ y ∈ C, dist x y < 1 / (k + 1 : ℝ) := by
  have := compact_starSpace n
  obtain ⟨C, hC, hcover⟩ := Metric.totallyBounded_iff.mp
    (isCompact_univ : IsCompact (Set.univ : Set (StarSpace n))).totallyBounded
    (1 / (k + 1 : ℝ)) (by positivity)
  refine ⟨C, hC, fun x => ?_⟩
  simpa only [Set.mem_iUnion, Metric.mem_ball, exists_prop] using hcover (Set.mem_univ x)

/-- Realize a finite product by repeating its factors on labelled blocks. -/
private def labelledBlockRep {τ Λ : Type} [Fintype Λ] (S : Λ → Alg ι) (tag : τ → Λ) :
    (∀ a, (S a).Elem) →⋆ₐ[ℂ] B (τ × ι) := by
  classical
  let U (x : ∀ a, (S a).Elem) (j : τ) : B ι := (x (tag j)).val
  have hU (x : ∀ a, (S a).Elem) : UniformBound (U x) :=
    ⟨∑ a, ‖(x a).val‖, fun j => Finset.single_le_sum (fun a _ => norm_nonneg (x a).val)
      (Finset.mem_univ (tag j))⟩
  let b (x : ∀ a, (S a).Elem) : B (τ × ι) := blockDiag (U x) (hU x)
  have hb (x : ∀ a, (S a).Elem) (j j' : τ) (k l : ι) :
      b x (delta (j,k)) (j',l) = if j = j' then U x j (delta k) l else 0 :=
    (exists_blockDiag (U x) (hU x)).choose_spec j k j' l
  refine
    { toFun := b
      map_one' := ?_
      map_mul' := fun x y => (blockDiag_mul (U x) (U y) (hU x) (hU y) (hU (x*y))).symm
      map_zero' := ?_
      map_add' := ?_
      commutes' := ?_
      map_star' := fun x => (blockDiag_star (U x) (hU x) (hU (star x))).symm }
  · apply operator_ext_coeff
    rintro ⟨j,k⟩ ⟨j',l⟩
    rw [hb]
    change (if j = j' then delta k l else 0) = delta (j,k) (j',l)
    by_cases hj : j = j' <;> simp [delta_coord, Prod.mk.injEq, hj]
  · apply operator_ext_coeff
    rintro ⟨j,k⟩ ⟨j',l⟩
    rw [hb]
    change (if j = j' then (0 : ℂ) else 0) = 0
    simp
  · intro x y
    apply operator_ext_coeff
    rintro ⟨j,k⟩ ⟨j',l⟩
    rw [hb]
    change (if j = j' then (U x j (delta k) l + U y j (delta k) l) else 0) =
      b x (delta (j,k)) (j',l) + b y (delta (j,k)) (j',l)
    rw [hb, hb]
    by_cases h : j = j' <;> simp [h]
  · intro r
    apply operator_ext_coeff
    rintro ⟨j,k⟩ ⟨j',l⟩
    rw [hb]
    change (if j = j' then r * delta k l else 0) = r * delta (j,k) (j',l)
    by_cases hj : j = j' <;> simp [delta_coord, Prod.mk.injEq, hj]

open Classical in
private theorem labelledBlockRep_coeff {τ Λ : Type} [Fintype Λ] (S : Λ → Alg ι)
    (tag : τ → Λ) (x : ∀ a, (S a).Elem) (j j' : τ) (k l : ι) :
    labelledBlockRep S tag x (delta (j,k)) (j',l) =
      if j = j' then (x (tag j)).val (delta k) l else 0 := by
  classical
  let U (t : τ) := (x (tag t)).val
  have hU : UniformBound U := ⟨∑ a, ‖(x a).val‖,
    fun t => Finset.single_le_sum (fun a _ => norm_nonneg (x a).val)
      (Finset.mem_univ (tag t))⟩
  change blockDiag U hU (delta (j,k)) (j',l) = _
  exact (exists_blockDiag U hU).choose_spec j k j' l

open Classical in
private theorem blockDiag_coeff' {τ : Type} (U : τ → B ι) (hU : UniformBound U)
    (i j : τ) (k l : ι) :
    blockDiag U hU (delta (i,k)) (j,l) =
      if i = j then U i (delta k) l else 0 :=
  (exists_blockDiag U hU).choose_spec i k j l

private theorem labelledBlockRep_injective {τ Λ : Type} [Fintype Λ] (S : Λ → Alg ι)
    (tag : τ → Λ) (htag : Function.Surjective tag) :
    Function.Injective (labelledBlockRep S tag) := by
  classical
  intro x y h
  funext a
  obtain ⟨j, rfl⟩ := htag a
  apply Subtype.ext
  apply operator_ext_coeff
  intro k l
  have hcoeff (z : ∀ a, (S a).Elem) :
      labelledBlockRep S tag z (delta (j,k)) (j,l) = (z (tag j)).val (delta k) l := by
    rw [labelledBlockRep_coeff]
    simp
  rw [← hcoeff x, ← hcoeff y, h]

private theorem delta_prod (i j : ι) (k l : κ) :
    delta (i,k) (j,l) = delta i j * delta k l := by
  classical
  by_cases h₁ : i = j <;> by_cases h₂ : k = l <;>
    simp [delta_coord, Prod.mk.injEq, h₁, h₂]

private def tensorLeft (S : Alg ι) (T : Alg κ) :
    S.Elem →⋆ₐ[ℂ] (S ⊗ₛ T).Elem := by
  let f : S.Elem →ₗ[ℂ] (S ⊗ₛ T).Elem :=
    { toFun := fun x => ⟨x.val ⊗ₒ (1 : B κ),
        mem_cstarGen ⟨x.val, x.property, 1, T.alg.one_mem, rfl⟩⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        apply operator_ext_coeff
        rintro ⟨i,k⟩ ⟨j,l⟩
        change ((x.val+y.val) ⊗ₒ (1 : B κ)) (delta (i,k)) (j,l) =
          ((x.val ⊗ₒ (1 : B κ)) + (y.val ⊗ₒ (1 : B κ))) (delta (i,k)) (j,l)
        simp [tensor_coeff, add_mul]
      map_smul' := by
        intro z x
        apply Subtype.ext
        apply operator_ext_coeff
        rintro ⟨i,k⟩ ⟨j,l⟩
        change ((z • x.val) ⊗ₒ (1 : B κ)) (delta (i,k)) (j,l) =
          (z • (x.val ⊗ₒ (1 : B κ))) (delta (i,k)) (j,l)
        simp [tensor_coeff, lp.coeFn_smul, smul_eq_mul, mul_assoc] }
  have hone : f 1 = 1 := by
    apply Subtype.ext
    apply operator_ext_coeff
    rintro ⟨i,k⟩ ⟨j,l⟩
    change ((1 : B ι) ⊗ₒ (1 : B κ)) (delta (i,k)) (j,l) = delta (i,k) (j,l)
    rw [tensor_coeff]
    exact (delta_prod i j k l).symm
  have hmul (x y : S.Elem) : f (x*y) = f x * f y := by
    apply Subtype.ext
    change (x.val*y.val) ⊗ₒ (1 : B κ) = (x.val ⊗ₒ (1 : B κ)) * (y.val ⊗ₒ (1 : B κ))
    rw [tensor_mul, one_mul]
  exact
    { AlgHom.ofLinearMap f hone hmul with
      map_star' := by
        intro x
        apply Subtype.ext
        change (star x).val ⊗ₒ (1 : B κ) = (star (f x)).val
        change (star x).val ⊗ₒ (1 : B κ) = star (x.val ⊗ₒ (1 : B κ))
        rw [tensor_star, star_one]
        rfl }

private def tensorRight (S : Alg ι) (T : Alg κ) :
    T.Elem →⋆ₐ[ℂ] (S ⊗ₛ T).Elem := by
  let f : T.Elem →ₗ[ℂ] (S ⊗ₛ T).Elem :=
    { toFun := fun x => ⟨(1 : B ι) ⊗ₒ x.val,
        mem_cstarGen ⟨1, S.alg.one_mem, x.val, x.property, rfl⟩⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        apply operator_ext_coeff
        rintro ⟨i,k⟩ ⟨j,l⟩
        change ((1 : B ι) ⊗ₒ (x.val+y.val)) (delta (i,k)) (j,l) =
          (((1 : B ι) ⊗ₒ x.val) + ((1 : B ι) ⊗ₒ y.val)) (delta (i,k)) (j,l)
        simp [tensor_coeff, mul_add]
      map_smul' := by
        intro z x
        apply Subtype.ext
        apply operator_ext_coeff
        rintro ⟨i,k⟩ ⟨j,l⟩
        change ((1 : B ι) ⊗ₒ (z • x.val)) (delta (i,k)) (j,l) =
          (z • ((1 : B ι) ⊗ₒ x.val)) (delta (i,k)) (j,l)
        simp [tensor_coeff, lp.coeFn_smul, smul_eq_mul, mul_left_comm] }
  have hone : f 1 = 1 := by
    apply Subtype.ext
    apply operator_ext_coeff
    rintro ⟨i,k⟩ ⟨j,l⟩
    change ((1 : B ι) ⊗ₒ (1 : B κ)) (delta (i,k)) (j,l) = delta (i,k) (j,l)
    rw [tensor_coeff]
    exact (delta_prod i j k l).symm
  have hmul (x y : T.Elem) : f (x*y) = f x * f y := by
    apply Subtype.ext
    change (1 : B ι) ⊗ₒ (x.val*y.val) = ((1 : B ι) ⊗ₒ x.val) * ((1 : B ι) ⊗ₒ y.val)
    rw [tensor_mul, one_mul]
  exact
    { AlgHom.ofLinearMap f hone hmul with
      map_star' := by
        intro x
        apply Subtype.ext
        change (1 : B ι) ⊗ₒ (star x).val = star ((1 : B ι) ⊗ₒ x.val)
        rw [tensor_star, star_one]
        rfl }

private theorem tensorLeft_injective [Nonempty κ] (S : Alg ι) (T : Alg κ) :
    Function.Injective (tensorLeft S T) := by
  let k := Classical.choice (inferInstance : Nonempty κ)
  intro x y h
  apply Subtype.ext
  apply operator_ext_coeff
  intro i j
  have hc := congrArg (fun z : (S ⊗ₛ T).Elem => z.val (delta (i,k)) (j,k)) h
  change (x.val ⊗ₒ (1 : B κ)) (delta (i,k)) (j,k) =
    (y.val ⊗ₒ (1 : B κ)) (delta (i,k)) (j,k) at hc
  simpa [tensor_coeff, delta_coord] using hc

private theorem tensorRight_injective [Nonempty ι] (S : Alg ι) (T : Alg κ) :
    Function.Injective (tensorRight S T) := by
  let i := Classical.choice (inferInstance : Nonempty ι)
  intro x y h
  apply Subtype.ext
  apply operator_ext_coeff
  intro k l
  have hc := congrArg (fun z : (S ⊗ₛ T).Elem => z.val (delta (i,k)) (i,l)) h
  change ((1 : B ι) ⊗ₒ x.val) (delta (i,k)) (i,l) =
    ((1 : B ι) ⊗ₒ y.val) (delta (i,k)) (i,l) at hc
  simpa [tensor_coeff, delta_coord] using hc

/-- Finitely many exact algebras embed into one exact spatial tensor product. -/
private theorem exists_common_exact [Countable ι] [Nonempty ι]
    (n : ℕ) (S : Fin n → Alg ι) (hS : ∀ j, IsExact (S j)) :
    ∃ (μ : Type) (_ : Countable μ) (_ : Nonempty μ) (T : Alg μ), IsExact T ∧
      ∀ j, ∃ f : (S j).Elem →⋆ₐ[ℂ] T.Elem, Function.Injective f := by
  induction n with
  | zero =>
    exact ⟨Fin 1, inferInstance, inferInstance, scalarAlg (Fin 1),
      exact_scalarAlg (Fin 1), fun j => j.elim0⟩
  | succ n ih =>
    obtain ⟨μ, _, _, T, hT, hj⟩ := ih (S ∘ Fin.castSucc) (fun j => hS j.castSucc)
    let A := S (Fin.last n)
    refine ⟨μ × ι, inferInstance, inferInstance, T ⊗ₛ A, exact_spatial T A hT (hS _), ?_⟩
    intro j
    induction j using Fin.lastCases with
    | last => exact ⟨tensorRight T A, tensorRight_injective T A⟩
    | cast j =>
      obtain ⟨f, hf⟩ := hj j
      exact ⟨(tensorLeft T A).comp f, (tensorLeft_injective T A).comp hf⟩

private def labelledBlockAlg {τ Λ : Type} [Fintype Λ] (S : Λ → Alg ι) (tag : τ → Λ)
    (htag : Function.Surjective tag) : Alg (τ × ι) :=
  let f := labelledBlockRep S tag
  ⟨f.range, (NonUnitalStarAlgHom.isometry f
    (labelledBlockRep_injective S tag htag)).isClosedEmbedding.isClosed_range⟩

private theorem exact_labelledBlockAlg [Countable ι] [Nonempty ι]
    {τ Λ : Type} [Fintype Λ] (S : Λ → Alg ι) (tag : τ → Λ) (htag : Function.Surjective tag)
    (hS : ∀ j, IsExact (S j)) : IsExact (labelledBlockAlg S tag htag) := by
  classical
  let n := Fintype.card Λ
  let idx : Λ ≃ Fin n := Fintype.equivFin Λ
  obtain ⟨μ, _, _, T, hT, hj⟩ := exists_common_exact n (fun j => S (idx.symm j))
    (fun j => hS (idx.symm j))
  choose e he using hj
  let f : (∀ a, (S a).Elem) →⋆ₐ[ℂ] (Fin n → T.Elem) :=
    { toFun := fun x j => e j (x (idx.symm j))
      map_one' := funext fun j => map_one (e j)
      map_mul' := fun x y => funext fun j => map_mul (e j) _ _
      map_zero' := funext fun j => map_zero (e j)
      map_add' := fun x y => funext fun j => map_add (e j) _ _
      commutes' := fun z => funext fun j => (e j).commutes z
      map_star' := fun x => funext fun j => map_star (e j) _ }
  have hf : Function.Injective f := by
    intro x y h
    funext a
    obtain ⟨j, rfl⟩ := idx.symm.surjective a
    exact he j (congrFun h j)
  let g := labelledBlockRep (fun _ : Fin n => T) id
  have hg (x : Fin n → T.Elem) : g x ∈ (matrixAlg n T).set := by
    let m := Matrix.diagonal x
    have hm : g x = (entryElem m).val := by
      apply operator_ext_coeff
      rintro ⟨j,v⟩ ⟨i,u⟩
      change g x (delta (j,v)) (i,u) = entryOp (fun i j => (m i j).val) (delta (j,v)) (i,u)
      have hc := (exists_entryOp (fun i j => (m i j).val)).choose_spec i j u v
      refine (labelledBlockRep_coeff _ _ _ _ _ _ _).trans ?_
      rw [show entryOp (fun i j => (m i j).val) (delta (j,v)) (i,u) =
        (m i j).val (delta v) u from hc]
      by_cases hij : i = j
      · subst i
        simp [m]
      · simp [m, hij, Ne.symm hij]
    rw [hm]
    exact (entryElem m).property
  let enc := (g.comp f).codRestrict (matrixAlg n T).alg (fun x => hg (f x))
  have henc : Function.Injective enc := by
    intro x y heq
    exact hf (labelledBlockRep_injective _ _ Function.surjective_id (congrArg Subtype.val heq))
  let u : (∀ a, (S a).Elem) →⋆ₐ[ℂ] (labelledBlockAlg S tag htag).Elem :=
    (labelledBlockRep S tag).rangeRestrict
  have hu : Function.Bijective u :=
    ⟨fun x y h => labelledBlockRep_injective S tag htag (congrArg Subtype.val h),
      fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  let equiv : (∀ a, (S a).Elem) ≃⋆ₐ[ℂ] (labelledBlockAlg S tag htag).Elem :=
    { Equiv.ofBijective u hu with
      map_add' := u.map_add
      map_mul' := u.map_mul
      map_star' := map_star u
      map_smul' := fun r x => map_smul u.toAlgHom r x }
  exact exact_of_embedding (enc.comp equiv.symm.toStarAlgHom) (henc.comp equiv.symm.injective)
    (exact_matrix n T hT)

theorem exact_star_sum [Countable ι] (D : ℕ → Alg ι) (h : ∀ n, IsExact (D n)) :
    IsExact (starSum D) := by
  classical
  rcases isEmpty_or_nonempty ι with h₀ | h₀
  · let e : EncIndex ι ≃ Fin 0 := Equiv.equivOfIsEmpty _ _
    exact exact_of_finite_rep ((conjEquiv e).toStarAlgHom.comp (starSum D).alg.subtype)
      ((conjEquiv e).injective.comp Subtype.val_injective)
  let (n : ℕ) : Countable (Sites n) := Set.countable_range (sample n)
  suffices ∃ stage : ℕ → Alg (EncIndex ι),
      (∀ m, (stage m).set ⊆ (stage (m+1)).set) ∧
      (∀ m, IsExact (stage m)) ∧
      ∀ (n : ℕ) (f : C(StarSpace n, (D n).Elem)) (ε : ℝ), 0 < ε →
        ∃ m, ∃ x ∈ (stage m).set, ‖sectionOp f - x‖ < ε by
    obtain ⟨stage, hmono, hexact, happrox⟩ := this
    let T := cstarGen (⋃ m, (stage m).set)
    refine exact_subalgebra _ T (cstarGen_le _ _ ?_) (exact_union stage hmono hexact)
    rintro _ ⟨n, f, rfl⟩
    have ht : sectionOp f ∈ closure T.set := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨m, x, hx, hdist⟩ := happrox n f ε hε
      exact ⟨x, mem_cstarGen (Set.mem_iUnion.mpr ⟨m, hx⟩), by
        simpa only [dist_eq_norm] using hdist⟩
    rwa [T.closed.closure_eq] at ht
  choose centers hfinite hcover using star_net
  choose center hcenter hmesh using hcover
  let (k n : ℕ) : Fintype (centers k n) := (hfinite k n).fintype
  -- A visible star keeps all its mesh labels so far. The remaining sites share one block.
  let L (m : ℕ) := (Σ n : Fin m, ∀ k : Fin m, centers k n) ⊕ Unit
  let (m : ℕ) : Fintype (L m) := by
    dsimp only [L]
    infer_instance
  let label (m : ℕ) (j : Σ n, Sites n) : L m :=
    if h : j.1 < m then
      Sum.inl ⟨⟨j.1, h⟩, fun k => ⟨center k j.1 j.2.val, hcenter k j.1 j.2.val⟩⟩
    else Sum.inr ()
  let parent (m : ℕ) : L (m+1) → L m
    | Sum.inr _ => Sum.inr ()
    | Sum.inl ⟨n, x⟩ =>
      if h : n.val < m then Sum.inl ⟨⟨n.val,h⟩, fun k => x k.castSucc⟩ else Sum.inr ()
  have hparent (m : ℕ) (j : Σ n, Sites n) :
      parent m (label (m+1) j) = label m j := by
    by_cases hj : j.1 < m
    · simp [label, parent, hj, Nat.lt_succ_of_lt hj]
    · by_cases hj' : j.1 < m+1 <;> simp [label, parent, hj, hj']
  let K (m : ℕ) := Set.range (label m)
  let (m : ℕ) : Fintype (K m) := Fintype.ofFinite _
  let tag (m : ℕ) (j : Σ n, Sites n) : K m := ⟨label m j, Set.mem_range_self j⟩
  have htag (m : ℕ) : Function.Surjective (tag m) := by
    rintro ⟨_, j, rfl⟩
    exact ⟨j,rfl⟩
  let prev (m : ℕ) (a : K (m+1)) : K m := ⟨parent m a.val, by
    obtain ⟨j,hj⟩ := a.property
    exact ⟨j, (hparent m j).symm.trans (congrArg (parent m) hj)⟩⟩
  have hprev (m : ℕ) (j : Σ n, Sites n) : prev m (tag (m+1) j) = tag m j :=
    Subtype.ext (hparent m j)
  let cell (m : ℕ) (a : L m) : Alg ι :=
    match a with
    | Sum.inl ⟨n,_⟩ => D n
    | Sum.inr _ => scalarAlg ι
  let C (m : ℕ) (a : K m) : Alg ι := cell m a.val
  have hC (m : ℕ) (a : K m) : IsExact (C m a) := by
    rcases a with ⟨a,ha⟩
    rcases a with ⟨n,b⟩ | a
    · exact h n
    · exact exact_scalarAlg ι
  have hCmono (m : ℕ) (a : K (m+1)) : (C m (prev m a)).set ⊆ (C (m+1) a).set := by
    rcases a with ⟨a,ha⟩
    rcases a with ⟨n,b⟩ | a
    · by_cases hn : n.val < m
      · simp [C, cell, prev, parent, hn]
      · change (C m ⟨parent m (Sum.inl ⟨n,b⟩), _⟩).set ⊆ (D n).set
        simp only [parent, dite_eq_right hn, C, cell]
        rintro _ ⟨z,rfl⟩
        exact (D n).alg.algebraMap_mem z
    · exact Set.Subset.rfl
  let stage (m : ℕ) := labelledBlockAlg (C m) (tag m) (htag m)
  refine ⟨stage, ?_, fun m => exact_labelledBlockAlg _ _ (htag m) (hC m), ?_⟩
  · intro m
    rintro _ ⟨x,rfl⟩
    let y (a : K (m+1)) : (C (m+1) a).Elem :=
      ⟨(x (prev m a)).val, hCmono m a (x (prev m a)).property⟩
    refine ⟨y, operator_ext_coeff ?_⟩
    rintro ⟨j,k⟩ ⟨j',l⟩
    change labelledBlockRep (C (m+1)) (tag (m+1)) y (delta (j,k)) (j',l) =
      labelledBlockRep (C m) (tag m) x (delta (j,k)) (j',l)
    rw [labelledBlockRep_coeff, labelledBlockRep_coeff]
    by_cases hji : j = j'
    · rw [ite_eq_left hji, ite_eq_left hji]
      exact congrArg (fun a : K m => (x a).val (delta k) l) (hprev m j)
    · simp [hji]
  · intro n f ε hε
    have := compact_starSpace n
    have hfcont : UniformContinuous (f : StarSpace n → (D n).Elem) :=
      CompactSpace.uniformContinuous_of_continuous f.continuous
    obtain ⟨δ,hδ,hf⟩ := Metric.uniformContinuous_iff.mp hfcont
      (ε/2) (by positivity)
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (by positivity : 0 < δ/2)
    let m := max (k+1) (n+1)
    have hm₁ : k < m := (Nat.lt_succ_self k).trans_le (le_max_left _ _)
    have hm₂ : n < m := (Nat.lt_succ_self n).trans_le (le_max_right _ _)
    choose repr hre using htag m
    have hlabel (a : K m) : label m (repr a) = a.val :=
      congrArg Subtype.val (hre a)
    have hsv (j j' : Σ n, Sites n) (he : label m j = label m j') (hj : j.1 < m) :
        j.1 = j'.1 := by
      have hj' : j'.1 < m := by
        by_contra! h'
        simp [label, hj, not_lt.mpr h'] at he
      let index : L m → Option ℕ
        | Sum.inl ⟨i,_⟩ => some i.val
        | Sum.inr _ => none
      simpa [index, label, hj, hj'] using congrArg index he
    have hzero (j : Σ n, Sites n) (hj : j.1 ≠ n) : sectionBlock f j = 0 := by
      simp [sectionBlock, hj]
    have hy (a : K m) : sectionBlock f (repr a) ∈ (C m a).set := by
      by_cases hj : (repr a).1 = n
      · have hCa : C m a = D n := by
          change cell m a.val = D n
          rw [← hlabel a]
          simp [cell, label, hj, hm₂]
        rw [hCa]
        simp [sectionBlock, hj]
      · rw [hzero _ hj]
        exact (C m a).alg.zero_mem
    let y (a : K m) : (C m a).Elem := ⟨sectionBlock f (repr a), hy a⟩
    let v := labelledBlockRep (C m) (tag m) y
    refine ⟨m, v, ⟨y,rfl⟩, ?_⟩
    let U (j : Σ n, Sites n) := sectionBlock f j - sectionBlock f (repr (tag m j))
    have hU (j : Σ n, Sites n) : ‖U j‖ ≤ ε/2 := by
      let j' := repr (tag m j)
      have he : label m j = label m j' := (hlabel (tag m j)).symm
      by_cases hj : j.1 = n
      · have hs := hsv j j' he (hj.symm ▸ hm₂)
        have hj' : j'.1 = n := hs.symm.trans hj
        rcases j with ⟨i,x⟩
        change i = n at hj
        subst i
        cases hrepr : repr (tag m ⟨n,x⟩) with
        | mk i x' =>
          have hi : i = n := by simpa [j', hrepr] using hj'
          subst i
          have htagEq : label m ⟨n,x⟩ = label m ⟨n,x'⟩ := by
            simpa [j', hrepr] using he
          have hsame := Sum.inl.inj (by simpa only [label, dite_eq_left hm₂] using htagEq)
          have heq : center k n x.val = center k n x'.val := by
            have hh := eq_of_heq (Sigma.mk.inj_iff.mp hsame).2
            exact congrArg (fun w => (w (⟨k,hm₁⟩ : Fin m)).val) hh
          have hd : dist x.val x'.val < δ := by
            have h₁ := hmesh k n x.val
            have h₂ := hmesh k n x'.val
            rw [← heq, dist_comm] at h₂
            have ht := dist_triangle x.val (center k n x.val) x'.val
            linarith
          have hf' : ‖f x.val - f x'.val‖ ≤ ε/2 :=
            by simpa only [dist_eq_norm] using (hf hd).le
          change ‖sectionBlock f ⟨n,x⟩ - sectionBlock f (repr (tag m ⟨n,x⟩))‖ ≤ ε/2
          rw [hrepr]
          simpa [sectionBlock] using hf'
      · have hj' : j'.1 ≠ n := fun h' => hj ((hsv j' j he.symm (h'.symm ▸ hm₂)).symm.trans h')
        change ‖sectionBlock f j - sectionBlock f j'‖ ≤ ε/2
        rw [hzero _ hj, hzero _ hj', sub_zero, norm_zero]
        positivity
    have hh : UniformBound U := ⟨ε/2,hU⟩
    have hdiff : sectionOp f - v = blockDiag U hh := by
      apply operator_ext_coeff
      rintro ⟨j,v₀⟩ ⟨i,u⟩
      change sectionOp f (delta (j,v₀)) (i,u) - v (delta (j,v₀)) (i,u) =
        blockDiag U hh (delta (j,v₀)) (i,u)
      unfold sectionOp v
      rw [blockDiag_coeff', labelledBlockRep_coeff, blockDiag_coeff']
      by_cases hji : j = i <;> simp [hji, U, y]
    have : Nonempty (Σ n, Sites n) := ⟨⟨0, ⟨_, Set.mem_range_self (0, ⟨0, by norm_num⟩)⟩⟩⟩
    rw [hdiff, norm_blockDiag]
    exact (ciSup_le hU).trans_lt (by linarith)

end CloseCStarAlgebras
