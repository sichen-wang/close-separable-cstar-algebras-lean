module

public import CloseCStarAlgebras.Vignati.Distance

/-! # Vignati's printed definition

The definition of ε-isomorphism printed in §2.4 of Vignati's paper tests additivity only and lets
the approximate preimages lie anywhere in the source. Under it, `ℂ` and `M₂(ℂ)` are ε-isomorphic
for every `ε > 0` although they are not isomorphic (Section 6).
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

variable {ι κ : Type}

/-- The definition of ε-isomorphism printed in §2.4 of Vignati's *Rigidity conjectures for
continuous quotients*: a map with `‖f a‖ ≤ ‖a‖` whose additive, multiplicative, adjoint and
norm defects on contractions are less than `ε`, and such that every contraction of the target is
within `ε` of the image of some element of the source. -/
def EpsilonIsoLiteral (A : NAlg ι) (C : NAlg κ) (ε : ℝ) (f : A.Elem → C.Elem) :=
  (∀ a, ‖f a‖ ≤ ‖a‖) ∧
  (∃ η : ℝ, η < ε ∧ ∀ a : A.Elem, ‖a‖ ≤ 1 →
    |‖a‖ - ‖f a‖| ≤ η ∧ ‖f (star a) - star (f a)‖ ≤ η ∧
    ∀ b : A.Elem, ‖b‖ ≤ 1 →
      ‖f (a+b) - f a - f b‖ ≤ η ∧ ‖f (a*b) - f a*f b‖ ≤ η) ∧
  ∀ b : C.Elem, ‖b‖ ≤ 1 → ∃ a : A.Elem, ‖f a - b‖ < ε

/-- All operators on `ℓ²(Fin n)`, a copy of `M_n(ℂ)`. -/
def fullMatrixAlg (n : ℕ) : Alg (Fin n) :=
  ⟨⊤, by rw [IsCStar, StarSubalgebra.coe_top]; exact isClosed_univ⟩

private def matrixScalar (n : ℕ) : ℂ →⋆ₐ[ℂ] (fullMatrixAlg (n + 1)).Elem :=
  StarAlgHom.ofId _ _

private theorem nontrivial_l2_fin (n : ℕ) : Nontrivial (L2 (Fin (n + 1))) := by
  refine ⟨⟨delta 0, 0, ?_⟩⟩
  intro h
  have h₀ := congrArg (fun x : L2 (Fin (n + 1)) => x 0) h
  simp [delta] at h₀

private theorem norm_matrixScalar (n : ℕ) (c : ℂ) : ‖matrixScalar n c‖ = ‖c‖ := by
  have := nontrivial_l2_fin n
  change ‖c • (1 : B (Fin (n + 1)))‖ = ‖c‖
  rw [norm_smul, norm_one, mul_one]

private theorem vector_finOne_eq (x : L2 (Fin 1)) : x = x 0 • delta 0 := by
  apply lp.ext
  funext i
  rw [show i = 0 from Subsingleton.elim _ _]
  simp [lp.coeFn_smul, delta]

private theorem matrixScalar_one_surjective : Function.Surjective (matrixScalar 0) := by
  intro a
  let c := a.val (delta 0) 0
  have he : a.val (delta 0) = c • delta 0 := vector_finOne_eq _
  refine ⟨c, Subtype.ext ?_⟩
  change c • (1 : B (Fin 1)) = a.val
  apply ContinuousLinearMap.ext
  intro x
  have hx : a.val x = x 0 • (c • delta 0) := by
    conv_lhs => rw [vector_finOne_eq x]
    rw [map_smul, he]
  change c • x = a.val x
  rw [hx, smul_comm, ← vector_finOne_eq x]

private def matrixScalarEquiv : ℂ ≃⋆ₐ[ℂ] (fullMatrixAlg 1).Elem := by
  refine StarAlgEquiv.ofBijective (matrixScalar 0) ⟨?_, matrixScalar_one_surjective⟩
  intro c d h
  have hzero : ‖matrixScalar 0 (c - d)‖ = 0 := by rw [map_sub, h, sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp ((norm_matrixScalar _ _).symm.trans hzero))

private theorem finiteDimensional_l2_fin (n : ℕ) : FiniteDimensional ℂ (L2 (Fin n)) :=
  FiniteDimensional.of_injective
    (LinearMap.pi fun i => lp.evalₗ (fun _ : Fin n => ℂ) 2 i)
    (fun _ _ h => lp.ext h)

private theorem exists_dense_matrix_contractions :
    ∃ u : ℕ → {x : (fullMatrixAlg 2).Elem // ‖x‖ ≤ 1}, DenseRange u := by
  have := finiteDimensional_l2_fin 2
  have : ProperSpace (B (Fin 2)) := FiniteDimensional.proper_rclike ℂ _
  have : Nonempty {x : (fullMatrixAlg 2).Elem // ‖x‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  exact TopologicalSpace.exists_dense_seq _

/-- Section 1: under the printed definition, `ℂ` and `M₂(ℂ)` are `ε`-isomorphic for every
`ε > 0`. -/
theorem literal_epsilonIso_degenerate (ε : ℝ) (hε : 0 < ε) :
    ∃ f, EpsilonIsoLiteral (fullMatrixAlg 1).forget (fullMatrixAlg 2).forget ε f := by
  classical
  obtain ⟨u, hu⟩ := exists_dense_matrix_contractions
  let A := (fullMatrixAlg 1).Elem
  let C := (fullMatrixAlg 2).Elem
  let g : A →⋆ₐ[ℂ] C := (matrixScalar 1).comp matrixScalarEquiv.symm.toStarAlgHom
  have hg (a : A) : ‖g a‖ = ‖a‖ := by
    obtain ⟨c, rfl⟩ := matrixScalarEquiv.surjective a
    change ‖matrixScalar 1 (matrixScalarEquiv.symm (matrixScalarEquiv c))‖ =
      ‖matrixScalar 0 c‖
    rw [matrixScalarEquiv.symm_apply_apply, norm_matrixScalar, norm_matrixScalar]
  let s : ℕ → A := fun n => matrixScalarEquiv ((n + 3 : ℕ) : ℂ)
  have hs : Function.Injective s := by
    intro m n h
    have hmn := Nat.cast_injective (R := ℂ) (matrixScalarEquiv.injective h)
    omega
  have hs_norm (n : ℕ) : 2 < ‖s n‖ := by
    change 2 < ‖matrixScalar 0 ((n + 3 : ℕ) : ℂ)‖
    rw [norm_matrixScalar, Complex.norm_natCast, Nat.cast_add, Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  let f : A → C := fun a =>
    if ‖a‖ ≤ 2 then g a else Function.extend s (fun n => (u n).val) 0 a
  have hf_inside (a : A) (ha : ‖a‖ ≤ 2) : f a = g a := ite_eq_left ha
  have hf_code (n : ℕ) : f (s n) = (u n).val := by
    simp only [f, ite_eq_right (not_le.mpr (hs_norm n)), hs.extend_apply]
  refine ⟨f, ?_⟩
  change (∀ a : A, ‖f a‖ ≤ ‖a‖) ∧ _ ∧ _
  refine ⟨?_, ⟨0, hε, ?_⟩, ?_⟩
  · intro a
    by_cases ha : ‖a‖ ≤ 2
    · rw [hf_inside a ha, hg]
    · by_cases h : ∃ n, s n = a
      · obtain ⟨n, rfl⟩ := h
        rw [hf_code]
        exact (u n).property.trans ((by norm_num : (1 : ℝ) ≤ 2).trans (hs_norm n).le)
      · simp only [f, ite_eq_right ha, Function.extend_apply' _ _ _ h, Pi.zero_apply, norm_zero]
        exact norm_nonneg _
  · intro a ha
    change A at a
    change ‖a‖ ≤ 1 at ha
    have hfa := hf_inside a (ha.trans (by norm_num))
    have hstar : f (star a) = g (star a) :=
      hf_inside _ (by rw [norm_star]; exact ha.trans (by norm_num))
    refine ⟨?_, ?_, ?_⟩
    · change |‖a‖ - ‖f a‖| ≤ 0
      rw [hfa, hg, sub_self, abs_zero]
    · change ‖f (star a) - star (f a)‖ ≤ 0
      rw [hfa, hstar, map_star, sub_self, norm_zero]
    · intro b hb
      change A at b
      change ‖b‖ ≤ 1 at hb
      have hfb := hf_inside b (hb.trans (by norm_num))
      have hadd : f (a + b) = g (a + b) :=
        hf_inside _ ((norm_add_le a b).trans (by linarith))
      have hmul : f (a * b) = g (a * b) := hf_inside _ (calc
        ‖a * b‖ ≤ ‖a‖ * ‖b‖ := norm_mul_le a b
        _ ≤ 1 * ‖b‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg b)
        _ ≤ 2 := by linarith)
      change ‖f (a + b) - f a - f b‖ ≤ 0 ∧ ‖f (a * b) - f a * f b‖ ≤ 0
      have g_add : g (a + b) = g a + g b := g.map_add' a b
      have g_mul : g (a * b) = g a * g b := g.map_mul' a b
      constructor
      · rw [hadd, hfa, hfb, g_add, add_sub_cancel_left, sub_self, norm_zero]
      · rw [hmul, hfa, hfb, g_mul, sub_self, norm_zero]
  · intro b hb
    change C at b
    change ‖b‖ ≤ 1 at hb
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp hu ⟨b, hb⟩ ε hε
    refine ⟨s n, ?_⟩
    change ‖f (s n) - b‖ < ε
    rw [hf_code, ← dist_eq_norm, dist_comm]
    exact hn

/-- `ℂ` and `M₂(ℂ)` are not isomorphic. -/
theorem fullMatrixAlg_one_not_iso_two : ¬ IsIso (fullMatrixAlg 1) (fullMatrixAlg 2) := by
  intro ⟨e⟩
  have comm (a b : (fullMatrixAlg 1).Elem) : a * b = b * a := by
    obtain ⟨c, rfl⟩ := matrixScalarEquiv.surjective a
    obtain ⟨d, rfl⟩ := matrixScalarEquiv.surjective b
    rw [← map_mul, ← map_mul, mul_comm c d]
  have comm₂ (a b : (fullMatrixAlg 2).Elem) : a * b = b * a := by
    apply e.symm.injective
    rw [map_mul, map_mul]
    exact comm _ _
  let unit (i j : Fin 2) : (fullMatrixAlg 2).Elem :=
    ⟨(lp.evalCLM ℂ (fun _ : Fin 2 => ℂ) 2 j).smulRight (delta i),
      StarSubalgebra.mem_top⟩
  have unit_apply (i j : Fin 2) (x : L2 (Fin 2)) : (unit i j).val x = x j • delta i := rfl
  have h := congrArg (fun a : (fullMatrixAlg 2).Elem => a.val (delta 0) 0)
    (comm₂ (unit 0 1) (unit 1 0))
  change ((unit 0 1).val ((unit 1 0).val (delta 0))) 0 =
    ((unit 1 0).val ((unit 0 1).val (delta 0))) 0 at h
  simp [unit_apply, delta, lp.single_apply] at h
