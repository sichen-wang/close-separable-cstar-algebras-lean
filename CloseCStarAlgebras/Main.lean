module

public import CloseCStarAlgebras.Vignati.Corona
public import CloseCStarAlgebras.Algebras.CMAP
public import CloseCStarAlgebras.Quotient.Split

/-! # Main results

The numbered results of the paper in its order, restated from the files where they are proved, and
the consequences for Vignati's conjectures and questions stated in Sections 1 and 6.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

open Filter
variable {ι κ μ : Type}

/-- Theorem 1.1: a unital separable simple exact algebra `A` on a separable Hilbert space such that
every completely bounded Kadison–Kastler ball around `A` contains continuum many pairwise
nonisomorphic unital separable simple exact algebras with the same unit. -/
theorem theorem_1_1 :
    ∃ A : Alg WitnessIndex, SimpleExact A ∧ ContinuumNeighbours A := continuum_neighbours

/-- Corollary 1.2. -/
theorem corollary_1_2 : ∃ (A : Alg WitnessIndex) (D : ℕ → Alg WitnessIndex), SimpleExact A ∧
    (∀ n, SimpleExact (D n) ∧ ¬ IsIso A (D n)) ∧
    Tendsto (fun n => dKKcb A.set (D n).set) atTop (nhds 0) ∧ CoronaConclusion A D := by
  obtain ⟨A, hA, hN⟩ := continuum_neighbours
  obtain ⟨⟨D, hD, hlim⟩, h⟩ := corona_instantiated A hA hN
  exact ⟨A, D, hA, hD, hlim, h D hD hlim⟩

/-- Section 1, Vignati's Conjecture 5.10(1) fails. -/
theorem not_conjecture_5_10_1 : ¬ ∃ ε > (0:ℝ), ∀ (ι : Type) [Countable ι] (A C : NAlg ι),
    TopologicalSpace.SeparableSpace A.Elem → TopologicalSpace.SeparableSpace C.Elem →
    dKK A.set C.set < ε → IsNIso A C := no_uniform_radius

/-- Section 1, Vignati's Conjecture 5.10(2) fails. -/
theorem not_conjecture_5_10_2 : ∃ A : NAlg WitnessIndex, TopologicalSpace.SeparableSpace A.Elem ∧
    ¬ ∃ ε > (0:ℝ), ∀ C : NAlg WitnessIndex, dKK A.set C.set < ε → IsNIso A C :=
  no_pointwise_radius

/-- Section 1, Vignati's Conjecture 5.2 fails in ZFC: coronas of separable algebras that are
isomorphic by a topologically trivial isomorphism and are not algebraically isomorphic. -/
theorem not_conjecture_5_2 :
    ∃ U V : NAlg (ℕ × WitnessIndex), TopologicalSpace.SeparableSpace U.Elem ∧
      TopologicalSpace.SeparableSpace V.Elem ∧ (∃ Ψ : CoronaIso U V, IsTopologicallyTrivial Ψ) ∧
      ¬ AlgebraicallyIsomorphic U V := corona_counterexample

/-- Section 1, condition (ii) of Vignati's Theorem 5.9 fails for the class of unital separable
simple exact algebras. -/
theorem reduced_product_condition_fails : ¬ ReducedProductRigidity SimpleExact :=
  reduced_products_fail

/-- Lemma 2.1, for `0 < t ≤ 1/2`. -/
theorem lemma_2_1 {t : ℝ} (ht : t ∈ Set.Ioc 0 (1/2)) :
    (∀ i, (piDef t (s i)).val (delta 1) 1 = (t : ℂ)) ∧
    (∀ g, FiniteDimensional ℂ
      (LinearMap.range ((piDef t g).val - (leftReg G g).val).toLinearMap)) ∧
    W t ∈ unitary _ ∧ (∀ g, W t * generator 0 g * star (W t) = generator t g) ∧
    ‖W t - 1‖ ≤ 4 * t := by
  have h : t ∈ Set.Ioo 0 1 := ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨hu, hc, hW⟩ := W_conjugates h
  exact ⟨pi_generator h, pi_finiteRank h, hu, hc, hW.trans (c_le_four_mul ⟨ht.1.le, ht.2⟩)⟩

/-- Lemma 2.2, for `0 < t ≤ 1/2` and an integer `m > 4/t²`, with the right translations acting on
`ℓ²(G × G × M)` for a nonempty type `M`. -/
theorem lemma_2_2 (M : Type*) [Nonempty M] {t : ℝ} (ht : t ∈ Set.Ioc 0 (1/2)) (m : ℕ)
    (hm : 4/t^2 < m) :
    let q := fun i : Fin m => generator t (s i.val)
    let z := fun i : Fin m => zGen M i.val
    (∀ i, q i ∈ (P t).set ∧ z i ∈ CM M) ∧
    (m:ℝ)*t ≤ ‖∑ i, leftLeg M (q i) * z i‖ ∧
    2*Real.sqrt m < (m:ℝ)*t ∧ ‖∑ i, q i ⊗ₒ z i‖ ≤ 2*Real.sqrt m :=
  deformed_norm M ⟨ht.1, by linarith [ht.2]⟩ m hm

/-- Lemma 3.1, for the Hilbert space `ℓ²(ι)`. -/
theorem lemma_3_1 (ι : Type*) :
    (∃ χ : (scalarExtension ι).Elem →⋆ₐ[ℂ] B ι, Function.Surjective χ ∧
      ∀ (T : B ι) (k : (spatialIdeal (Set.univ : Set (B ι)) (compactOps ℕ)).Elem)
        (h : leftLeg ℕ T + k.val ∈ (scalarExtension ι).set), χ ⟨leftLeg ℕ T + k.val, h⟩ = T) ∧
    ∀ (T : B ι) (k : (spatialIdeal (Set.univ : Set (B ι)) (compactOps ℕ)).Elem),
      ‖T‖ ≤ ‖leftLeg ℕ T + k.val‖ :=
  ⟨scalar_quotient ι, fun T k => stabilized_norm T k⟩

/-- Proposition 3.2, for `0 ≤ t ≤ 1/2`: the unique decomposition, the quotient map onto `P t`
with kernel `I0` and its matrix bound, the quotient `F t / I0 ≅ A`, the closed ideals, and the
trivial center. -/
theorem proposition_3_2 {t : ℝ} (ht : t ∈ Set.Icc 0 (1/2)) :
    (∀ x : (F t).Elem, ∃! kp : I0.Elem × (P t).Elem, x.val = kp.1.val + amplifyP kp.2.val) ∧
    (∃ q : (F t).Elem →⋆ₐ[ℂ] (P t).Elem, Function.Surjective q ∧
      (∀ x, q x = 0 ↔ x.val ∈ I0.set) ∧
      (∀ x (k : I0.Elem) (p : (P t).Elem), x.val = k.val + amplifyP p.val → q x = p) ∧
      IsIso (P t) A ∧ CBBound (X := (F t).set) (fun x => (q x).val) 1) ∧
    Nonempty (SplitQuotient t ≃⋆ₐ[ℂ] A.Elem) ∧
    (∀ J : Set (B HIndex), IsClosedIdealOf (F t).set J ↔ J = {0} ∨ J = I0.set ∨ J = (F t).set) ∧
    center (F t) = Set.range (algebraMap ℂ (B HIndex)) := by
  have h : t ∈ Set.Ico 0 1 := ⟨ht.1, by linarith [ht.2]⟩
  exact ⟨decomposition h, split_quotient h, quotient_iso_A h, fun J => ideals_F h J,
    (commutant_F h).2⟩

/-- Proposition 3.3. -/
theorem proposition_3_3 {t : ℝ} (ht : t ∈ Set.Ioc 0 (1/2)) : ¬ IsIso (F 0) (F t) :=
  F_not_iso ⟨ht.1, by linarith [ht.2]⟩

/-- Proposition 3.4. -/
theorem proposition_3_4 {t : ℝ} (ht : t ∈ Set.Icc 0 (1/2)) :
    ∃ T : (F 0).Elem ≃ₗ[ℂ] (F t).Elem, ActsOnSplit T ∧ T 1 = 1 ∧ NearInclusion T (8 * t) :=
  T_bounds ht

/-- Remark 3.5. -/
theorem remark_3_5 :
    (∀ t ∈ Set.Icc (0:ℝ) (1/2), HasCMAP (F t).forget ∧ ¬ IsNuclear (F t)) ∧
    (∀ t ∈ Set.Ioc (0:ℝ) (1/2), dKK (F 0).set (F t).set ≤ 16 * t ∧
      dKKcb (F 0).set (F t).set ≤ 16 * t ∧
      (∃ T : (F 0).Elem ≃ₗ[ℂ] (F t).Elem, ActsOnSplit T ∧
        CBBound (X := (F 0).set) (fun x => (T x).val) (1 + 8 * t) ∧
        CBBound (X := (F t).set) (fun x => (T.symm x).val) (1 + 8 * t)) ∧
      dcbLE (F 0) (F t) ((1 + 8 * t) ^ 2) ∧ ¬ IsIso (F 0) (F t)) ∧
    ∀ ε > (0:ℝ), ∃ t ∈ Set.Ioc (0:ℝ) (1/2), ∃ b < 1 + ε, dcbLE (F 0) (F t) b ∧
      ¬ IsIso (F 0) (F t) :=
  F_remark

/-- Lemma 4.1, for every nonzero unital C*-algebra `D`. -/
theorem lemma_4_1 [Nonempty ι] (D : Alg ι) :
    let M := (D ⊗ₛ Q) ⊗ₘ Qρ
    IsStarProjection (pD D) ∧ pD D ≠ 0 ∧ kappa (D ⊗ₛ Q) Qρ (kazhdanElem D) = 0 ∧
      ∃ e : D.Elem ≃⋆ₐ[ℂ] (corner M.forget (pD D)).Elem,
        ∀ d, (e d).val = maxOp (spElem d (1 : Q.Elem)) (1 : Qρ.Elem) * pD D :=
  kazhdan_corner_iso D

/-- Proposition 4.2, for a separable exact algebra `U` with an embedding into the Cuntz algebra and
unital subalgebras `D`, `D'` of `U`. -/
theorem proposition_4_2 [Countable ι] [Nonempty ι] (U : Alg ι)
    [TopologicalSpace.SeparableSpace U.Elem] (hU : IsExact U) (e : Embedding U) (D D' : Alg ι)
    (hD : D.set ⊆ U.set) (hD' : D'.set ⊆ U.set) :
    SimpleExact (simpleLimit e D) ∧ PInvariant (simpleLimit e D) D.forget ∧
      ∀ (T : D.Elem ≃ₗ[ℂ] D'.Elem) {η : ℝ}, NearInclusion T η →
        dKKcb (simpleLimit e D).set (simpleLimit e D').set ≤ 2 * η :=
  ⟨simpleLimit_properties U hU e D hD, simpleLimit_corner U hU e D hD,
    fun T _ h => simpleLimit_distance U hU e D D' hD hD' T h⟩

/-- Lemma 5.1. -/
theorem lemma_5_1 (S : Alg ι) [TopologicalSpace.SeparableSpace S.Elem] :
    (∀ (S' : Alg κ), IsIso S S' → ∀ D : NAlg μ, PInvariant S D ↔ PInvariant S' D) ∧
    ∃ T : Set (CornerProjection S), T.Countable ∧ ∀ p : CornerProjection S,
      ∃ q ∈ T, IsNIso (projCorner p) (projCorner q) :=
  countable_invariant S

/-- Lemma 5.2, for all bit sequences `α` and `β` (the paper takes `α = 0`). -/
theorem lemma_5_2 (α β : Bits) :
    (IsIso (encoded α) (encoded β) → α = β) ∧
    ∀ N : ℕ, (∀ n < N, α n = β n) → ∃ T : (encoded α).Elem ≃ₗ[ℂ] (encoded β).Elem, T 1 = 1 ∧
      NearInclusion T ((2:ℝ)⁻¹ ^ (N+1)) :=
  ⟨encoding_injective α β, fun N h => encoding_close α β N h⟩

/-- Lemma 6.2. -/
theorem lemma_6_2 (A C : NAlg ι) {ε : ℝ} (hε : 0 < ε) (hd : dKK A.set C.set < ε / 4) :
    ∃ f, EpsilonIso A C ε f :=
  kk_epsilon_iso A C hε hd

/-- Section 6, Question 5.8 (McKenney and Vignati's (Q2)) has a negative answer for the class of
unital separable simple exact algebras. -/
theorem negative_question_5_8 : ¬ ∃ ε > (0:ℝ), ∀ (ι κ : Type) [Countable ι] [Countable κ]
    (A : Alg ι) (C : Alg κ), SimpleExact A → SimpleExact C →
    (∃ f, EpsilonIso A.forget C.forget ε f) → IsIso A C := no_epsilon_rigidity

end CloseCStarAlgebras
