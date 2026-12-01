module

public import CloseCStarAlgebras.Corona.Sums
public import CloseCStarAlgebras.Vignati.Distance

/-! # Vignati's Conjecture 5.2 and Theorem 5.9

Concrete classes and approximate-isomorphism radii, the counterexample to Conjecture 5.2 in ZFC, the
failure of condition (ii) of Theorem 5.9 for unital separable simple exact algebras, and the passage
from a positive radius to a positive Kadison–Kastler radius (Section 1).
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

/-- Section 1, the unconditional counterexample to Vignati's Conjecture 5.2. -/
theorem corona_counterexample :
    ∃ U V : NAlg (ℕ × WitnessIndex), TopologicalSpace.SeparableSpace U.Elem ∧
      TopologicalSpace.SeparableSpace V.Elem ∧ (∃ Ψ : CoronaIso U V, IsTopologicallyTrivial Ψ) ∧
      ¬ AlgebraicallyIsomorphic U V := by
  obtain ⟨A, hA, hN⟩ := continuum_neighbours
  obtain ⟨⟨D, hD, hd⟩, hall⟩ := corona_instantiated A hA hN
  exact ⟨c0Sum (fun _ => A), c0Sum D,
    separable_c0Sum (fun _ => A) (fun _ => hA.1),
    separable_c0Sum D (fun n => (hD n).1.1), hall D hD hd⟩
/-- A class of concrete C*-algebras, given by a predicate on algebras acting on every `ℓ²(ι)`. -/
abbrev ConcreteClass := ∀ {ι : Type}, NAlg ι → Prop
/-- A positive answer to Vignati's Question 5.8 for the class `K`. -/
def RigidityRadius (K : ConcreteClass) := ∃ ε > (0:ℝ), ∀ {ι κ : Type} (A : NAlg ι) (C : NAlg κ),
  K A → K C → (∃ f, EpsilonIso A C ε f) → IsNIso A C
def ReducedProductRigidity (K : Alg ℕ → Prop) := ∀ A C : ℕ → Alg ℕ,
  (∀ n, K (A n) ∧ K (C n)) →
  (∃ Ψ : CoronaIso (c0Sum A) (c0Sum C), IsTopologicallyTrivial Ψ) →
  AlgebraicallyIsomorphic (c0Sum A) (c0Sum C)

private def transferAlg {ι κ : Type} (e : B ι ≃⋆ₐ[ℂ] B κ) (A : Alg ι) : Alg κ :=
  ⟨A.alg.map e.toStarAlgHom, by
    have he := NonUnitalStarAlgHom.isometry e e.injective
    exact he.isClosedEmbedding.isClosedMap _ A.closed⟩

private def transferEquiv {ι κ : Type} (e : B ι ≃⋆ₐ[ℂ] B κ) (A : Alg ι) :
    A.Elem ≃⋆ₐ[ℂ] (transferAlg e A).Elem where
  toFun x := ⟨e x.val, ⟨x.val, x.property, rfl⟩⟩
  invFun y := ⟨e.symm y.val, by
    obtain ⟨x, hx, hxy⟩ := y.property
    have h : e.symm y.val = x := (congrArg e.symm hxy).symm.trans (e.symm_apply_apply x)
    exact h ▸ hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)
  map_mul' x y := Subtype.ext (map_mul e x.val y.val)
  map_smul' c x := Subtype.ext (map_smul e c x.val)
  map_star' x := Subtype.ext (map_star e x.val)
private theorem transferSimple {ι κ : Type} (e : B ι ≃⋆ₐ[ℂ] B κ) (A : Alg ι)
    (hA : IsSimple A.set) : IsSimple (transferAlg e A).set := by
  have he := NonUnitalStarAlgHom.isometry e e.injective
  have hmem (x : B ι) : e x ∈ (transferAlg e A).set ↔ x ∈ A.set := by
    change e x ∈ e '' A.set ↔ x ∈ A.set
    exact e.injective.mem_set_image
  have hz (x : B ι) : e x = 0 ↔ x = 0 := e.map_zero ▸ e.injective.eq_iff
  refine ⟨?_, ?_⟩
  · intro h
    apply hA.1
    ext x
    have hx := hmem x
    rw [h, Set.mem_singleton_iff, hz, ← Set.mem_singleton_iff] at hx
    exact hx.symm
  · intro J hJ
    let I := e ⁻¹' J
    have hI : IsClosedIdealOf A.set I := by
      refine ⟨hJ.1.preimage he.continuous, fun x hx => (hmem x).mp (hJ.2.1 hx), ?_, ?_, ?_, ?_⟩
      · change e 0 ∈ J
        rw [show e 0 = 0 from map_zero e]
        exact hJ.2.2.1
      · intro x hx y hy
        change e (x + y) ∈ J
        rw [show e (x + y) = e x + e y from map_add e x y]
        exact hJ.2.2.2.1 _ hx _ hy
      · intro c x hx
        change e (c • x) ∈ J
        rw [map_smul]
        exact hJ.2.2.2.2.1 c _ hx
      · intro x hx y hy
        change e (x * y) ∈ J ∧ e (y * x) ∈ J
        rw [show e (x * y) = e x * e y from map_mul e x y,
          show e (y * x) = e y * e x from map_mul e y x]
        exact hJ.2.2.2.2.2 _ ((hmem x).mpr hx) _ hy
    rcases hA.2 I hI with hzI | hall
    · left
      ext y
      obtain ⟨x, rfl⟩ := e.surjective y
      change x ∈ I ↔ e x ∈ {0}
      rw [hzI, Set.mem_singleton_iff, Set.mem_singleton_iff, hz]
    · right
      ext y
      obtain ⟨x, rfl⟩ := e.surjective y
      change x ∈ I ↔ e x ∈ (transferAlg e A).set
      rw [hall, hmem]

private theorem transferSimpleExact {ι κ : Type} (e : B ι ≃⋆ₐ[ℂ] B κ) (A : Alg ι)
    (hA : SimpleExact A) : SimpleExact (transferAlg e A) := by
  let := hA.1
  let f := transferEquiv e A
  exact ⟨f.surjective.denseRange.separableSpace (NonUnitalStarAlgHom.isometry f f.injective).continuous,
    transferSimple e A hA.2.1, (exact_iff_of_iso ⟨f⟩).mp hA.2.2⟩

private theorem transferKK {ι κ : Type} (e : B ι ≃⋆ₐ[ℂ] B κ) (A C : Alg ι) :
    dKK (transferAlg e A).set (transferAlg e C).set = dKK A.set C.set := by
  have he := NonUnitalStarAlgHom.isometry e e.injective
  have h (S : Alg ι) :
      (transferAlg e S).set ∩ Metric.closedBall 0 1 = e '' (S.set ∩ Metric.closedBall 0 1) := by
    change e '' S.set ∩ Metric.closedBall 0 1 = _
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    change (e x ∈ e '' S.set ∩ Metric.closedBall 0 1) ↔
      e x ∈ e '' (S.set ∩ Metric.closedBall 0 1)
    have hn : ‖e x‖ = ‖x‖ := by
      have hd := he.dist_eq x 0
      rw [show e 0 = 0 from map_zero e, dist_zero_right, dist_zero_right] at hd
      exact hd
    have him (t : Set (B ι)) : e x ∈ (e : B ι → B κ) '' t ↔ x ∈ t :=
      e.injective.mem_set_image
    rw [Set.mem_inter_iff, him, him, Metric.mem_closedBall, dist_zero_right, hn]
    simp only [Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
  unfold dKK
  rw [h, h]
  exact Metric.hausdorffDist_image he

/-- Section 1, failure of reduced-product rigidity for the simple exact class. -/
theorem reduced_products_fail : ¬ ReducedProductRigidity SimpleExact := by
  classical
  intro h
  obtain ⟨A, hA, hN⟩ := continuum_neighbours
  obtain ⟨D, hD, hd⟩ := (corona_instantiated A hA hN).1
  letI : Infinite WitnessIndex := by
    let p : Fin 4 × RationalRadius := (0, ⟨0, by norm_num⟩)
    let s : (Σ n, Sites n) := ⟨0, ⟨sample 0 p, Set.mem_range_self p⟩⟩
    let b : BaseIndex (EncIndex HIndex) := (((s, (1, (1, 0))), 0), 1)
    let f : ℕ → WitnessIndex := fun n => (n, b)
    exact Infinite.of_injective f (fun a b h => congrArg Prod.fst h)
  let e := conjEquiv (Classical.choice (inferInstance : Nonempty (WitnessIndex ≃ ℕ)))
  let A' := transferAlg e A
  let D' (n : ℕ) := transferAlg e (D n)
  have hA' := transferSimpleExact e A hA
  have hD' (n : ℕ) : SimpleExact (D' n) ∧ ¬ IsIso A' (D' n) := by
    refine ⟨transferSimpleExact e _ (hD n).1, ?_⟩
    rintro ⟨f⟩
    exact (hD n).2 ⟨(transferEquiv e A).trans (f.trans (transferEquiv e (D n)).symm)⟩
  have hlim : Filter.Tendsto (fun n => dKK A'.set (D' n).set) Filter.atTop (nhds 0) := by
    simp only [A', D', transferKK]
    exact squeeze_zero (fun _ => Metric.hausdorffDist_nonneg)
      (fun n => dKK_le_dKKcb A.set (D n).set) hd
  obtain ⟨htop, halg⟩ := corona_general A' D' hA'.2.1
    (fun n => ⟨(hD' n).1.2.1, (hD' n).2⟩) hlim
  exact halg (h (fun _ => A') D' (fun n => ⟨hA', (hD' n).1⟩) htop)


/-- Section 1, a positive approximate-isomorphism radius implies a positive KK radius. -/
theorem rigidity_implies_KK (K : ConcreteClass) (h : RigidityRadius K) :
    ∃ δ > (0:ℝ), ∀ {ι : Type} (A C : NAlg ι), K A → K C → dKK A.set C.set < δ → IsNIso A C := by
  obtain ⟨ε, hε, h⟩ := h
  exact ⟨ε / 4, by positivity, fun A C hA hC hd => h A C hA hC (kk_epsilon_iso A C hε hd)⟩
end CloseCStarAlgebras
