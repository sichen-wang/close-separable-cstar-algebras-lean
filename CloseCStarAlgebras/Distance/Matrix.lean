module

public import CloseCStarAlgebras.Basic.Algebras

/-! # Distances, nuclearity and exactness

Matrix amplifications, the Kadison–Kastler distance `dKK` and its completely bounded version
`dKKcb`, completely bounded estimates, the completely bounded approximation property, nuclearity,
exactness as the existence of a faithful nuclear representation, and `SimpleExact`.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

universe u

open Filter
open scoped ComplexOrder
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']
abbrev Op (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] E
abbrev Col (n : ℕ) (E : Type*) [NormedAddCommGroup E] := PiLp 2 (fun _ : Fin n => E)
theorem exists_amp (n : ℕ) (x : Matrix (Fin n) (Fin n) (Op E)) :
    ∃ a : Op (Col n E), ∀ v i, (a v) i = ∑ j, x i j (v j) := by
  let row (i : Fin n) : Col n E →L[ℂ] E :=
    ∑ j, (x i j).comp (PiLp.proj 2 (fun _ : Fin n => E) j)
  let a : Op (Col n E) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => E)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi row)
  refine ⟨a, fun v i => ?_⟩
  change row i v = _
  simp [row, PiLp.proj, PiLp.projₗ]
def amp (n : ℕ) (x : Matrix (Fin n) (Fin n) (Op E)) := (exists_amp n x).choose
def Mn (n : ℕ) (X : Set (Op E)) := amp n '' {x | ∀ i j, x i j ∈ X}
def dKK (X Y : Set (Op E)) := Metric.hausdorffDist
  (X ∩ Metric.closedBall 0 1) (Y ∩ Metric.closedBall 0 1)
def dKKcb (X Y : Set (Op E)) : ℝ := ⨆ n : ℕ, dKK (Mn n X) (Mn n Y)
private theorem dKK_le_two (X Y : Set (Op E)) : dKK X Y ≤ 2 := by
  unfold dKK
  by_cases hs : (X ∩ Metric.closedBall 0 1).Nonempty
  · by_cases ht : (Y ∩ Metric.closedBall 0 1).Nonempty
    · obtain ⟨x, hx⟩ := hs
      obtain ⟨y, hy⟩ := ht
      have within {a b : Op E} (ha : a ∈ Metric.closedBall 0 1)
          (hb : b ∈ Metric.closedBall 0 1) : dist a b ≤ 2 := by
        have h := dist_triangle_right a b (0 : Op E)
        linarith [Metric.mem_closedBall.mp ha, Metric.mem_closedBall.mp hb]
      exact Metric.hausdorffDist_le_of_mem_dist (by norm_num)
        (fun a ha => ⟨y, hy, within ha.2 hy.2⟩)
        (fun b hb => ⟨x, hx, within hb.2 hx.2⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp ht, Metric.hausdorffDist_empty]
      norm_num
  · rw [Set.not_nonempty_iff_eq_empty.mp hs, Metric.hausdorffDist_empty']
    norm_num

theorem matrixDistances_bounded (X Y : Set (Op E)) :
    BddAbove (Set.range (fun n => dKK (Mn n X) (Mn n Y))) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact dKK_le_two _ _

private def oneColumn : E ≃ₗᵢ[ℂ] Col 1 E where
  toFun x := WithLp.toLp 2 (fun _ : Fin 1 => x)
  invFun v := v 0
  left_inv x := rfl
  right_inv v := by
    ext i
    rw [show i = 0 from Subsingleton.elim _ _]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    exact Real.sqrt_sq (norm_nonneg x)

private def oneAmp : Op E ≃L[ℂ] Op (Col 1 E) :=
  ContinuousLinearEquiv.arrowCongr
    (oneColumn : E ≃ₗᵢ[ℂ] Col 1 E).toContinuousLinearEquiv
    (oneColumn : E ≃ₗᵢ[ℂ] Col 1 E).toContinuousLinearEquiv

private theorem oneAmp_norm (x : Op E) : ‖(oneAmp (E := E)) x‖ = ‖x‖ := by
  change ‖(↑(oneColumn : E ≃ₗᵢ[ℂ] Col 1 E) : E →L[ℂ] Col 1 E).comp
    (x.comp (↑(oneColumn : E ≃ₗᵢ[ℂ] Col 1 E).symm : Col 1 E →L[ℂ] E))‖ = ‖x‖
  rw [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

private theorem amp_one (x : Matrix (Fin 1) (Fin 1) (Op E)) :
    amp 1 x = (oneAmp (E := E)) (x 0 0) := by
  ext v i
  have : i = 0 := Subsingleton.elim _ _
  subst i
  change (amp 1 x v) 0 = x 0 0 (v 0)
  exact ((exists_amp 1 x).choose_spec v 0).trans (Fin.sum_univ_one _)

private theorem oneAmp_unitBall (X : Set (Op E)) :
    Mn 1 X ∩ Metric.closedBall 0 1 = (oneAmp (E := E)) '' (X ∩ Metric.closedBall 0 1) := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    rw [amp_one] at hy ⊢
    refine ⟨x 0 0, ⟨hx 0 0, ?_⟩, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, oneAmp_norm] using hy
  · rintro ⟨x, ⟨hx, hnorm⟩, rfl⟩
    refine ⟨⟨fun _ _ => x, fun _ _ => hx, amp_one _⟩, ?_⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, oneAmp_norm] using hnorm
/-- Section 1, comparison of the ordinary and completely bounded distances. -/
theorem dKK_le_dKKcb (X Y : Set (Op E)) : dKK X Y ≤ dKKcb X Y := by
  have hIso : Isometry ((oneAmp (E := E)).toFun) := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm]
    change ‖(oneAmp (E := E)) x - (oneAmp (E := E)) y‖ = ‖x - y‖
    rw [← map_sub (oneAmp (E := E)), oneAmp_norm]
  have hone : dKK (Mn 1 X) (Mn 1 Y) = dKK X Y := by
    unfold dKK
    rw [oneAmp_unitBall, oneAmp_unitBall]
    exact Metric.hausdorffDist_image hIso
  rw [← hone]
  exact le_ciSup (matrixDistances_bounded X Y) 1

/-- `‖f‖_cb ≤ c`: the matrix amplifications of `f` are bounded by `c`, with `c ≥ 0`. -/
def CBBound {X : Set (Op E)} (f : X → Op E') (c : ℝ) :=
  0 ≤ c ∧ ∀ n (x : Matrix (Fin n) (Fin n) X),
    ‖amp n (fun i j => f (x i j))‖ ≤ c * ‖amp n (fun i j => (x i j).val)‖
variable {ι κ : Type*}
def dcbLE (A : Alg ι) (C : Alg κ) (c : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ Φ : A.Elem ≃ₗ[ℂ] C.Elem, ∃ a b : ℝ,
    0 ≤ a ∧ 0 ≤ b ∧ CBBound (X := A.set) (fun x => (Φ x).val) a ∧
    CBBound (X := C.set) (fun x => (Φ.symm x).val) b ∧ a*b ≤ c+ε
def NearInclusion {A C : Alg ι} (T : A.Elem ≃ₗ[ℂ] C.Elem) (η : ℝ) :=
  CBBound (X := A.set) (fun x => (T x).val - x.val) η ∧
  CBBound (X := C.set) (fun x => (T.symm x).val - x.val) η
def HasCMAP (A : NAlg ι) := ∀ (F : Finset A.Elem) (ε : ℝ), 0 < ε →
  ∃ φ : A.Elem →ₗ[ℂ] A.Elem, FiniteDimensional ℂ (LinearMap.range φ) ∧
    CBBound (X := A.set) (fun x => (φ x).val) 1 ∧ ∀ x ∈ F, ‖φ x - x‖ < ε

abbrev CP (X Y : Type*) [NonUnitalCStarAlgebra X] [NonUnitalCStarAlgebra Y] :=
  @CompletelyPositiveMap X Y _ _ (CStarAlgebra.spectralOrder X)
    (CStarAlgebra.spectralOrder Y) (CStarAlgebra.spectralOrderedRing (A := X))
    (CStarAlgebra.spectralOrderedRing (A := Y))
def cpLinear {X Y : Type*} [NonUnitalCStarAlgebra X] [NonUnitalCStarAlgebra Y]
    (φ : CP X Y) : X →ₗ[ℂ] Y :=
  @CompletelyPositiveMap.toLinearMap X Y _ _ (CStarAlgebra.spectralOrder X)
    (CStarAlgebra.spectralOrder Y) (CStarAlgebra.spectralOrderedRing X)
    (CStarAlgebra.spectralOrderedRing Y) φ
abbrev Mat (n : ℕ) := CStarMatrix (Fin n) (Fin n) ℂ
def NuclearMap {X Y : Type*} [NonUnitalCStarAlgebra X] [NonUnitalCStarAlgebra Y]
    (f : X → Y) := ∀ (F : Finset X) (ε : ℝ), 0 < ε →
  ∃ (n : ℕ) (φ : CP X (Mat n)) (ψ : CP (Mat n) Y),
    (∀ x, ‖cpLinear φ x‖ ≤ ‖x‖) ∧ (∀ y, ‖cpLinear ψ y‖ ≤ ‖y‖) ∧
    ∀ x ∈ F, ‖cpLinear ψ (cpLinear φ x) - f x‖ < ε
def IsNuclear (A : Alg ι) := NuclearMap (id : A.Elem → A.Elem)
/-- Existence of a faithful nuclear representation (Brown–Ozawa Def. 2.3.2, p. 32). -/
def IsExact {ι : Type u} (A : Alg ι) : Prop :=
  ∃ (κ : Type u) (π : A.Elem →⋆ₐ[ℂ] B κ), Function.Injective π ∧ NuclearMap π
def SimpleExact (A : Alg ι) := TopologicalSpace.SeparableSpace A.Elem ∧ IsSimple A.set ∧ IsExact A

end CloseCStarAlgebras
