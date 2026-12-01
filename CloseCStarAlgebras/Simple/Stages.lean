module

public import CloseCStarAlgebras.Simple.Corner
import CloseCStarAlgebras.Basic.Lemmas

/-! # The carrier of the limit

The limit algebra is the closure of the union of its stages.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

open scoped CStarAlgebra

variable {ι : Type} {U : Alg ι}

private def stageSubalgebra (D : Alg ι) (k : ℕ) : StarSubalgebra ℂ (Stage U k) where
  carrier := {x | ∀ i j, (x i j).val ∈ (baseAlg D).set}
  mul_mem' := by
    classical
    intro x y hx hy i j
    simp only [Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum]
    exact (baseAlg D).alg.sum_mem fun l _ => (baseAlg D).alg.mul_mem (hx i l) (hy l j)
  add_mem' := fun hx hy i j => (baseAlg D).alg.add_mem (hx i j) (hy i j)
  algebraMap_mem' c := by
    intro i j
    rw [Matrix.algebraMap_matrix_apply]
    split
    · exact (baseAlg D).alg.algebraMap_mem c
    · exact (baseAlg D).alg.zero_mem
  star_mem' hx i j := star_mem (hx j i)

private theorem phi_stage_mem (e : Embedding U) (D : Alg ι) (k : ℕ)
    {x : Stage U k} (hx : x ∈ stageSubalgebra D k) :
    phi e k x ∈ stageSubalgebra D (k+1) := by
  intro i j
  unfold phi
  split
  · split
    · exact hx _ _
    · exact (baseAlg D).alg.zero_mem
  · split
    · exact (baseAlg D).alg.zero_mem
    · exact psi_mem D (e.hom (x (lowIndex k i.val) (lowIndex k j.val)))

theorem simpleLimit_carrier (e : Embedding U) (D : Alg ι) (hD : D.set ⊆ U.set) :
    (simpleLimit e D).set = closure (⋃ k : ℕ, theta e '' {x : Stage U k |
      ∀ i j, (x i j).val ∈ (baseAlg D).set}) := by
  classical
  choose f _ hf using theta_embedding e
  let S (k : ℕ) := (stageSubalgebra (U := U) D k).map (f k)
  have hS (k : ℕ) : (S k : Set (B (LimitIndex ι))) =
      theta e '' {x : Stage U k | ∀ i j, (x i j).val ∈ (baseAlg D).set} := by
    change f k '' (stageSubalgebra (U := U) D k : Set (Stage U k)) = _
    exact Set.image_congr fun x _ => hf k x
  have hmono : Monotone S := by
    apply monotone_nat_of_le_succ
    intro k x hx
    have hx' : x ∈ (S k : Set (B (LimitIndex ι))) := hx
    rw [hS] at hx'
    change x ∈ (S (k+1) : Set (B (LimitIndex ι)))
    rw [hS]
    obtain ⟨y, hy, rfl⟩ := hx'
    exact ⟨phi e k y, phi_stage_mem e D k hy, theta_compatible e k y⟩
  have hunion : {T | ∃ (k : ℕ) (x : Stage U k),
      (∀ i j, (x i j).val ∈ (baseAlg D).set) ∧ T = theta e x} =
      (↑(⨆ k, S k) : Set (B (LimitIndex ι))) := by
    rw [StarSubalgebra.coe_iSup_of_directed hmono.directed_le]
    simp only [hS]
    ext T
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    constructor <;> rintro ⟨k, x, hx, hT⟩ <;> exact ⟨k, x, hx, hT.symm⟩
  change closure ((StarAlgebra.adjoin ℂ {T : B (LimitIndex ι) | ∃ (k : ℕ) (x : Stage U k),
      (∀ i j, (x i j).val ∈ (baseAlg D).set) ∧ T = theta e x} :
        StarSubalgebra ℂ (B (LimitIndex ι))) : Set (B (LimitIndex ι))) = _
  rw [hunion, StarAlgebra.adjoin_eq, StarSubalgebra.coe_iSup_of_directed hmono.directed_le]
  simp only [hS]

end CloseCStarAlgebras
