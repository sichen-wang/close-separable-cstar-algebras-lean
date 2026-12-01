module

public import CloseCStarAlgebras.FreeGroup.Regular

/-! # Kazhdan pairs

Kazhdan pairs, used to state property (T) of `Γ`.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras
def IsKazhdanPair (S : Finset Γ) (ε : ℝ) := S.Nonempty ∧ 0 < ε ∧
  ∀ (ι : Type) (π : Rep Γ ι), (∃ x : L2 ι, ‖x‖ = 1 ∧ ∀ g ∈ S, ‖(π g).val x - x‖ < ε) →
    ∃ y : L2 ι, y ≠ 0 ∧ ∀ g, (π g).val y = y

end CloseCStarAlgebras
