module

public import CloseCStarAlgebras.Encoding.Family

/-! # Exactness does not suffice

Section 1: arbitrarily close to a fixed simple exact algebra there are simple exact algebras not
isomorphic to it, so nuclearity cannot be replaced by exactness in the close-isomorphism theorem.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

/-- Section 1, exactness cannot replace nuclearity in the close-isomorphism theorem, even for simple algebras. -/
theorem exact_not_enough :
    ∃ A : Alg WitnessIndex, SimpleExact A ∧ ∀ ε > (0:ℝ), ∃ C : Alg WitnessIndex,
      SimpleExact C ∧ dKK A.set C.set < ε ∧ ¬ IsIso A C := by
  classical
  obtain ⟨A, hA, hfamily⟩ := continuum_neighbours
  refine ⟨A, hA, fun ε hε => ?_⟩
  obtain ⟨family, hnear, hdistinct⟩ := hfamily ε hε
  have candidate (α : Bits) (hα : ¬ IsIso A (family α)) :
      ∃ C : Alg WitnessIndex, SimpleExact C ∧ dKK A.set C.set < ε ∧ ¬ IsIso A C :=
    ⟨family α, (hnear α).1, (dKK_le_dKKcb _ _).trans_lt (hnear α).2, hα⟩
  by_cases h₀ : IsIso A (family (fun _ => false))
  · apply candidate (fun _ => true)
    rintro ⟨e₁⟩
    obtain ⟨e₀⟩ := h₀
    have h := hdistinct _ _ ⟨e₀.symm.trans e₁⟩
    exact Bool.false_ne_true (congrFun h 0)
  · exact candidate (fun _ => false) h₀

end CloseCStarAlgebras
