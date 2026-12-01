module

public import CloseCStarAlgebras.Axioms

/-! # Nonamenability

The free group fails the finite Følner condition, so its reduced C*-algebra is not nuclear
(Remark 3.5).
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

private def cone (F : Finset G) (i : ℕ) (sign : Bool) : Finset G :=
  F.filter fun x => x.toWord.head? = some (i, sign)

private theorem cone_disjoint (F : Finset G) {i j : ℕ} {a b : Bool}
    (h : (i, a) ≠ (j, b)) : Disjoint (cone F i a) (cone F j b) := by
  refine Finset.disjoint_left.mpr fun x hx hy => h ?_
  exact Option.some.inj ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)

private theorem card_le_cones_add_boundary [DecidableEq G] (F : Finset G) (i : ℕ) :
    F.card ≤ (cone F i true ∪ cone F i false).card +
      ((F.image (fun x => s i * x)) \ F).card := by
  let boundary := (F.image fun x => s i * x) \ F
  have hsub : (F \ cone F i false).image (fun x => s i * x) ⊆
      cone F i true ∪ boundary := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hx
    have hword : x.toWord.head? ≠ some (i, false) :=
      fun h => hn (Finset.mem_filter.mpr ⟨hx, h⟩)
    apply Finset.mem_union.mpr
    by_cases hm : s i * x ∈ F
    · left
      refine Finset.mem_filter.mpr ⟨hm, ?_⟩
      change (FreeGroup.mk [(i, true)] * x).toWord.head? = some (i, true)
      rw [FreeGroup.toWord_mk_mul_eq, ite_eq_right]
      · rfl
      · exact hword
    · right
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, hm⟩
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le (cone F i true) boundary)
  rw [Finset.card_image_of_injective _ (fun _ _ h => mul_left_cancel h)] at hcard
  have hpart := Finset.card_sdiff_add_card_eq_card
    (Finset.filter_subset (fun x : G => x.toWord.head? = some (i, false)) F)
  change (F \ cone F i false).card + (cone F i false).card = F.card at hpart
  dsimp only [boundary] at hcard
  rw [Finset.card_union_of_disjoint (cone_disjoint F (by simp :
    (i, true) ≠ (i, false)))]
  omega

/-- Remark 3.5, the free group fails the finite Følner condition. -/
theorem free_nonamenable : ¬ FolnerAmenable G := by
  letI : DecidableEq G := Classical.decEq G
  intro h
  obtain ⟨F, _, hF⟩ := h {s 0, s 1} (1 / 2 : ℝ) (by norm_num)
  let cones (i : ℕ) := cone F i true ∪ cone F i false
  have hd : Disjoint (cones 0) (cones 1) := by
    dsimp only [cones]
    simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
    exact ⟨⟨cone_disjoint F (by decide), cone_disjoint F (by decide)⟩,
      ⟨cone_disjoint F (by decide), cone_disjoint F (by decide)⟩⟩
  have hsum : (cones 0).card + (cones 1).card ≤ F.card := by
    rw [← Finset.card_union_of_disjoint hd]
    exact Finset.card_le_card (Finset.union_subset
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)))
  have h₀ : (F.card : ℝ) ≤ (cones 0).card + ((F.image fun x => s 0 * x) \ F).card := by
    exact_mod_cast card_le_cones_add_boundary F 0
  have h₁ : (F.card : ℝ) ≤ (cones 1).card + ((F.image fun x => s 1 * x) \ F).card := by
    exact_mod_cast card_le_cones_add_boundary F 1
  have hsum' : ((cones 0).card : ℝ) + (cones 1).card ≤ F.card := by exact_mod_cast hsum
  have hb₀ := hF (s 0) (by simp)
  have hb₁ := hF (s 1) (by simp)
  have h₀' := h₀.trans_lt (add_lt_add_right hb₀ ((cones 0).card : ℝ))
  have h₁' := h₁.trans_lt (add_lt_add_right hb₁ ((cones 1).card : ℝ))
  linarith only [h₀', h₁', hsum']

/-- The reduced free group algebra is nonnuclear by Lance's implication. -/
theorem free_not_nuclear : ¬ IsNuclear A :=
  fun h => free_nonamenable (nuclear_amenable G h)

end CloseCStarAlgebras
