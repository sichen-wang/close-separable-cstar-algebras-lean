module

public import CloseCStarAlgebras.Basic.Algebras

/-! # Star graphs

Star graphs with their rays and rational sample points, the index types of the encoding, section
operators, and the unitized c₀-sum `starSum` of the section algebras.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras
def ray (n : ℕ) (j : Fin (n+4)) (r : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((2 * Real.pi * j.val / (n+4) : ℝ) * Complex.I)
def starSet (n : ℕ) : Set ℂ := {z | ∃ j, ∃ r ∈ Set.Icc (0:ℝ) 1, z = ray n j r}
abbrev StarSpace (n : ℕ) := ↥(starSet n)
abbrev CompactStars := OnePoint (Σ n, StarSpace n)
abbrev RationalRadius := {q : ℚ // 0 ≤ q ∧ q ≤ 1}
def sample (n : ℕ) (p : Fin (n+4) × RationalRadius) : StarSpace n :=
  ⟨ray n p.1 (p.2.val:ℝ), p.1, p.2.val, ⟨by exact_mod_cast p.2.property.1,
    by exact_mod_cast p.2.property.2⟩, rfl⟩
abbrev Sites (n : ℕ) := ↥(Set.range (sample n))

private theorem continuous_ray (n : ℕ) (j : Fin (n+4)) : Continuous (ray n j) :=
  Complex.continuous_ofReal.mul continuous_const

private theorem starSet_eq_iUnion (n : ℕ) :
    starSet n = ⋃ j : Fin (n+4), ray n j '' Set.Icc (0 : ℝ) 1 := by
  ext z
  simp only [starSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, eq_comm]

private instance (n : ℕ) : CompactSpace (StarSpace n) := by
  apply isCompact_iff_compactSpace.mp
  rw [starSet_eq_iUnion]
  exact isCompact_iUnion (fun j => isCompact_Icc.image (continuous_ray n j))

theorem sample_dense (n : ℕ) : DenseRange (sample n) := by
  intro z
  obtain ⟨j, r, hr, hz⟩ := z.property
  let e : Set.Icc (0 : ℝ) 1 → StarSpace n :=
    fun x => ⟨ray n j x, j, x, x.property, rfl⟩
  have he : Continuous e :=
    ((continuous_ray n j).comp continuous_subtype_val).subtype_mk _
  let q : RationalRadius → Set.Icc (0 : ℝ) 1 := fun a =>
    ⟨a.val, by exact_mod_cast a.property.1, by exact_mod_cast a.property.2⟩
  have hd : DenseRange q := by
    intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hx₀ : x.val = 0
    · refine ⟨q ⟨0, by norm_num⟩, Set.mem_range_self _, ?_⟩
      have h : q ⟨0, by norm_num⟩ = x := Subtype.ext (by simpa [q] using hx₀.symm)
      simpa only [h, dist_self] using hε
    obtain ⟨a, ha, hb⟩ := exists_rat_btwn
      (show max 0 (x.val - ε) < x.val from max_lt (lt_of_le_of_ne x.property.1 (fun h => hx₀ h.symm))
        (sub_lt_self _ hε))
    have ha₀ : 0 ≤ (a : ℝ) := (le_max_left _ _).trans ha.le
    have ha₁ : (a : ℝ) ≤ 1 := hb.le.trans x.property.2
    refine ⟨q ⟨a, by exact_mod_cast ha₀, by exact_mod_cast ha₁⟩, Set.mem_range_self _, ?_⟩
    change dist x.val (a : ℝ) < ε
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hb.le)]
    linarith [lt_of_le_of_lt (le_max_right 0 (x.val - ε)) ha]
  have hmaps : e '' Set.range q ⊆ Set.range (sample n) := by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨(j, a), rfl⟩
  have hez : e ⟨r, hr⟩ = z := Subtype.ext hz.symm
  rw [← hez]
  exact closure_mono hmaps (mem_closure_image he.continuousAt (hd ⟨r, hr⟩))
abbrev EncIndex (ι : Type) := (Σ n, Sites n) × ι
open Classical in
def sectionBlock {ι : Type} {D : Alg ι} {n : ℕ} (f : C(StarSpace n, D.Elem))
    (j : Σ m, Sites m) : B ι :=
  if h : j.1 = n then (f (cast (congrArg StarSpace h) j.2.val)).val else 0
theorem section_bounded {ι : Type} {D : Alg ι} {n : ℕ} (f : C(StarSpace n, D.Elem)) :
    UniformBound (sectionBlock f) := by
  have hb := (isCompact_range f.continuous).isBounded
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : D.Elem) |>.mp hb
  refine ⟨max R 0, fun j => ?_⟩
  unfold sectionBlock
  split
  · rename_i hj
    have hbound := hR (Set.mem_range_self (f := f) (cast (congrArg StarSpace hj) j.2.val))
    rw [Metric.mem_closedBall, dist_zero_right] at hbound
    exact hbound.trans (le_max_left _ _)
  · simpa only [norm_zero] using le_max_right R 0
def sectionOp {ι : Type} {D : Alg ι} {n : ℕ} (f : C(StarSpace n, D.Elem)) :=
  blockDiag (sectionBlock f) (section_bounded f)
def starSum {ι : Type} (D : ℕ → Alg ι) : Alg (EncIndex ι) :=
  cstarGen {T | ∃ (n : ℕ) (f : C(StarSpace n, (D n).Elem)), T = sectionOp f}
def splitCompacts {ι : Type} (C : Alg ι) := cstarGen (C.set ∪ (compactOps ι).set)

end CloseCStarAlgebras
