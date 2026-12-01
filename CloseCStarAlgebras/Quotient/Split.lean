module

public import CloseCStarAlgebras.Algebras.Split

/-! # The quotient by the common ideal

The quotient of `F a` by `I0` is isomorphic to `A` (Proposition 3.2(1)).
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

def splitCon (a : ℝ) := ringConGen (fun x y : (F a).Elem => x.val-y.val ∈ I0.set)
abbrev SplitQuotient (a : ℝ) := (splitCon a).Quotient
theorem split_star_compat (a : ℝ) {x y : (F a).Elem} (h : splitCon a x y) :
    splitCon a (star x) (star y) := by
  change RingConGen.Rel _ x y at h
  induction h with
  | of x y h =>
    apply RingConGen.Rel.of
    have hs : (star (x - y)).val ∈ I0.set :=
      star_mem (show (x - y).val ∈ I0.alg from h)
    rw [star_sub] at hs
    exact hs
  | refl x => exact RingConGen.Rel.refl _
  | symm _ ih => exact RingConGen.Rel.symm ih
  | trans _ _ ih₁ ih₂ => exact RingConGen.Rel.trans ih₁ ih₂
  | add _ _ ih₁ ih₂ =>
    rw [star_add, star_add]
    exact RingConGen.Rel.add ih₁ ih₂
  | mul _ _ ih₁ ih₂ =>
    rw [star_mul, star_mul]
    exact RingConGen.Rel.mul ih₂ ih₁
instance (a : ℝ) : Star (SplitQuotient a) :=
  ⟨Quotient.map' star (fun _ _ h => split_star_compat a h)⟩
/-- Proposition 3.2(1), the quotient by I₀ is isomorphic to the reduced free group algebra. -/
theorem quotient_iso_A {a : ℝ} (ha : a ∈ Set.Ico 0 1) :
    Nonempty (SplitQuotient a ≃⋆ₐ[ℂ] A.Elem) := by
  obtain ⟨q, hsurj, hzero, _, ⟨e⟩, _⟩ := split_quotient ha
  let f := q.toAlgHom
  have hker (x y : (F a).Elem) : RingCon.ker f.toRingHom x y ↔ x.val - y.val ∈ I0.set := by
    change q x = q y ↔ _
    rw [← sub_eq_zero, ← map_sub, hzero]
    rfl
  have hcon : splitCon a = RingCon.ker f.toRingHom := by
    apply le_antisymm
    · exact RingCon.ringConGen_le.mpr fun x y h => (hker x y).mpr h
    · exact fun x y h => RingConGen.Rel.of _ _ ((hker x y).mp h)
  let g₀ := (splitCon a).liftₐ f hcon.le
  let g : SplitQuotient a →⋆ₐ[ℂ] (P a).Elem :=
    { g₀ with
      map_star' := by
        rintro ⟨x⟩
        exact map_star q x }
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨x⟩ ⟨y⟩ h
      exact Quotient.sound (show splitCon a x y from hcon.symm ▸ h)
    · intro p
      obtain ⟨x, rfl⟩ := hsurj p
      exact ⟨(splitCon a).mk' x, rfl⟩
  let e₀ : SplitQuotient a ≃⋆ₐ[ℂ] (P a).Elem :=
    { Equiv.ofBijective g hg with
      map_add' := g.map_add
      map_mul' := g.map_mul
      map_star' := map_star g
      map_smul' := fun r x => map_smul g₀ r x }
  exact ⟨e₀.trans e⟩

end CloseCStarAlgebras
