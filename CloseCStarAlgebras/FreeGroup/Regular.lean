module

public import CloseCStarAlgebras.Basic.Algebras

/-! # Groups and regular representations

Unitary representations, the left and right regular representations, reduced group C*-algebras and
the canonical trace; the free group `G` with its word length and tree metric, `A`, the group `Γ =
SL₃(ℤ)`, `Q` and its right regular copy `Qρ`.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

variable {Λ : Type*} [Group Λ]
abbrev Rep (Λ ι : Type*) [Group Λ] := Λ →* unitary (B ι)

private theorem reindex_apply_coord {ι κ : Type*} (e : ι ≃ κ) (x : L2 ι) (j : κ) :
    reindex e x j = x (e.symm j) := by
  unfold reindex
  simpa only [e.apply_symm_apply] using (exists_reindex e).choose_spec x (e.symm j)

private theorem reindex_delta (e : ι ≃ κ) (i : ι) :
    reindex e (delta i) = delta (e i) := by
  classical
  apply lp.ext
  funext j
  rw [reindex_apply_coord]
  rcases eq_or_ne j (e i) with rfl | hj
  · simp [delta]
  · have hi : e.symm j ≠ i := fun h => hj (by simpa using congrArg e h)
    simp [delta, hi, hj]

private def reindexHom (ι : Type*) : Equiv.Perm ι →* unitary (B ι) :=
  Unitary.linearIsometryEquiv.symm.toMonoidHom.comp
    { toFun := reindex
      map_one' := by
        ext x i
        exact reindex_apply_coord (1 : Equiv.Perm ι) x i
      map_mul' := fun e f => by
        ext x i
        change reindex (e * f) x i = reindex e (reindex f x) i
        rw [reindex_apply_coord, reindex_apply_coord, reindex_apply_coord]
        rfl }

theorem regular_exists (left : Bool) : ∃ R : Rep Λ Λ, ∀ g x,
    (R g).val (delta x) = delta (if left then g*x else x*g⁻¹) := by
  cases left
  · let right : Λ →* Equiv.Perm Λ :=
      { toFun := fun g => Equiv.mulRight g⁻¹
        map_one' := by ext x; simp
        map_mul' := fun g h => by
          ext x
          change x * (g * h)⁻¹ = (x * h⁻¹) * g⁻¹
          simp [mul_assoc] }
    exact ⟨(reindexHom Λ).comp right, fun g x => reindex_delta (right g) x⟩
  · let left : Λ →* Equiv.Perm Λ :=
      { toFun := Equiv.mulLeft
        map_one' := by ext x; simp
        map_mul' := fun g h => by ext x; exact mul_assoc g h x }
    exact ⟨(reindexHom Λ).comp left, fun g x => reindex_delta (left g) x⟩
def leftReg (Λ : Type*) [Group Λ] : Rep Λ Λ := (regular_exists true).choose
def rightReg (Λ : Type*) [Group Λ] : Rep Λ Λ := (regular_exists false).choose
def reduced (Λ : Type*) [Group Λ] := cstarGen (Set.range (fun g => (leftReg Λ g).val))
def groupTrace (x : B Λ) : ℂ := x (delta 1) 1
def IsTracialState {ι : Type*} (A : Alg ι) (φ : A.Elem → ℂ) :=
  (∃ f : A.Elem →L[ℂ] ℂ, φ = f.toLinearMap.toFun) ∧ φ 1 = 1 ∧
  (∀ a, 0 ≤ (φ (star a * a)).re ∧ (φ (star a * a)).im = 0) ∧
  ∀ a b, φ (a*b) = φ (b*a)
open Classical in
/-- The finite Følner condition for left translations. -/
def FolnerAmenable (Λ : Type*) [Group Λ] : Prop :=
  ∀ (K : Finset Λ) (ε : ℝ), 0 < ε → ∃ F : Finset Λ, F.Nonempty ∧
    ∀ g ∈ K, (((F.image (fun x => g*x)) \ F).card : ℝ) < ε * F.card

abbrev G := FreeGroup ℕ
abbrev s (i : ℕ) : G := FreeGroup.of i
def wordLength (g : G) := g.toWord.length
def parent (g : G) := FreeGroup.mk g.toWord.dropLast
def prefixVertex (g : G) (n : ℕ) := FreeGroup.mk (g.toWord.take n)
def treeDist (g h : G) := wordLength (g⁻¹*h)
theorem translate_treeDist (g x y : G) : treeDist (g*x) (g*y) = treeDist x y := by
  simp [treeDist, mul_assoc]
theorem prefix_geodesic (g : G) {i j : ℕ} (h : i ≤ j) (hj : j ≤ wordLength g) :
    treeDist (prefixVertex g i) (prefixVertex g j) = j-i := by
  let w := g.toWord.take j
  have hw : FreeGroup.IsReduced w :=
    FreeGroup.isReduced_toWord.infix (List.take_prefix _ _).isInfix
  have hprod : prefixVertex g j = prefixVertex g i * FreeGroup.mk (w.drop i) := by
    rw [prefixVertex, prefixVertex, FreeGroup.mul_mk]
    have he : w.take i = g.toWord.take i := by simp [w, List.take_take, min_eq_left h]
    rw [← he, List.take_append_drop]
  rw [treeDist, hprod, inv_mul_cancel_left, wordLength, FreeGroup.toWord_mk,
    (hw.infix (List.drop_suffix _ _).isInfix).reduce_eq, List.length_drop]
  rw [show w.length = j from List.length_take.trans (min_eq_left hj)]
abbrev A := reduced G
abbrev Γ := Matrix.SpecialLinearGroup (Fin 3) ℤ
theorem gamma_countable : Countable Γ := by
  let : Countable (Matrix (Fin 3) (Fin 3) ℤ) :=
    inferInstanceAs (Countable (Fin 3 → Fin 3 → ℤ))
  exact (Subtype.val_injective :
    Function.Injective (fun g : Γ => (g : Matrix (Fin 3) (Fin 3) ℤ))).countable
attribute [instance] gamma_countable
abbrev Q := reduced Γ
def Qρ := cstarGen (Set.range fun g => (rightReg Γ g).val)

end CloseCStarAlgebras
