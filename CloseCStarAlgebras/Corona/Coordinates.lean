module

public import CloseCStarAlgebras.Corona.Sums

/-! # Coordinates of bounded products

The strict topology on the unit ball of the multipliers of a c₀-sum is the product of the coordinate
norm topologies, and equality modulo the c₀-sum is read off coordinatewise.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

open Filter
variable {ι : Type}
def productCoordinates (D : ℕ → Alg ι) (m : Mult (c0Sum D)) := (multiplier_product D).choose m
theorem strict_product_ball (D : ℕ → Alg ι) :
    strictBall (c0Sum D) = ⨅ n, TopologicalSpace.induced
      (fun m : MultBall (c0Sum D) => (productCoordinates D m.val) n) inferInstance := strictBall_eq_product D
theorem equal_images_mod_c0 (A : Alg ι) (D : ℕ → Alg ι)
    (hlim : Tendsto (fun n => dKK A.set (D n).set) atTop (nhds 0)) :
    ∃ Ψ : CoronaIso (c0Sum (fun _ => A)) (c0Sum D), ∀ x y,
      Ψ (dot _ x) = dot _ y ↔ Tendsto (fun n =>
        ‖((productCoordinates (fun _ => A) x) n).val - ((productCoordinates D y) n).val‖)
          atTop (nhds 0) := equal_productImages_mod_c0 A D hlim


end CloseCStarAlgebras
