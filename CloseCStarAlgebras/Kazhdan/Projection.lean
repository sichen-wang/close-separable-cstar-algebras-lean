module

public import CloseCStarAlgebras.MaxTensor.Universal
public import CloseCStarAlgebras.Axioms
public import CloseCStarAlgebras.Basic.Lemmas

/-! # Kazhdan projections

Invariant vectors and the uniform spectral gap of a Kazhdan pair, the diagonal representation, the
projection `pD`, and Lemma 4.1: its image in the minimal tensor product is zero and its corner is
isomorphic to the coefficient algebra.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

open Filter
open scoped InnerProductSpace Topology CStarAlgebra
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 500000
variable {ι : Type}
def invariantSpace (π : Rep Γ ι) : Submodule ℂ (L2 ι) :=
  ⨅ g : Γ, LinearMap.ker ((π g).val - 1).toLinearMap
theorem invariant_complete (π : Rep Γ ι) : CompleteSpace (invariantSpace π) := by
  have hc : IsClosed ((invariantSpace π : Submodule ℂ (L2 ι)) : Set (L2 ι)) := by
    rw [invariantSpace, Submodule.coe_iInf]
    exact isClosed_iInter fun g => ContinuousLinearMap.isClosed_ker ((π g).val - 1)
  exact hc.completeSpace_coe

private theorem mem_invariantSpace (π : Rep Γ ι) (x : L2 ι) :
    x ∈ invariantSpace π ↔ ∀ g, (π g).val x = x := by
  simp [invariantSpace, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]

def invariantProjection (π : Rep Γ ι) : B ι :=
  letI := invariant_complete π
  (invariantSpace π).starProjection
def average (S : Finset Γ) (π : Rep Γ ι) : B ι := (1/2 : ℝ) • (1 : B ι) +
  (1/(4*S.card) : ℝ) • ∑ g ∈ S, ((π g).val + star (π g).val)

private theorem rep_apply_mul (π : Rep Γ ι) (g h : Γ) (x : L2 ι) :
    (π (g*h)).val x = (π g).val ((π h).val x) := by rw [map_mul]; rfl

private theorem rep_apply_one (π : Rep Γ ι) (x : L2 ι) :
    (π 1).val x = x := by rw [map_one]; rfl

private theorem rep_star (π : Rep Γ ι) (g : Γ) :
    star (π g).val = (π g⁻¹).val := by
  rw [map_inv, ← Unitary.star_eq_inv]
  rfl

private theorem rep_mem_orthogonal (π : Rep Γ ι) (g : Γ) {x : L2 ι}
    (hx : x ∈ (invariantSpace π)ᗮ) : (π g).val x ∈ (invariantSpace π)ᗮ := by
  apply ((invariantSpace π).mem_orthogonal' _).2
  intro y hy
  rw [← (mem_invariantSpace π y).1 hy g, Unitary.inner_map_map]
  exact ((invariantSpace π).mem_orthogonal' _).1 hx y hy

private theorem kazhdan_displacement {S : Finset Γ} {ε : ℝ} (h : IsKazhdanPair S ε)
    (π : Rep Γ ι) {x : L2 ι} (hx : x ∈ (invariantSpace π)ᗮ) (hx₀ : x ≠ 0) :
    ∃ g ∈ S, ε * ‖x‖ ≤ ‖(π g).val x - x‖ := by
  let W := (invariantSpace π)ᗮ
  obtain ⟨I, b, _⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := W)
  let f (g : Γ) : W →ₗᵢ[ℂ] W :=
    { toLinearMap := ((π g).val.restrict fun _ hx => rep_mem_orthogonal π g hx).toLinearMap
      norm_map' := fun y => Unitary.norm_map (π g) y.val }
  have hf (g : Γ) (y : W) : (f g y).val = (π g).val y.val := rfl
  let U (g : Γ) : W ≃ₗᵢ[ℂ] W :=
    LinearIsometryEquiv.ofSurjective (f g) (fun y => ⟨f g⁻¹ y, by
      apply Subtype.ext
      rw [hf, hf, ← rep_apply_mul, mul_inv_cancel, rep_apply_one]⟩)
  have hU (g : Γ) (y : W) : (U g y).val = (π g).val y.val := by
    exact hf g y
  let ρ : Γ →* (L2 I ≃ₗᵢ[ℂ] L2 I) :=
    { toFun := fun g => b.repr.symm.trans ((U g).trans b.repr)
      map_one' := by
        ext1 y
        change b.repr (U 1 (b.repr.symm y)) = y
        apply b.repr.symm.injective
        simp only [LinearIsometryEquiv.symm_apply_apply]
        exact Subtype.ext (hU 1 _ |>.trans (rep_apply_one π _))
      map_mul' := fun g k => by
        ext1 y
        change b.repr (U (g*k) (b.repr.symm y)) =
          b.repr (U g (b.repr.symm (b.repr (U k (b.repr.symm y)))))
        rw [LinearIsometryEquiv.symm_apply_apply]
        congr 1
        exact Subtype.ext (by simp only [hU, rep_apply_mul]) }
  let σ : Rep Γ I := Unitary.linearIsometryEquiv.symm.toMonoidHom.comp ρ
  have hσ (g : Γ) (y : W) : (σ g).val (b.repr y) = b.repr (U g y) := by
    change (ρ g) (b.repr y) = _
    change b.repr (U g (b.repr.symm (b.repr y))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  by_contra! hsmall
  let z : W := ⟨x, hx⟩
  let r : ℂ := ↑‖x‖⁻¹
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx₀
  have hr : ‖r‖ = ‖x‖⁻¹ := by simp [r]
  have hz : ‖r • z‖ = 1 := by
    rw [norm_smul, hr]
    exact inv_mul_cancel₀ hn.ne'
  obtain ⟨y, hy, hfixed⟩ := h.2.2 I σ ⟨b.repr (r • z), (b.repr.norm_map _).trans hz, by
    intro g hg
    rw [hσ, ← map_sub, b.repr.norm_map, map_smul, ← smul_sub, norm_smul, hr]
    change ‖x‖⁻¹ * ‖((U g z - z : W) : L2 ι)‖ < ε
    change ‖x‖⁻¹ * ‖(U g z).val - x‖ < ε
    rw [hU, ← div_eq_inv_mul]
    exact (div_lt_iff₀ hn).2 (hsmall g hg)⟩
  let y' := b.repr.symm y
  have hfix (g : Γ) : (π g).val y'.val = y'.val := by
    have hgy := hfixed g
    rw [← b.repr.apply_symm_apply y, hσ] at hgy
    exact (hU g y').symm.trans (congrArg Subtype.val (b.repr.injective hgy))
  have hzero : y'.val = 0 := by
    have hmem : y'.val ∈ invariantSpace π ⊓ W :=
      ⟨(mem_invariantSpace π _).2 hfix, y'.property⟩
    rwa [show invariantSpace π ⊓ W = ⊥ from (invariantSpace π).inf_orthogonal_eq_bot,
      Submodule.mem_bot] at hmem
  apply hy
  rw [← b.repr.apply_symm_apply y]
  exact (congrArg b.repr (Subtype.ext hzero)).trans (map_zero b.repr)

private theorem average_selfAdjoint (S : Finset Γ) (π : Rep Γ ι) :
    IsSelfAdjoint (average S π) := by
  have hs (g : Γ) : IsSelfAdjoint ((π g).val + star (π g).val) := by
    change star ((π g).val + star (π g).val) = _
    rw [star_add ((π g).val) (star (π g).val), star_star, add_comm]
  have hsum : IsSelfAdjoint (∑ g ∈ S, ((π g).val + star (π g).val)) := by
    change star (∑ g ∈ S, ((π g).val + star (π g).val)) = _
    rw [star_sum S (fun g => (π g).val + star (π g).val)]
    exact Finset.sum_congr rfl fun g _ => (hs g).star_eq
  have h1 : IsSelfAdjoint (1 : B ι) := star_one (B ι)
  change IsSelfAdjoint (((↑(1/2 : ℝ) : ℂ) • (1 : B ι)) +
    (↑(1/(4*S.card) : ℝ) : ℂ) • ∑ g ∈ S, ((π g).val + star (π g).val))
  have hsmul (r : ℝ) (a : B ι) (ha : IsSelfAdjoint a) :
      IsSelfAdjoint ((r : ℂ) • a) := by
    change star ((r : ℂ) • a) = _
    rw [star_smul (r : ℂ) a, ha.star_eq]
    change (starRingEnd ℂ) (r : ℂ) • a = (r : ℂ) • a
    rw [Complex.conj_ofReal]
  exact IsSelfAdjoint.add (R := B ι) (hsmul _ _ h1) (hsmul _ _ hsum)

private theorem average_apply (S : Finset Γ) (π : Rep Γ ι) (x : L2 ι) :
    average S π x = (1/2 : ℝ) • x +
      (1/(4*S.card) : ℝ) • ∑ g ∈ S, ((π g).val x + (star (π g).val) x) := by
  simp only [average, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.sum_apply]

private theorem average_fixed (S : Finset Γ) (hS : S.Nonempty) (π : Rep Γ ι)
    {x : L2 ι} (hx : x ∈ invariantSpace π) : average S π x = x := by
  have ht : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  simp only [average_apply, rep_star, (mem_invariantSpace π x).1 hx,
    Finset.sum_const, ← two_smul ℝ x, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← add_smul]
  have he : (1/2 : ℝ) + (1/(4*S.card) : ℝ) * (S.card * 2) = 1 := by
    field_simp
    <;> ring
  rw [he, one_smul]

private theorem average_mem_orthogonal (S : Finset Γ) (π : Rep Γ ι) {x : L2 ι}
    (hx : x ∈ (invariantSpace π)ᗮ) : average S π x ∈ (invariantSpace π)ᗮ := by
  let W := (invariantSpace π)ᗮ
  rw [average_apply]
  apply W.add_mem
  · exact (W.restrictScalars ℝ).smul_mem _ hx
  · apply (W.restrictScalars ℝ).smul_mem
    refine W.sum_mem fun g _ => W.add_mem (rep_mem_orthogonal π g hx) ?_
    rw [rep_star]
    exact rep_mem_orthogonal π g⁻¹ hx

private theorem average_energy (S : Finset Γ) (hS : S.Nonempty) (π : Rep Γ ι)
    (x : L2 ι) :
    (⟪average S π x, x⟫_ℂ).re =
      ‖x‖ ^ 2 - (1/(4*S.card) : ℝ) * ∑ g ∈ S, ‖(π g).val x - x‖ ^ 2 := by
  have ht : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  have hs (g : Γ) :
      (⟪(π g).val x + (star (π g).val) x, x⟫_ℂ).re =
        2 * ‖x‖ ^ 2 - ‖(π g).val x - x‖ ^ 2 := by
    rw [inner_add_left, Complex.add_re, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
    change RCLike.re ⟪(π g).val x, x⟫_ℂ + RCLike.re ⟪x, (π g).val x⟫_ℂ = _
    rw [inner_re_symm x, norm_sub_sq (𝕜 := ℂ), Unitary.norm_map]
    ring
  have hxnorm : (⟪x, x⟫_ℂ).re = ‖x‖^2 := by
    change RCLike.re ⟪x, x⟫_ℂ = ‖x‖^2
    exact inner_self_eq_norm_sq (𝕜 := ℂ) x
  simp only [average_apply, inner_add_left, inner_smul_left_eq_smul, Complex.add_re,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, hxnorm]
  rw [sum_inner, Complex.re_sum]
  simp only [hs, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul]
  field_simp
  <;> ring

private theorem average_projection_identities (S : Finset Γ) (hS : S.Nonempty)
    (π : Rep Γ ι) :
    let P := invariantProjection π
    average S π * P = P ∧ P * average S π = P ∧ P * P = P := by
  letI := invariant_complete π
  let P := (invariantSpace π).starProjection
  change average S π * P = P ∧ P * average S π = P ∧ P * P = P
  have hl : average S π * P = P :=
    ContinuousLinearMap.ext fun x => average_fixed S hS π ((invariantSpace π).starProjection_apply_mem x)
  have hP : star P = P := isSelfAdjoint_starProjection _
  have hA : star (average S π) = average S π := average_selfAdjoint S π
  exact ⟨hl, by simpa only [star_mul, hP, hA] using congrArg star hl,
    (invariantSpace π).isIdempotentElem_starProjection⟩

theorem uniform_spectral_gap {S : Finset Γ} {ε : ℝ} (h : IsKazhdanPair S ε) :
    ∃ q ∈ Set.Ico (0:ℝ) 1, ∀ (ι : Type) (π : Rep Γ ι) (n : ℕ),
      ‖average S π ^ n - invariantProjection π‖ ≤ q^n := by
  let δ := min ε 1
  let c : ℝ := 1/(4*S.card)
  let q := 1 - c * δ^2
  have hδ : 0 < δ := lt_min h.2.1 zero_lt_one
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  have hm : (1 : ℝ) ≤ S.card := by exact_mod_cast h.1.card_pos
  have hc : 0 < c := by dsimp [c]; positivity
  have hc₄ : c * (4*S.card) = 1 := by
    dsimp [c]
    exact one_div_mul_cancel (by positivity)
  have hq : 0 ≤ q := by
    have hh : δ^2 ≤ 4 * (S.card : ℝ) := by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hδ₁)]
    linarith [mul_le_mul_of_nonneg_left hh hc.le]
  refine ⟨q, ⟨hq, sub_lt_self _ (mul_pos hc (sq_pos_of_pos hδ))⟩, fun ι π n => ?_⟩
  letI := invariant_complete π
  let P := (invariantSpace π).starProjection
  let A := average S π
  let T := A - P
  have hP : star P = P := isSelfAdjoint_starProjection _
  have hA : star A = A := average_selfAdjoint S π
  have hT : IsSelfAdjoint T := (show IsSelfAdjoint A from hA).sub hP
  have hform (x : L2 ι) : 0 ≤ (⟪T x, x⟫_ℂ).re ∧ (⟪T x, x⟫_ℂ).re ≤ q * ‖x‖^2 := by
    let v := x - P x
    have hv : v ∈ (invariantSpace π)ᗮ := (invariantSpace π).sub_starProjection_mem_orthogonal x
    have hTx : T x = A v := by
      change A x - P x = A (x - P x)
      rw [map_sub, average_fixed S h.1 π ((invariantSpace π).starProjection_apply_mem x)]
    have hinner : (⟪T x, x⟫_ℂ).re = (⟪A v, v⟫_ℂ).re := by
      have hAv := average_mem_orthogonal S π hv
      have hz := ((invariantSpace π).mem_orthogonal' _).1 hAv _ ((invariantSpace π).starProjection_apply_mem x)
      rw [hTx, show x = v + P x by dsimp [v]; abel, inner_add_right, hz, add_zero]
    rw [hinner, average_energy S h.1 π v]
    have hsum : (∑ g ∈ S, ‖(π g).val v - v‖^2) ≤ (4*S.card : ℝ) * ‖v‖^2 := by
      calc
        _ ≤ ∑ _g ∈ S, 4 * ‖v‖^2 := Finset.sum_le_sum fun g _ => by
          have hg := norm_sub_le ((π g).val v) v
          rw [Unitary.norm_map] at hg
          have hg' : ‖(π g).val v - v‖ ≤ 2 * ‖v‖ := by linarith
          calc
            _ ≤ (2 * ‖v‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hg' _
            _ = _ := by ring
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
    constructor
    · have hmul := mul_le_mul_of_nonneg_left hsum hc.le
      rw [← mul_assoc, hc₄, one_mul] at hmul
      exact sub_nonneg.mpr hmul
    · have hvn : ‖v‖ ≤ ‖x‖ := by
        have hep := (invariantSpace π).starProjection_orthogonal_val x
        change ‖x - (invariantSpace π).starProjection x‖ ≤ ‖x‖
        rw [← hep]
        exact _root_.Submodule.norm_starProjection_apply_le _ _
      by_cases hv₀ : v = 0
      · simpa [hv₀] using mul_nonneg hq (sq_nonneg ‖x‖)
      obtain ⟨g, hg, hdis⟩ := kazhdan_displacement h π hv hv₀
      have hsmall := mul_le_mul_of_nonneg_right (min_le_left ε 1) (norm_nonneg v)
      have hsum₀ : δ^2 * ‖v‖^2 ≤ ∑ g ∈ S, ‖(π g).val v - v‖^2 := by
        rw [← mul_pow]
        exact (pow_le_pow_left₀ (by positivity) (hsmall.trans hdis) 2).trans
          (Finset.single_le_sum (fun i _ => sq_nonneg ‖(π i).val v - v‖) hg)
      calc
        _ ≤ q * ‖v‖^2 := by
          dsimp [q]
          linarith [mul_le_mul_of_nonneg_left hsum₀ hc.le]
        _ ≤ q * ‖x‖^2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hvn _) hq
  have hnorm : ‖T‖ ≤ q := by
    rw [T.norm_eq_iSup_rayleighQuotient hT.isSymmetric]
    apply ciSup_le
    intro x
    change |(⟪T x, x⟫_ℂ).re / ‖x‖^2| ≤ q
    rw [abs_of_nonneg (div_nonneg (hform x).1 (sq_nonneg _))]
    by_cases hx : x = 0
    · simpa [hx] using hq
    exact (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))).2 (hform x).2
  obtain ⟨hAP, hPA, hPP⟩ := average_projection_identities S h.1 π
  change A * P = P at hAP
  change P * A = P at hPA
  change P * P = P at hPP
  have hpow (k : ℕ) : T^(k+1) = A^(k+1) - P := by
    have hp (j : ℕ) : A^j * P = P := by
      induction j with
      | zero => rw [pow_zero, one_mul]
      | succ j ih => rw [pow_succ, mul_assoc, hAP, ih]
    induction k with
    | zero => simp [T]
    | succ k ih =>
      rw [pow_succ T, ih, show T = A - P from rfl, sub_mul, mul_sub, mul_sub,
        hp, hPA, hPP, ← pow_succ, sub_self, sub_zero]
  change ‖A^n - P‖ ≤ q^n
  cases n with
  | zero =>
    rw [pow_zero, pow_zero, ← (invariantSpace π).starProjection_orthogonal']
    exact _root_.Submodule.starProjection_norm_le _
  | succ n =>
    rw [← hpow n]
    exact (norm_pow_le' _ n.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg _) hnorm _)
theorem regular_mem (g : Γ) : (leftReg Γ g).val ∈ Q.set ∧ (rightReg Γ g).val ∈ Qρ.set := by
  constructor <;>
    exact subset_closure (StarAlgebra.subset_adjoin ℂ _ ⟨g, rfl⟩)
def uΓ (g : Γ) : Q.Elem := ⟨_, (regular_mem g).1⟩
def vΓ (g : Γ) : Qρ.Elem := ⟨_, (regular_mem g).2⟩
abbrev DiagonalIndex (D : Alg ι) := MaxIndex (D ⊗ₛ Q) Qρ
def diagElem (D : Alg ι) (g : Γ) := maxElem (spElem (1 : D.Elem) (uΓ g)) (vΓ g)

private theorem one_tensor_one {κ : Type} : (1 : B ι) ⊗ₒ (1 : B κ) = 1 := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num)
  have hh (p : ι × κ) : ((1 : B ι) ⊗ₒ (1 : B κ)) (delta p) = delta p := by
    obtain ⟨i,k⟩ := p
    apply lp.ext
    funext p
    obtain ⟨j, l⟩ := p
    rw [tensor_coeff]
    change delta i j * delta k l = delta (i,k) (j,l)
    by_cases hij : j = i <;> by_cases hkl : l = k <;>
      simp [delta, lp.single_apply, Prod.mk.injEq, hij, hkl]
  intro p
  ext1
  have hd : lp.single 2 p (1 : ℂ) = delta p := by
    apply lp.ext
    funext j
    by_cases hj : j = p <;> simp [delta, lp.single_apply, hj]
  simpa only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
    one_apply_eq_self, hd] using hh p

private theorem spatial_regular_unitary (D : Alg ι) (g : Γ) :
    spElem (1 : D.Elem) (uΓ g) ∈ unitary (D ⊗ₛ Q).Elem := by
  have hu := (leftReg Γ g).property
  constructor <;> apply Subtype.ext
  · change star ((1 : B ι) ⊗ₒ (leftReg Γ g).val) *
      ((1 : B ι) ⊗ₒ (leftReg Γ g).val) = 1
    rw [tensor_star, tensor_mul, star_one, mul_one, hu.1, one_tensor_one]
  · change ((1 : B ι) ⊗ₒ (leftReg Γ g).val) *
      star ((1 : B ι) ⊗ₒ (leftReg Γ g).val) = 1
    rw [tensor_star, tensor_mul, star_one, mul_one, hu.2, one_tensor_one]

private theorem spatial_regular_mul (D : Alg ι) (g h : Γ) :
    spElem (1 : D.Elem) (uΓ (g*h)) =
      spElem (1 : D.Elem) (uΓ g) * spElem (1 : D.Elem) (uΓ h) := by
  apply Subtype.ext
  change (1 : B ι) ⊗ₒ (leftReg Γ (g*h)).val =
    ((1 : B ι) ⊗ₒ (leftReg Γ g).val) * ((1 : B ι) ⊗ₒ (leftReg Γ h).val)
  rw [map_mul, tensor_mul, mul_one]
  rfl

private theorem right_regular_unitary (g : Γ) : vΓ g ∈ unitary Qρ.Elem :=
  ⟨Subtype.ext (rightReg Γ g).property.1, Subtype.ext (rightReg Γ g).property.2⟩

private theorem right_regular_mul (g h : Γ) : vΓ (g*h) = vΓ g * vΓ h := by
  apply Subtype.ext
  exact congrArg (fun x : unitary (B Γ) => x.val) (map_mul (rightReg Γ) g h)

theorem diagonal_rep_exists (D : Alg ι) :
    ∃ π : Rep Γ (DiagonalIndex D), ∀ g, (π g).val = (diagElem D g).val := by
  let a (g : Γ) := spElem (1 : D.Elem) (uΓ g)
  let U (g : Γ) (p : Pairs (D ⊗ₛ Q) Qρ) : unitary (B (PairIndex (D ⊗ₛ Q) Qρ)) :=
    ⟨p.first (a g) * p.second (vΓ g),
      (unitary (B (PairIndex (D ⊗ₛ Q) Qρ))).mul_mem
        ⟨by rw [← map_star, ← map_mul, (spatial_regular_unitary D g).1, map_one],
         by rw [← map_star, ← map_mul, (spatial_regular_unitary D g).2, map_one]⟩
        ⟨by rw [← map_star, ← map_mul, (right_regular_unitary g).1, map_one],
         by rw [← map_star, ← map_mul, (right_regular_unitary g).2, map_one]⟩⟩
  let w (g : Γ) : unitary (B (DiagonalIndex D)) :=
    ⟨maxOp (a g) (vΓ g), blockDiag_unitary (U g) (pair_bounded (a g) (vΓ g))⟩
  have hw (g h : Γ) : w (g*h) = w g * w h := by
    apply Subtype.ext
    change maxOp (a (g*h)) (vΓ (g*h)) = maxOp (a g) (vΓ g) * maxOp (a h) (vΓ h)
    have hmul (p : Pairs (D ⊗ₛ Q) Qρ) :
        p.first (a g) * p.second (vΓ g) * (p.first (a h) * p.second (vΓ h)) =
          p.first (a (g*h)) * p.second (vΓ (g*h)) := by
      rw [show a (g*h) = a g * a h from spatial_regular_mul D g h, right_regular_mul,
        map_mul, map_mul, mul_assoc, ← mul_assoc (p.second _), ← (p.commute (a h) (vΓ g)).eq]
      simp only [mul_assoc]
    have he := funext hmul
    unfold maxOp
    rw [blockDiag_mul _ _ _ _ (he.symm ▸ pair_bounded (a (g*h)) (vΓ (g*h)))]
    congr 1
    exact he.symm
  refine ⟨{ toFun := w, map_one' := ?_, map_mul' := hw }, fun _ => rfl⟩
  have h₁ : w 1 * w 1 = w 1 := by rw [← hw, one_mul]
  have h₂ := congrArg (fun u : unitary (B (DiagonalIndex D)) => (w 1)⁻¹ * u) h₁
  simpa only [← mul_assoc, inv_mul_cancel, one_mul] using h₂
def diagonalRep (D : Alg ι) := (diagonal_rep_exists D).choose
def pD (D : Alg ι) := invariantProjection (diagonalRep D)

private theorem tendsto_average_pow (S : Finset Γ) {ε : ℝ}
    (h : IsKazhdanPair S ε) (π : Rep Γ ι) :
    Tendsto (fun n : ℕ => average S π ^ n) atTop (𝓝 (invariantProjection π)) := by
  obtain ⟨q, hq, hbound⟩ := uniform_spectral_gap h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (hbound ι π)
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_of_nonneg hq.1]; exact hq.2))

theorem pD_mem (D : Alg ι) : pD D ∈ ((D ⊗ₛ Q) ⊗ₘ Qρ).set := by
  obtain ⟨S, ε, h⟩ := kazhdan_pair
  let M := (D ⊗ₛ Q) ⊗ₘ Qρ
  have hgen (g : Γ) : ((diagonalRep D) g).val ∈ M.set := by
    rw [diagonalRep, (diagonal_rep_exists D).choose_spec]
    exact (diagElem D g).property
  have havg : average S (diagonalRep D) ∈ M.set := by
    apply M.alg.add_mem
    · exact M.alg.smul_mem (x := (1 : B (DiagonalIndex D))) M.alg.one_mem
        (↑(1/2 : ℝ) : ℂ)
    · exact M.alg.smul_mem
        (M.alg.sum_mem fun g _ =>
          M.alg.add_mem (hgen g) (M.alg.star_mem' (hgen g)))
        (↑(1/(4*S.card) : ℝ) : ℂ)
  exact M.closed.mem_of_tendsto (tendsto_average_pow S h _) <|
    Eventually.of_forall fun n => M.alg.pow_mem havg n

def kazhdanElem (D : Alg ι) : ((D ⊗ₛ Q) ⊗ₘ Qρ).Elem := ⟨_, pD_mem D⟩
def corner {ι : Type} (S : NAlg ι) (p : B ι) := nonUnitalGen ((fun x => p*x*p) '' S.set)

private theorem op_ext_coeff {κ : Type} {T U : B κ}
    (h : ∀ i j, T (delta i) j = U (delta i) j) : T = U := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num)
  intro i
  ext1
  have hi : T (delta i) = U (delta i) := lp.ext (funext (h i))
  simpa only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply, delta] using hi

open Classical in
private theorem block_coeff {σ κ : Type} (U : σ → B κ) (h : UniformBound U)
    (i j : σ) (k l : κ) :
    blockDiag U h (delta (i,k)) (j,l) = if i = j then U i (delta k) l else 0 := by
  classical
  exact (exists_blockDiag U h).choose_spec i k j l

private theorem block_eq {σ κ : Type} {U V : σ → B κ} (hU : UniformBound U)
    (hV : UniformBound V) (h : ∀ i, U i = V i) :
    blockDiag U hU = blockDiag V hV := by
  obtain rfl : U = V := funext h
  rfl

private def blockHom {σ κ μ : Type} (C : Alg μ) (f : σ → C.Elem →⋆ₐ[ℂ] B κ) :
    C.Elem →⋆ₐ[ℂ] B (σ × κ) := by
  classical
  have h (a : C.Elem) : UniformBound (fun i => f i a) :=
    ⟨‖a‖, fun i => NonUnitalStarAlgHom.norm_apply_le (f i) a⟩
  let F (a : C.Elem) := blockDiag (fun i => f i a) (h a)
  have coeff (a : C.Elem) (i j : σ) (k l : κ) :
      F a (delta (i,k)) (j,l) = if i = j then f i a (delta k) l else 0 :=
    block_coeff _ _ _ _ _ _
  have one_coeff (i j : σ) (k l : κ) :
      delta (i,k) (j,l) = if i = j then delta k l else 0 := by
    by_cases hij : i = j
    · subst j
      by_cases hkl : k = l
      · subst l; simp [delta]
      · simp [delta, lp.single_apply, Prod.mk.injEq, Ne.symm hkl]
    · simp [delta, lp.single_apply, Prod.mk.injEq, hij, Ne.symm hij]
  refine {
    toFun := F
    map_one' := ?_
    map_mul' := ?_
    map_zero' := ?_
    map_add' := ?_
    commutes' := ?_
    map_star' := ?_ }
  · apply op_ext_coeff
    rintro ⟨i,k⟩ ⟨j,l⟩
    change F 1 (delta (i,k)) (j,l) = delta (i,k) (j,l)
    rw [coeff, one_coeff, map_one]
    rfl
  · intro a b
    have hh : UniformBound (fun i : σ => f i a * f i b) :=
      ⟨‖a * b‖, fun i => by
        change ‖f i a * f i b‖ ≤ ‖a * b‖
        rw [← map_mul]
        exact NonUnitalStarAlgHom.norm_apply_le (f i) (a*b)⟩
    dsimp [F]
    rw [blockDiag_mul _ _ _ _ hh]
    exact block_eq _ _ fun i => map_mul (f i) a b
  · apply op_ext_coeff
    rintro ⟨i,k⟩ ⟨j,l⟩
    rw [coeff, map_zero]
    split <;> rfl
  · intro a b
    apply op_ext_coeff
    rintro ⟨i,k⟩ ⟨j,l⟩
    change F (a+b) (delta (i,k)) (j,l) = F a (delta (i,k)) (j,l) + F b (delta (i,k)) (j,l)
    rw [coeff, coeff, coeff, map_add]
    split <;> simp
  · intro z
    apply op_ext_coeff
    rintro ⟨i,k⟩ ⟨j,l⟩
    rw [coeff, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change (if i = j then z * delta k l else 0) = z * delta (i,k) (j,l)
    rw [one_coeff]
    split <;> simp
  · intro a
    dsimp [F]
    have hh : UniformBound (fun i : σ => star (f i a)) :=
      ⟨‖star a‖, fun i => by
        change ‖star (f i a)‖ ≤ ‖star a‖
        rw [← map_star]
        exact NonUnitalStarAlgHom.norm_apply_le (f i) (star a)⟩
    rw [blockDiag_star _ _ hh]
    exact block_eq _ _ fun i => map_star (f i) a

private def maxLeft {κ : Type} (S : Alg ι) (C : Alg κ) :
    S.Elem →⋆ₐ[ℂ] B (MaxIndex S C) := blockHom S (fun p : Pairs S C => p.first)

private def maxRight {κ : Type} (S : Alg ι) (C : Alg κ) :
    C.Elem →⋆ₐ[ℂ] B (MaxIndex S C) := blockHom C (fun p : Pairs S C => p.second)

private theorem maxOp_eq_mul {κ : Type} {S : Alg ι} {C : Alg κ} (a : S.Elem) (b : C.Elem) :
    maxOp a b = maxLeft S C a * maxRight S C b := by
  have ha : UniformBound (fun p : Pairs S C => p.first a) :=
    ⟨‖a‖, fun p => NonUnitalStarAlgHom.norm_apply_le p.first a⟩
  have hb : UniformBound (fun p : Pairs S C => p.second b) :=
    ⟨‖b‖, fun p => NonUnitalStarAlgHom.norm_apply_le p.second b⟩
  exact (blockDiag_mul _ _ ha hb (pair_bounded a b)).symm

private theorem maxLegs_commute {κ : Type} {S : Alg ι} {C : Alg κ}
    (a : S.Elem) (b : C.Elem) : Commute (maxLeft S C a) (maxRight S C b) := by
  have ha : UniformBound (fun p : Pairs S C => p.first a) :=
    ⟨‖a‖, fun p => NonUnitalStarAlgHom.norm_apply_le p.first a⟩
  have hb : UniformBound (fun p : Pairs S C => p.second b) :=
    ⟨‖b‖, fun p => NonUnitalStarAlgHom.norm_apply_le p.second b⟩
  change blockDiag _ ha * blockDiag _ hb = blockDiag _ hb * blockDiag _ ha
  have h : UniformBound (fun p : Pairs S C => p.second b * p.first a) := by
    simpa only [← (show ∀ p : Pairs S C, p.first a * p.second b =
      p.second b * p.first a from fun p => (p.commute a b).eq)] using pair_bounded a b
  rw [blockDiag_mul _ _ _ _ (pair_bounded a b), blockDiag_mul _ _ _ _ h]
  exact block_eq _ _ fun p => (p.commute a b).eq

private def spatialRight (D : Alg ι) {κ : Type} {C : Alg κ} :
    C.Elem →⋆ₐ[ℂ] (D ⊗ₛ C).Elem := by
  classical
  refine {
    toFun := spElem (1 : D.Elem)
    map_one' := Subtype.ext one_tensor_one
    map_mul' := ?_
    map_zero' := ?_
    map_add' := ?_
    commutes' := ?_
    map_star' := ?_ }
  · intro a b
    apply Subtype.ext
    change (1 : B ι) ⊗ₒ (a.val * b.val) =
      ((1 : B ι) ⊗ₒ a.val) * ((1 : B ι) ⊗ₒ b.val)
    rw [tensor_mul, mul_one]
  · apply Subtype.ext
    change (1 : B ι) ⊗ₒ (0 : B κ) = 0
    apply op_ext_coeff
    rintro ⟨i,k⟩ ⟨j,l⟩
    rw [tensor_coeff]
    simp
  · intro a b
    apply Subtype.ext
    change (1 : B ι) ⊗ₒ (a.val + b.val) = ((1 : B ι) ⊗ₒ a.val) + ((1 : B ι) ⊗ₒ b.val)
    apply op_ext_coeff
    rintro ⟨i,k⟩ ⟨j,l⟩
    simp only [ContinuousLinearMap.add_apply, lp.coeFn_add, Pi.add_apply, tensor_coeff, mul_add]
  · intro z
    apply Subtype.ext
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change (1 : B ι) ⊗ₒ (z • (1 : B κ)) = z • (1 : B (ι × κ))
    rw [← one_tensor_one]
    apply op_ext_coeff
    rintro ⟨i,k⟩ ⟨j,l⟩
    simp only [ContinuousLinearMap.smul_apply, lp.coeFn_smul, Pi.smul_apply, tensor_coeff,
      smul_eq_mul, mul_left_comm]
  · intro a
    apply Subtype.ext
    change (1 : B ι) ⊗ₒ star a.val = star ((1 : B ι) ⊗ₒ a.val)
    rw [tensor_star, star_one]

private theorem reg_star_u (g : Γ) : star (uΓ g) = uΓ g⁻¹ :=
  Subtype.ext (rep_star (leftReg Γ) g)

private theorem reg_star_v (g : Γ) : star (vΓ g) = vΓ g⁻¹ :=
  Subtype.ext (rep_star (rightReg Γ) g)

private theorem reg_mul_u (g h : Γ) : uΓ (g*h) = uΓ g * uΓ h :=
  Subtype.ext (congrArg (fun x : unitary (B Γ) => x.val) (map_mul (leftReg Γ) g h))

private theorem pD_isStarProjection (D : Alg ι) : IsStarProjection (pD D) := by
  letI := invariant_complete (diagonalRep D)
  exact isStarProjection_starProjection

private theorem pD_fixed (D : Alg ι) (g : Γ) : (diagElem D g).val * pD D = pD D := by
  letI := invariant_complete (diagonalRep D)
  have hg : ((diagonalRep D) g).val = (diagElem D g).val :=
    (diagonal_rep_exists D).choose_spec g
  rw [← hg]
  apply ContinuousLinearMap.ext
  intro x
  exact (mem_invariantSpace (diagonalRep D) _).1
    ((invariantSpace (diagonalRep D)).starProjection_apply_mem x) g

private theorem dense_regular_span : Dense (Submodule.span ℂ (Set.range uΓ) : Set Q.Elem) := by
  let ρ : Γ →* B Γ := (unitary (B Γ)).subtype.comp (leftReg Γ)
  let s := Set.range ρ
  have hs : s ∪ star s = s := by
    apply Set.union_eq_left.mpr
    intro x hx
    obtain ⟨g, hg⟩ := Set.mem_star.mp hx
    change ((leftReg Γ) g).val = star x at hg
    exact ⟨g⁻¹, (rep_star (leftReg Γ) g).symm.trans (by rw [hg, star_star])⟩
  have hmon : Submonoid.closure s = MonoidHom.mrange ρ :=
    Submonoid.closure_eq (S := MonoidHom.mrange ρ)
  have hss : Q.set = closure (Submodule.span ℂ s : Set (B Γ)) := by
    change closure (((StarAlgebra.adjoin ℂ s).toSubalgebra.toSubmodule :
      Submodule ℂ (B Γ)) : Set (B Γ)) = _
    rw [StarAlgebra.adjoin_eq_span, hs, hmon]
    rfl
  let j : Q.Elem →ₗ[ℂ] B Γ := Q.alg.toSubalgebra.val.toLinearMap
  have himage : j '' (Submodule.span ℂ (Set.range uΓ) : Set Q.Elem) =
      (Submodule.span ℂ s : Set (B Γ)) := by
    change (↑(Submodule.map j (Submodule.span ℂ (Set.range uΓ))) : Set (B Γ)) = _
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  intro a
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  change a.val ∈ closure (j '' (Submodule.span ℂ (Set.range uΓ) : Set Q.Elem))
  rw [himage, ← hss]
  exact a.property

private def diagonalLeft (D : Alg ι) : Q.Elem →⋆ₐ[ℂ] B (DiagonalIndex D) :=
  (maxLeft (D ⊗ₛ Q) Qρ).comp (spatialRight D)

private theorem right_mul_projection (D : Alg ι) (g : Γ) :
    maxRight (D ⊗ₛ Q) Qρ (vΓ g) * pD D = diagonalLeft D (uΓ g⁻¹) * pD D := by
  let L := diagonalLeft D
  let R := maxRight (D ⊗ₛ Q) Qρ
  have h := pD_fixed D g
  change maxOp (spElem (1 : D.Elem) (uΓ g)) (vΓ g) * pD D = pD D at h
  rw [maxOp_eq_mul] at h
  change (L (uΓ g) * R (vΓ g)) * pD D = pD D at h
  have hua : uΓ g⁻¹ * uΓ g = 1 := by
    rw [← reg_star_u]
    exact Subtype.ext (leftReg Γ g).property.1
  have hh := congrArg (fun x => L (uΓ g⁻¹) * x) h
  rw [← mul_assoc, ← mul_assoc, ← map_mul, hua, map_one, one_mul] at hh
  exact hh

private theorem projection_mul_right (D : Alg ι) (g : Γ) :
    pD D * maxRight (D ⊗ₛ Q) Qρ (vΓ g) = pD D * diagonalLeft D (uΓ g⁻¹) := by
  have hp : star (pD D) = pD D := (pD_isStarProjection D).2
  simpa only [star_mul, hp, ← map_star, reg_star_u, reg_star_v, inv_inv] using
    congrArg star (right_mul_projection D g⁻¹)

private theorem compression_tracial (D : Alg ι) (a b : Q.Elem) :
    pD D * diagonalLeft D (a*b) * pD D = pD D * diagonalLeft D (b*a) * pD D := by
  let P := pD D
  let L := diagonalLeft D
  let R := maxRight (D ⊗ₛ Q) Qρ
  have hgen (g : Γ) : P * L (a * uΓ g) * P = P * L (uΓ g * a) * P := by
    have hr : R (vΓ g⁻¹) * P = L (uΓ g) * P := by
      simpa only [inv_inv] using right_mul_projection D g⁻¹
    have hl : P * R (vΓ g⁻¹) = P * L (uΓ g) := by
      simpa only [inv_inv] using projection_mul_right D g⁻¹
    have hc : Commute (L a) (R (vΓ g⁻¹)) :=
      maxLegs_commute (spElem (1 : D.Elem) a) (vΓ g⁻¹)
    calc
      P * L (a*uΓ g) * P = P * (L a * (L (uΓ g) * P)) := by simp only [map_mul, mul_assoc]
      _ = P * (L a * (R (vΓ g⁻¹) * P)) := by rw [hr]
      _ = (P * R (vΓ g⁻¹)) * L a * P := by
        simp only [mul_assoc, ← hc.eq]
      _ = P * L (uΓ g*a) * P := by rw [hl, mul_assoc P (L (uΓ g)) (L a), ← map_mul]
  let s : Set Q.Elem := {b | P * L (a*b) * P = P * L (b*a) * P}
  have hs : IsClosed s := by
    have hL : Continuous L := map_continuous L
    exact isClosed_eq
      ((continuous_const.mul (hL.comp (continuous_const.mul continuous_id))).mul continuous_const)
      ((continuous_const.mul (hL.comp (continuous_id.mul continuous_const))).mul continuous_const)
  apply hs.closure_subset_iff.mpr (fun b hb => ?_) (dense_regular_span b)
  induction hb using Submodule.span_induction with
  | mem x hx => obtain ⟨g, rfl⟩ := hx; exact hgen g
  | zero => simp [s]
  | add x y _ _ hx hy =>
    change _ = _ at hx hy ⊢
    simp only [mul_add, add_mul, map_add, hx, hy]
  | smul z x _ hx =>
    change _ = _ at hx ⊢
    simp only [mul_smul_comm, smul_mul_assoc, map_smul, hx]

private theorem compression_left_trace (D : Alg ι) (a : Q.Elem) :
    pD D * diagonalLeft D a * pD D = groupTrace a.val • pD D := by
  let P := pD D
  let L := diagonalLeft D
  have hPs : star P = P := (pD_isStarProjection D).2
  have hPi : P * P = P := (pD_isStarProjection D).1
  have hcoef (x : L2 (DiagonalIndex D)) :
      ⟪P x, L a (P x)⟫_ℂ = groupTrace a.val * (‖P x‖ : ℂ)^2 := by
    let v := P x
    by_cases hv : v = 0
    · simp [← show v = P x from rfl, hv]
    let F := (L.toLinearMap).mkContinuous 1 (fun b => by
      change ‖L b‖ ≤ 1 * ‖b‖
      simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le L b)
    let φ := (innerSL ℂ v).comp ((ContinuousLinearMap.apply ℂ _ v).comp F)
    let k : ℂ := (‖v‖ : ℂ)^2
    have hk : k ≠ 0 := by
      exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))
    let ψ := k⁻¹ • φ
    have happly (b : Q.Elem) : ψ b = k⁻¹ * ⟪v, L b v⟫_ℂ := rfl
    have hψ : IsTracialState Q ψ := by
      refine ⟨⟨ψ, rfl⟩, ?_, ?_, ?_⟩
      · rw [happly, map_one, ContinuousLinearMap.one_apply, inner_self_eq_norm_sq_to_K]
        exact inv_mul_cancel₀ hk
      · intro b
        rw [happly, map_mul, map_star, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
        change 0 ≤ (k⁻¹ * (‖L b v‖ : ℂ)^2).re ∧ (k⁻¹ * (‖L b v‖ : ℂ)^2).im = 0
        simp only [k, ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          Complex.ofReal_re, Complex.ofReal_im, and_true]
        positivity
      · intro b d
        have h := congrArg (fun T : B (DiagonalIndex D) => ⟪x, T x⟫_ℂ)
          (compression_tracial D b d)
        change ⟪x, P (L (b*d) v)⟫_ℂ = ⟪x, P (L (d*b) v)⟫_ℂ at h
        have hh (y : L2 (DiagonalIndex D)) : ⟪x, P y⟫_ℂ = ⟪v, y⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left]
          exact congrArg (fun T : B (DiagonalIndex D) => ⟪T x, y⟫_ℂ) hPs
        rw [hh, hh] at h
        rw [happly, happly, h]
    have hτ := congrFun (gamma_trace.2 ψ hψ) a
    change ⟪v, L a v⟫_ℂ = groupTrace a.val * k
    rw [happly] at hτ
    have hτ' : k⁻¹ * ⟪v, L a v⟫_ℂ = groupTrace a.val := hτ
    calc
      ⟪v, L a v⟫_ℂ = k * (k⁻¹ * ⟪v, L a v⟫_ℂ) := by rw [← mul_assoc, mul_inv_cancel₀ hk, one_mul]
      _ = k * groupTrace a.val := by rw [hτ']
      _ = groupTrace a.val * k := mul_comm _ _
  apply sub_eq_zero.mp
  apply ContinuousLinearMap.coe_injective
  apply (inner_map_self_eq_zero _).mp
  intro x
  change ⟪((P * L a * P - groupTrace a.val • P) : B (DiagonalIndex D)) x, x⟫_ℂ = 0
  have hp_x : P (P x) = P x :=
    congrArg (fun T : B (DiagonalIndex D) => T x) hPi
  have hswitch (y : L2 (DiagonalIndex D)) : ⟪x, P y⟫_ℂ = ⟪P x, y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left]
    exact congrArg (fun T : B (DiagonalIndex D) => ⟪T x, y⟫_ℂ) hPs
  have hdiag : ⟪x, P x⟫_ℂ = (‖P x‖ : ℂ)^2 := by
    calc
      ⟪x, P x⟫_ℂ = ⟪x, P (P x)⟫_ℂ := congrArg (fun y => ⟪x, y⟫_ℂ) hp_x.symm
      _ = ⟪P x, P x⟫_ℂ := hswitch _
      _ = _ := inner_self_eq_norm_sq_to_K _
  have hdiag₀ : ⟪x, ((P * L a * P - groupTrace a.val • P) : B (DiagonalIndex D)) x⟫_ℂ = 0 := by
    simp only [ContinuousLinearMap.sub_apply, inner_sub_right, mul_apply_eq_comp,
      smul_apply, inner_smul_right]
    rw [hswitch (L a (P x)), hcoef, hdiag, sub_self]
  rw [← inner_conj_symm, hdiag₀]
  exact star_zero ℂ
theorem compression_trace (D : Alg ι) (x y : Γ) :
    pD D * (maxOp (spElem (1 : D.Elem) (uΓ x)) (vΓ y)) * pD D =
    (if x = y then pD D else 0) := by
  classical
  rw [maxOp_eq_mul]
  change pD D * (diagonalLeft D (uΓ x) * maxRight (D ⊗ₛ Q) Qρ (vΓ y)) * pD D = _
  rw [mul_assoc, mul_assoc (diagonalLeft D _), right_mul_projection, ← mul_assoc (diagonalLeft D _),
    ← map_mul, ← reg_mul_u, ← mul_assoc, compression_left_trace]
  have hreg : (leftReg Γ (x*y⁻¹)).val (delta 1) = delta (x*y⁻¹) := by
    change ((regular_exists (Λ := Γ) true).choose (x*y⁻¹)).val (delta 1) = _
    simpa only [ite_true, mul_one] using (regular_exists (Λ := Γ) true).choose_spec (x*y⁻¹) 1
  change groupTrace (leftReg Γ (x*y⁻¹)).val • pD D = _
  -- The regular coefficient at the identity detects the identity group element.
  rw [groupTrace, hreg]
  by_cases h : x = y
  · subst y
    simp [delta, lp.single_apply]
  · have hxy : x * y⁻¹ ≠ 1 := fun he => h (by rwa [mul_inv_eq_one] at he)
    rw [if_neg h]
    have hcoeff : delta (x * y⁻¹) (1 : Γ) = 0 := by
      simp [delta, lp.single_apply, Ne.symm hxy]
    rw [hcoeff]
    exact zero_smul ℂ (pD D)
private theorem gamma_infinite : Infinite Γ := by
  let f : ℤ → Γ := Matrix.SpecialLinearGroup.transvection
    (i := (0 : Fin 3)) (j := 1) (by decide)
  apply Infinite.of_injective f
  intro x y h
  have hh := congrArg (fun A : Γ => A.val 0 1) h
  simpa [f, Matrix.SpecialLinearGroup.transvection_coe, Matrix.single] using hh

private theorem left_delta (g x : Γ) : (leftReg Γ g).val (delta x) = delta (g*x) := by
  change ((regular_exists (Λ := Γ) true).choose g).val (delta x) = _
  simpa only [ite_true] using (regular_exists (Λ := Γ) true).choose_spec g x

private theorem right_delta (g x : Γ) : (rightReg Γ g).val (delta x) = delta (x*g⁻¹) := by
  change ((regular_exists (Λ := Γ) false).choose g).val (delta x) = _
  simpa only [Bool.false_eq_true, if_false] using (regular_exists (Λ := Γ) false).choose_spec g x

private def spatialDiagonalEquiv (ι : Type) (g : Γ) : ((ι × Γ) × Γ) ≃ ((ι × Γ) × Γ) :=
  (Equiv.prodCongr (Equiv.refl ι) (Equiv.mulLeft g)).prodCongr (Equiv.mulRight g⁻¹)

private theorem spatial_diagonal_action (g : Γ) :
    (((1 : B ι) ⊗ₒ (leftReg Γ g).val) ⊗ₒ (rightReg Γ g).val) =
      (reindex (spatialDiagonalEquiv ι g)).toContinuousLinearEquiv.toContinuousLinearMap := by
  classical
  apply op_ext_coeff
  rintro ⟨⟨i,x⟩,y⟩ z
  let e := spatialDiagonalEquiv ι g
  obtain ⟨p,rfl⟩ := e.surjective z
  obtain ⟨⟨j,a⟩,b⟩ := p
  change (((1 : B ι) ⊗ₒ (leftReg Γ g).val) ⊗ₒ (rightReg Γ g).val)
      (delta ((i,x),y)) (e ((j,a),b)) =
    reindex e (delta ((i,x),y)) (e ((j,a),b))
  have hh := (exists_reindex e).choose_spec (delta ((i,x),y)) ((j,a),b)
  change reindex e (delta ((i,x),y)) (e ((j,a),b)) = _ at hh
  rw [hh]
  change (((1 : B ι) ⊗ₒ (leftReg Γ g).val) ⊗ₒ (rightReg Γ g).val)
    (delta ((i,x),y)) ((j,g*a),b*g⁻¹) = _
  rw [tensor_coeff, tensor_coeff, left_delta, right_delta]
  by_cases hi : j = i <;> by_cases hx : a = x <;> by_cases hy : b = y <;>
    simp [delta, lp.single_apply, Prod.mk.injEq, hi, hx, hy]

private theorem spatial_no_fixed (v : L2 ((ι × Γ) × Γ))
    (hv : ∀ g : Γ, (((1 : B ι) ⊗ₒ (leftReg Γ g).val) ⊗ₒ (rightReg Γ g).val) v = v) :
    v = 0 := by
  classical
  letI := gamma_infinite
  apply lp.ext
  funext p
  obtain ⟨⟨i,x⟩,y⟩ := p
  change v ((i,x),y) = 0
  let a (g : Γ) : (ι × Γ) × Γ := ((i,g*x),y*g⁻¹)
  have ha : Function.Injective a := fun g h he =>
    mul_right_cancel (congrArg (fun p : (ι × Γ) × Γ => p.1.2) he)
  have he (g : Γ) : v (a g) = v ((i,x),y) := by
    let e := spatialDiagonalEquiv ι g
    have hvg := hv g
    rw [spatial_diagonal_action] at hvg
    have hc := congrArg (fun w : L2 ((ι × Γ) × Γ) => w (e ((i,x),y))) hvg
    exact hc.symm.trans ((exists_reindex e).choose_spec v ((i,x),y))
  have hs := ((memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp v.property).comp_injective ha
  have hsum : Summable (fun _ : Γ => ‖v ((i,x),y)‖ ^ (2 : ENNReal).toReal) := by
    apply hs.congr
    intro g
    change ‖v (a g)‖ ^ _ = _
    rw [he]
  by_contra hn
  letI : Finite Γ := Finite.of_summable_const
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) _) hsum
  exact not_finite Γ

private theorem kazhdan_spatial_zero (D : Alg ι) :
    kappa (D ⊗ₛ Q) Qρ (kazhdanElem D) = 0 := by
  let f := kappa (D ⊗ₛ Q) Qρ
  let p := kazhdanElem D
  have hf (g : Γ) : f (diagElem D g) =
      spElem (spElem (1 : D.Elem) (uΓ g)) (vΓ g) :=
    (exists_kappa (D ⊗ₛ Q) Qρ).choose_spec.2 _ _
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  change (f p).val v = 0
  apply spatial_no_fixed
  intro g
  have hmul : diagElem D g * p = p := Subtype.ext (pD_fixed D g)
  have h := congrArg f hmul
  rw [map_mul, hf] at h
  exact congrArg (fun w : ((D ⊗ₛ Q) ⊗ₛ Qρ).Elem => w.val v) h

private theorem cstarGen_le {κ : Type} {s : Set (B κ)} {R : StarSubalgebra ℂ (B κ)}
    (hR : IsClosed (R : Set (B κ))) (hs : s ⊆ R) : (cstarGen s).alg ≤ R :=
  closure_minimal (StarAlgebra.adjoin_le hs) hR

private theorem left_right_commute (a : Q.Elem) (b : Qρ.Elem) : Commute a.val b.val := by
  let L := Set.range fun g => (leftReg Γ g).val
  let R := Set.range fun g => (rightReg Γ g).val
  have hLR (g h : Γ) : Commute (leftReg Γ g).val (rightReg Γ h).val := by
    change (leftReg Γ g).val * (rightReg Γ h).val = (rightReg Γ h).val * (leftReg Γ g).val
    apply op_ext_coeff
    intro i j
    simp only [mul_apply_eq_comp, left_delta, right_delta, mul_assoc]
  have hQ : Q.alg ≤ StarSubalgebra.centralizer ℂ R := by
    apply cstarGen_le (s := L)
    · rw [StarSubalgebra.coe_centralizer]
      exact Set.isClosed_centralizer _
    · rintro _ ⟨g, rfl⟩
      apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
      rintro _ ⟨h, rfl⟩
      exact ⟨(hLR g h).eq.symm, by rw [rep_star (rightReg Γ) h]; exact (hLR g h⁻¹).eq.symm⟩
  have hQρ : Qρ.alg ≤ StarSubalgebra.centralizer ℂ Q.set := by
    apply cstarGen_le (s := R)
    · rw [StarSubalgebra.coe_centralizer]
      exact Set.isClosed_centralizer _
    · rintro _ ⟨g, rfl⟩
      apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
      intro c hc
      exact ⟨((StarSubalgebra.mem_centralizer_iff ℂ).mp (hQ hc) _ ⟨g,rfl⟩).1.symm,
        ((StarSubalgebra.mem_centralizer_iff ℂ).mp (hQ (Q.alg.star_mem' hc)) _ ⟨g,rfl⟩).1.symm⟩
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp (hQρ b.property) _ a.property).1

private theorem model_exists (D : Alg ι) :
    ∃ f : ((D ⊗ₛ Q) ⊗ₘ Qρ).Elem →⋆ₐ[ℂ] B (ι × Γ),
      ∀ a b, f (maxElem a b) = a.val * ((1 : B ι) ⊗ₒ b.val) := by
  let π : (D ⊗ₛ Q).Elem →⋆ₐ[ℂ] B (ι × Γ) := (D ⊗ₛ Q).alg.subtype
  let σ : Qρ.Elem →⋆ₐ[ℂ] B (ι × Γ) := (D ⊗ₛ Qρ).alg.subtype.comp (spatialRight D)
  have h (a : (D ⊗ₛ Q).Elem) (b : Qρ.Elem) : Commute (π a) (σ b) := by
    let R := StarSubalgebra.centralizer ℂ ({σ b} : Set (B (ι × Γ)))
    have hR : IsClosed (R : Set (B (ι × Γ))) := by
      rw [StarSubalgebra.coe_centralizer]
      exact Set.isClosed_centralizer _
    have hsub : (D ⊗ₛ Q).alg ≤ R := by
      apply cstarGen_le hR
      rintro _ ⟨d, hd, c, hc, rfl⟩
      apply (StarSubalgebra.mem_centralizer_iff ℂ).mpr
      rintro _ rfl
      constructor
      · change ((1 : B ι) ⊗ₒ b.val) * (d ⊗ₒ c) = (d ⊗ₒ c) * ((1 : B ι) ⊗ₒ b.val)
        rw [tensor_mul, tensor_mul, one_mul, mul_one, (left_right_commute ⟨c,hc⟩ b).eq]
      · change star ((1 : B ι) ⊗ₒ b.val) * (d ⊗ₒ c) = (d ⊗ₒ c) * star ((1 : B ι) ⊗ₒ b.val)
        rw [tensor_star, tensor_mul, tensor_mul, star_one, one_mul, mul_one]
        exact congrArg (fun w : B Γ => d ⊗ₒ w) (left_right_commute ⟨c,hc⟩ (star b)).eq.symm
    exact (((StarSubalgebra.mem_centralizer_iff ℂ).mp (hsub a.property) _ (Set.mem_singleton _)).1).symm
  obtain ⟨f, hf, _⟩ := max_universal π σ h
  exact ⟨f, hf⟩

private theorem model_fixes_basis (D : Alg ι)
    (f : ((D ⊗ₛ Q) ⊗ₘ Qρ).Elem →⋆ₐ[ℂ] B (ι × Γ))
    (hf : ∀ a b, f (maxElem a b) = a.val * ((1 : B ι) ⊗ₒ b.val))
    (i : ι) : f (kazhdanElem D) (delta (i,1)) = delta (i,1) := by
  classical
  let M := (D ⊗ₛ Q) ⊗ₘ Qρ
  let v := delta (i,(1 : Γ))
  have hfix (g : Γ) : f (diagElem D g) v = v := by
    rw [diagElem, hf]
    change (((1 : B ι) ⊗ₒ (leftReg Γ g).val) * ((1 : B ι) ⊗ₒ (rightReg Γ g).val)) v = v
    rw [tensor_mul, mul_one]
    apply lp.ext
    funext p
    obtain ⟨j,k⟩ := p
    change ((1 : B ι) ⊗ₒ ((leftReg Γ g).val * (rightReg Γ g).val)) (delta (i,1)) (j,k) =
      delta (i,1) (j,k)
    rw [tensor_coeff, mul_apply_eq_comp, right_delta, left_delta, one_mul, mul_inv_cancel]
    by_cases hij : j = i <;> by_cases hk : k = 1 <;>
      simp [delta, lp.single_apply, Prod.mk.injEq, hij, hk]
  have hstar (g : Γ) : (star (f (diagElem D g))) v = v := by
    have hg : star (diagElem D g) * diagElem D g = 1 := by
      apply Subtype.ext
      change star (diagElem D g).val * (diagElem D g).val = (1 : B (DiagonalIndex D))
      have he := (diagonal_rep_exists D).choose_spec g
      rw [← he]
      exact ((diagonalRep D) g).property.1
    have hh := congrArg f hg
    rw [map_mul, map_star, map_one] at hh
    have hh' := congrArg (fun T : B (ι × Γ) => T v) hh
    rwa [mul_apply_eq_comp, hfix] at hh'
  obtain ⟨S, ε, h⟩ := kazhdan_pair
  let a : M.Elem := (↑(1/2 : ℝ) : ℂ) • 1 +
    (↑(1/(4*S.card) : ℝ) : ℂ) • ∑ g ∈ S, (diagElem D g + star (diagElem D g))
  have ha : a.val = average S (diagonalRep D) := by
    have hspec (g : Γ) : (diagElem D g).val = ((diagonalRep D) g).val :=
      ((diagonal_rep_exists D).choose_spec g).symm
    change M.alg.subtype a = average S (diagonalRep D)
    dsimp only [a]
    simp only [map_add, map_smul, map_one, map_sum, map_star]
    change (↑(1/2 : ℝ) : ℂ) • (1 : B (DiagonalIndex D)) + (↑(1/(4*S.card) : ℝ) : ℂ) •
      ∑ g ∈ S, ((diagElem D g).val + star (diagElem D g).val) = _
    simp only [hspec]
    rfl
  have hav : f a v = v := by
    have hs : (S.card : ℂ) ≠ 0 := by exact_mod_cast h.1.card_ne_zero
    simp only [a, map_add, map_smul, map_one, map_sum, map_star, add_apply, smul_apply,
      one_apply_eq_self, sum_apply, hfix, hstar]
    rw [Finset.sum_const, ← two_smul ℂ v, ← Nat.cast_smul_eq_nsmul ℂ]
    simp only [smul_smul, ← add_smul]
    have hcoeff : (↑(1/2 : ℝ) : ℂ) + (↑(1/(4*S.card) : ℝ) : ℂ) * (S.card * 2) = 1 := by
      push_cast
      field_simp
      ring
    rw [hcoeff, one_smul]
  have hpows (n : ℕ) : f (a^n) v = v := by
    induction n with
    | zero => rw [pow_zero, map_one, one_apply_eq_self]
    | succ n ih => rw [pow_succ, map_mul, mul_apply_eq_comp, hav, ih]
  have hlim : Tendsto (fun n : ℕ => a^n) atTop (𝓝 (kazhdanElem D)) := by
    apply tendsto_subtype_rng.2
    change Tendsto (fun n : ℕ => a.val ^ n) atTop (𝓝 (pD D))
    rw [ha]
    exact tendsto_average_pow S h _
  have hcont : Continuous (fun a : M.Elem => f a v) :=
    (ContinuousLinearMap.apply ℂ _ v).continuous.comp (map_continuous f)
  exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hlim)
    (show Tendsto (fun n : ℕ => f (a^n) v) atTop (𝓝 v) by simpa only [hpows] using tendsto_const_nhds)

private def leftTensor {κ : Type} (d : B ι) : B κ →L[ℂ] B (ι × κ) :=
  ({ toFun := fun c => d ⊗ₒ c
     map_add' := fun a b => by
       apply op_ext_coeff
       rintro ⟨i,k⟩ ⟨j,l⟩
       simp only [add_apply, lp.coeFn_add, Pi.add_apply, tensor_coeff, mul_add]
     map_smul' := fun z a => by
       apply op_ext_coeff
       rintro ⟨i,k⟩ ⟨j,l⟩
       simp only [smul_apply, lp.coeFn_smul, Pi.smul_apply, tensor_coeff, smul_eq_mul,
         RingHom.id_apply, mul_left_comm]
  } : B κ →ₗ[ℂ] B (ι × κ)).mkContinuous ‖d‖ (fun b => (tensor_norm d b).le)

private def rightTensor {κ : Type} (c : B κ) : B ι →L[ℂ] B (ι × κ) :=
  ({ toFun := fun d => d ⊗ₒ c
     map_add' := fun a b => by
       apply op_ext_coeff
       rintro ⟨i,k⟩ ⟨j,l⟩
       simp only [add_apply, lp.coeFn_add, Pi.add_apply, tensor_coeff, add_mul]
     map_smul' := fun z a => by
       apply op_ext_coeff
       rintro ⟨i,k⟩ ⟨j,l⟩
       simp only [smul_apply, lp.coeFn_smul, Pi.smul_apply, tensor_coeff, smul_eq_mul,
         RingHom.id_apply, mul_assoc]
  } : B ι →ₗ[ℂ] B (ι × κ)).mkContinuous ‖c‖ (fun b => (tensor_norm b c).le.trans (mul_comm _ _).le)

private def spatialLeft (D : Alg ι) : D.Elem →⋆ₐ[ℂ] (D ⊗ₛ Q).Elem where
  toFun d := spElem d (1 : Q.Elem)
  map_one' := Subtype.ext one_tensor_one
  map_mul' a b := Subtype.ext (by
    change (a.val*b.val) ⊗ₒ (1 : B Γ) = (a.val ⊗ₒ (1 : B Γ)) * (b.val ⊗ₒ (1 : B Γ))
    rw [tensor_mul, mul_one])
  map_zero' := Subtype.ext ((rightTensor (1 : B Γ)).map_zero)
  map_add' a b := Subtype.ext ((rightTensor (1 : B Γ)).map_add a.val b.val)
  commutes' z := Subtype.ext (by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change (rightTensor (1 : B Γ)) (z • 1 : B ι) = z • (1 : B (ι × Γ))
    rw [map_smul, show rightTensor (1 : B Γ) (1 : B ι) = 1 from one_tensor_one])
  map_star' a := Subtype.ext (by
    change (star a.val) ⊗ₒ (1 : B Γ) = star (a.val ⊗ₒ (1 : B Γ))
    rw [tensor_star, star_one])

private def coeffLeft (D : Alg ι) : D.Elem →⋆ₐ[ℂ] B (DiagonalIndex D) :=
  (maxLeft (D ⊗ₛ Q) Qρ).comp (spatialLeft D)

private theorem coeff_diagonal_commute (D : Alg ι) (d : D.Elem) (g : Γ) :
    Commute (coeffLeft D d) (diagElem D g).val := by
  change Commute (maxLeft (D ⊗ₛ Q) Qρ (spatialLeft D d))
    (maxOp (spatialRight D (uΓ g)) (vΓ g))
  rw [maxOp_eq_mul]
  apply Commute.mul_right
  · have h : Commute (spatialLeft D d) (spatialRight D (uΓ g)) := by
      apply Subtype.ext
      change (d.val ⊗ₒ (1 : B Γ)) * ((1 : B ι) ⊗ₒ (uΓ g).val) =
        ((1 : B ι) ⊗ₒ (uΓ g).val) * (d.val ⊗ₒ (1 : B Γ))
      rw [tensor_mul, tensor_mul, one_mul, one_mul, mul_one, mul_one]
    exact h.map (maxLeft (D ⊗ₛ Q) Qρ)
  · exact maxLegs_commute _ _

private theorem coeff_projection_commute (D : Alg ι) (d : D.Elem) :
    Commute (coeffLeft D d) (pD D) := by
  obtain ⟨S, ε, h⟩ := kazhdan_pair
  have hg (g : Γ) :
      Commute (coeffLeft D d) ((diagonalRep D) g).val :=
    ((diagonal_rep_exists D).choose_spec g).symm ▸ coeff_diagonal_commute D d g
  have hs : Commute (coeffLeft D d) (average S (diagonalRep D)) := by
    change Commute (coeffLeft D d) ((↑(1/2 : ℝ) : ℂ) • (1 : B (DiagonalIndex D)) +
      (↑(1/(4*S.card) : ℝ) : ℂ) • ∑ g ∈ S, (((diagonalRep D) g).val + star ((diagonalRep D) g).val))
    apply Commute.add_right
    · exact (Commute.one_right _).smul_right _
    · apply Commute.smul_right
      exact Commute.sum_right _ _ _ fun g _ =>
        (hg g).add_right (by rw [rep_star]; exact hg g⁻¹)
  have hclosed : IsClosed {x : B (DiagonalIndex D) | Commute (coeffLeft D d) x} :=
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  exact hclosed.mem_of_tendsto (tendsto_average_pow S h _) <|
    Eventually.of_forall fun n => hs.pow_right n

private def cornerEmbedding (D : Alg ι) : D.Elem →⋆ₙₐ[ℂ] B (DiagonalIndex D) where
  toFun d := coeffLeft D d * pD D
  map_zero' := by rw [map_zero, zero_mul]
  map_add' a b := by rw [map_add, add_mul]
  map_smul' z a := by rw [map_smul, smul_mul_assoc]; rfl
  map_mul' a b := by
    have hp : pD D * pD D = pD D := (pD_isStarProjection D).1
    rw [map_mul, mul_assoc _ (pD D), ← mul_assoc (pD D), (coeff_projection_commute D b).eq.symm,
      mul_assoc (coeffLeft D b), hp, mul_assoc]
  map_star' a := by
    have hp : star (pD D) = pD D := (pD_isStarProjection D).2
    rw [map_star, star_mul, hp, ← map_star, (coeff_projection_commute D (star a)).eq]

private theorem corner_embedding_apply (D : Alg ι) (d : D.Elem) :
    cornerEmbedding D d = maxOp (spElem d (1 : Q.Elem)) (1 : Qρ.Elem) * pD D := by
  rw [maxOp_eq_mul, map_one, mul_one]
  rfl

private theorem corner_embedding_injective (D : Alg ι) :
    Function.Injective (cornerEmbedding D) := by
  apply (injective_iff_map_eq_zero (cornerEmbedding D)).2
  intro d hd
  obtain ⟨f,hf⟩ := model_exists D
  let M := (D ⊗ₛ Q) ⊗ₘ Qρ
  have hzero : (maxElem (spElem d (1 : Q.Elem)) (1 : Qρ.Elem) : M.Elem) * kazhdanElem D = 0 :=
    Subtype.ext ((corner_embedding_apply D d).symm.trans hd)
  have hF := congrArg f hzero
  rw [map_mul, map_zero, hf] at hF
  change ((d.val ⊗ₒ (1 : B Γ)) * ((1 : B ι) ⊗ₒ (1 : B Γ))) * f (kazhdanElem D) = 0 at hF
  rw [one_tensor_one, mul_one] at hF
  apply Subtype.ext
  apply op_ext_coeff
  intro i j
  change d.val (delta i) j = 0
  have h := congrArg (fun T : B (ι × Γ) => T (delta (i,(1 : Γ))) (j,1)) hF
  change ((d.val ⊗ₒ (1 : B Γ)) (f (kazhdanElem D) (delta (i,1)))) (j,1) = 0 at h
  rw [model_fixes_basis D f hf, tensor_coeff] at h
  change d.val (delta i) j * delta (1 : Γ) 1 = 0 at h
  have hδ : delta (1 : Γ) 1 = 1 := by classical simp [delta]
  simpa only [hδ, mul_one] using h

private theorem dense_span_of_image {κ : Type} (A : Alg κ) (X : Set A.Elem)
    (h : A.set = closure (Submodule.span ℂ (Subtype.val '' X) : Set (B κ))) :
    Dense (Submodule.span ℂ X : Set A.Elem) := by
  let j : A.Elem →ₗ[ℂ] B κ := A.alg.subtype.toLinearMap
  intro a
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  change a.val ∈ closure (j '' (Submodule.span ℂ X : Set A.Elem))
  change a.val ∈ closure ((Submodule.map j (Submodule.span ℂ X)) : Set (B κ))
  rw [Submodule.map_span]
  change a.val ∈ closure (Submodule.span ℂ (Subtype.val '' X) : Set (B κ))
  rw [← h]
  exact a.property

private theorem dense_right_span :
    Dense (Submodule.span ℂ (Set.range vΓ) : Set Qρ.Elem) := by
  apply dense_span_of_image
  let ρ : Γ →* B Γ := (unitary (B Γ)).subtype.comp (rightReg Γ)
  let s := Set.range ρ
  have hs : s ∪ star s = s := by
    apply Set.union_eq_left.mpr
    intro x hx
    obtain ⟨g, hg⟩ := Set.mem_star.mp hx
    change ((rightReg Γ) g).val = star x at hg
    exact ⟨g⁻¹, (rep_star (rightReg Γ) g).symm.trans (by rw [hg, star_star])⟩
  have hm : Submonoid.closure s = MonoidHom.mrange ρ :=
    Submonoid.closure_eq (S := MonoidHom.mrange ρ)
  rw [← Set.range_comp]
  change closure (((StarAlgebra.adjoin ℂ s).toSubalgebra.toSubmodule :
    Submodule ℂ (B Γ)) : Set (B Γ)) = closure (Submodule.span ℂ s : Set (B Γ))
  rw [StarAlgebra.adjoin_eq_span, hs, hm]
  rfl

private theorem dense_spatial_span (D : Alg ι) :
    Dense (Submodule.span ℂ (Set.range (fun p : D.Elem × Q.Elem => spElem p.1 p.2)) :
      Set (D ⊗ₛ Q).Elem) := by
  apply dense_span_of_image
  have he : tensors D.set Q.set =
      Subtype.val '' Set.range (fun p : D.Elem × Q.Elem => spElem p.1 p.2) := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨d, hd, q, hq, rfl⟩
      exact ⟨spElem ⟨d, hd⟩ ⟨q, hq⟩, ⟨(⟨d,hd⟩, ⟨q,hq⟩),rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨d,a⟩, rfl⟩, rfl⟩
      exact ⟨d.val, d.property, a.val, a.property, rfl⟩
  rw [spatial_dense, he]

private theorem closed_linear_extension {E H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (f : E →L[ℂ] H)
    (K : Submodule ℂ H) (hc : IsClosed (K : Set H)) {X : Set E}
    (hd : Dense (Submodule.span ℂ X : Set E)) (hX : ∀ x ∈ X, f x ∈ K) :
    ∀ x, f x ∈ K := by
  intro x
  have hclosed : IsClosed (K.comap f.toLinearMap : Set E) := hc.preimage f.continuous
  exact closure_minimal
    (Submodule.span_le.mpr (show X ⊆ (K.comap f.toLinearMap : Set E) from hX))
    hclosed (hd x)

private def linearStarHom {E H : Type} [CStarAlgebra E] [CStarAlgebra H]
    (f : E →⋆ₐ[ℂ] H) : E →L[ℂ] H :=
  f.toLinearMap.mkContinuous 1 (fun x => by
    change ‖f x‖ ≤ 1 * ‖x‖
    simpa only [one_mul] using NonUnitalStarAlgHom.norm_apply_le f x)

private def spatialWithLeft (D : Alg ι) (d : D.Elem) : Q.Elem →L[ℂ] (D ⊗ₛ Q).Elem :=
  ((leftTensor d.val).comp (linearStarHom Q.alg.subtype)).codRestrict
    (D ⊗ₛ Q).alg.toSubalgebra.toSubmodule fun a => (spElem d a).property

private def cornerGenerators (D : Alg ι) : Set (B (DiagonalIndex D)) :=
  Set.range (fun p : D.Elem × Γ × Γ => maxOp (spElem p.1 (uΓ p.2.1)) (vΓ p.2.2))

private theorem corner_generators_dense (D : Alg ι) :
    ((D ⊗ₛ Q) ⊗ₘ Qρ).set ⊆ closure (Submodule.span ℂ (cornerGenerators D) :
      Set (B (DiagonalIndex D))) := by
  let L := maxLeft (D ⊗ₛ Q) Qρ
  let R := maxRight (D ⊗ₛ Q) Qρ
  let K := cstarGen (cornerGenerators D)
  let V := K.alg.toSubalgebra.toSubmodule
  have hgen (d : D.Elem) (g h : Γ) :
      maxOp (spElem d (uΓ g)) (vΓ h) ∈ V :=
    subset_closure (StarAlgebra.subset_adjoin ℂ _ ⟨(d,g,h),rfl⟩)
  have hu : uΓ 1 = 1 := Subtype.ext (congrArg (fun x : unitary (B Γ) => x.val) (map_one (leftReg Γ)))
  have hv : vΓ 1 = 1 := Subtype.ext (congrArg (fun x : unitary (B Γ) => x.val) (map_one (rightReg Γ)))
  have hmul (d e : D.Elem) (g h : Γ) :
      spElem d (uΓ g) * spElem e (uΓ h) = spElem (d*e) (uΓ (g*h)) := by
    apply Subtype.ext
    change (d.val ⊗ₒ (uΓ g).val) * (e.val ⊗ₒ (uΓ h).val) =
      (d.val*e.val) ⊗ₒ (uΓ (g*h)).val
    rw [tensor_mul, reg_mul_u]
    rfl
  have hstar (d : D.Elem) (g : Γ) : star (spElem d (uΓ g)) = spElem (star d) (uΓ g⁻¹) := by
    apply Subtype.ext
    change star (d.val ⊗ₒ (uΓ g).val) = star d.val ⊗ₒ (uΓ g⁻¹).val
    rw [tensor_star]
    exact congrArg (fun a : B Γ => (star d.val) ⊗ₒ a) (rep_star (leftReg Γ) g)
  let hmon : Submonoid (B (DiagonalIndex D)) :=
    { carrier := cornerGenerators D
      one_mem' := by
        refine ⟨(1,1,1), ?_⟩
        change maxOp (spElem (1 : D.Elem) (uΓ 1)) (vΓ 1) = 1
        have he : spElem (1 : D.Elem) (1 : Q.Elem) = 1 := Subtype.ext one_tensor_one
        rw [hu, hv, he, maxOp_eq_mul, map_one, map_one, mul_one]
      mul_mem' := by
        rintro _ _ ⟨⟨d,g,h⟩,rfl⟩ ⟨⟨e,i,j⟩,rfl⟩
        refine ⟨(d*e,g*i,h*j), ?_⟩
        simp only [maxOp_eq_mul]
        rw [← hmul, right_regular_mul, map_mul, map_mul]
        rw [mul_assoc, mul_assoc (L _), ← mul_assoc (R _), ← (maxLegs_commute (spElem e (uΓ i)) (vΓ h)).eq,
          mul_assoc, ← mul_assoc (L _)]
    }
  have hstarSet : cornerGenerators D ∪ star (cornerGenerators D) = cornerGenerators D := by
    apply Set.union_eq_left.mpr
    intro x hx
    obtain ⟨⟨d,g,h⟩,hq⟩ := Set.mem_star.mp hx
    refine ⟨(star d,g⁻¹,h⁻¹), ?_⟩
    have hh : star (maxOp (spElem d (uΓ g)) (vΓ h)) =
        maxOp (spElem (star d) (uΓ g⁻¹)) (vΓ h⁻¹) := by
      simp only [maxOp_eq_mul, star_mul, ← map_star, hstar, reg_star_v]
      exact (maxLegs_commute _ _).eq.symm
    exact hh.symm.trans ((congrArg star hq).trans (star_star x))
  have hK : K.set = closure (Submodule.span ℂ (cornerGenerators D) : Set (B (DiagonalIndex D))) := by
    change closure (↑((StarAlgebra.adjoin ℂ (cornerGenerators D)).toSubalgebra.toSubmodule) :
      Set (B (DiagonalIndex D))) = _
    rw [StarAlgebra.adjoin_eq_span, hstarSet]
    have hm : Submonoid.closure (cornerGenerators D) = hmon := by
      change Submonoid.closure (hmon : Set (B (DiagonalIndex D))) = hmon
      exact Submonoid.closure_eq hmon
    rw [hm]
    rfl
  have hleftGen (d : D.Elem) (g : Γ) : L (spElem d (uΓ g)) ∈ V := by
    have ht := hgen d g 1
    rw [hv, maxOp_eq_mul, map_one, mul_one] at ht
    exact ht
  have hleftTensor (d : D.Elem) (a : Q.Elem) : L (spElem d a) ∈ V :=
    closed_linear_extension ((linearStarHom L).comp (spatialWithLeft D d)) V K.closed dense_regular_span
      (by rintro _ ⟨g,rfl⟩; exact hleftGen d g) a
  have hleft (a : (D ⊗ₛ Q).Elem) : L a ∈ V :=
    closed_linear_extension (linearStarHom L) V K.closed (dense_spatial_span D)
      (by rintro _ ⟨⟨d,b⟩,rfl⟩; exact hleftTensor d b) a
  have hright (b : Qρ.Elem) : R b ∈ V := by
    apply closed_linear_extension (linearStarHom R) V K.closed dense_right_span _ b
    rintro _ ⟨g,rfl⟩
    have ht := hgen 1 1 g
    rw [hu, ← show spatialLeft D 1 = spElem 1 1 from rfl, map_one, maxOp_eq_mul, map_one,
      one_mul] at ht
    exact ht
  rw [← hK]
  apply cstarGen_le K.closed
  rintro _ ⟨a,b,rfl⟩
  rw [maxOp_eq_mul]
  exact K.alg.mul_mem (hleft a) (hright b)

private theorem compression_of_generator (D : Alg ι) (d : D.Elem) (x y : Γ) :
    pD D * maxOp (spElem d (uΓ x)) (vΓ y) * pD D =
      if x = y then cornerEmbedding D d else 0 := by
  classical
  have hm : spElem d (uΓ x) = spatialLeft D d * spatialRight D (uΓ x) := by
    apply Subtype.ext
    change d.val ⊗ₒ (uΓ x).val =
      (d.val ⊗ₒ (1 : B Γ)) * ((1 : B ι) ⊗ₒ (uΓ x).val)
    rw [tensor_mul, mul_one, one_mul]
  have he : maxOp (spElem d (uΓ x)) (vΓ y) =
      coeffLeft D d * maxOp (spElem (1 : D.Elem) (uΓ x)) (vΓ y) := by
    rw [maxOp_eq_mul, maxOp_eq_mul, hm, map_mul, mul_assoc]
    rfl
  rw [he, ← mul_assoc (pD D), (coeff_projection_commute D d).eq.symm,
    mul_assoc (coeffLeft D d), mul_assoc (coeffLeft D d), compression_trace D x y]
  split
  · rfl
  · rw [mul_zero]

private theorem corner_set_eq (D : Alg ι) :
    (corner ((D ⊗ₛ Q) ⊗ₘ Qρ).forget (pD D)).set = Set.range (cornerEmbedding D) := by
  classical
  let M := (D ⊗ₛ Q) ⊗ₘ Qρ
  let f := cornerEmbedding D
  let R := f.range
  let P := pD D
  have hc : IsClosed (R : Set (B (DiagonalIndex D))) :=
    (NonUnitalStarAlgHom.isometry f (corner_embedding_injective D)).isClosedEmbedding.isClosed_range
  have hs : IsClosed {x : B (DiagonalIndex D) | P*x*P ∈ R} :=
    hc.preimage ((continuous_const.mul continuous_id).mul continuous_const)
  have hspan (x : B (DiagonalIndex D)) (hx : x ∈ Submodule.span ℂ (cornerGenerators D)) :
      P*x*P ∈ R := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨d,g,h⟩,rfl⟩ := hx
      rw [compression_of_generator]
      split
      · exact ⟨d,rfl⟩
      · exact R.zero_mem
    | zero =>
      rw [mul_zero, zero_mul]
      exact R.zero_mem
    | add x y _ _ hx hy =>
      rw [mul_add, add_mul]
      exact R.add_mem hx hy
    | smul z x _ hx =>
      simpa only [mul_smul_comm, smul_mul_assoc] using
        (show z • (P*x*P) ∈ R from SMulMemClass.smul_mem z hx)
  have hcomp (x : B (DiagonalIndex D)) (hx : x ∈ M.set) : P*x*P ∈ R :=
    closure_minimal (fun x hx => hspan x hx) hs (corner_generators_dense D hx)
  apply Set.Subset.antisymm
  · apply closure_minimal _ hc
    apply NonUnitalStarAlgebra.adjoin_le
    rintro _ ⟨x,hx,rfl⟩
    exact hcomp x hx
  · rintro _ ⟨d,rfl⟩
    apply subset_closure (NonUnitalStarAlgebra.subset_adjoin ℂ _ ?_)
    refine ⟨maxOp (spElem d (1 : Q.Elem)) (1 : Qρ.Elem), maxOp_mem _ _, ?_⟩
    have hp : P * P = P := (pD_isStarProjection D).1
    rw [maxOp_eq_mul, map_one, mul_one]
    change P * coeffLeft D d * P = coeffLeft D d * P
    rw [← (coeff_projection_commute D d).eq, mul_assoc, hp]

/-- The nonzero Kazhdan kernel projection, its corner range, and the abstract corner isomorphism. -/
theorem kazhdan_corner [Nonempty ι] (D : Alg ι) :
    let M := (D ⊗ₛ Q) ⊗ₘ Qρ
    IsStarProjection (pD D) ∧ pD D ≠ 0 ∧ kappa (D ⊗ₛ Q) Qρ (kazhdanElem D) = 0 ∧
    (corner M.forget (pD D)).set = Set.range (fun d : D.Elem =>
      maxOp (spElem d (1 : Q.Elem)) (1 : Qρ.Elem) * pD D) ∧
    IsNIso (corner M.forget (pD D)) D.forget := by
  let M := (D ⊗ₛ Q) ⊗ₘ Qρ
  let C := corner M.forget (pD D)
  have hP := pD_isStarProjection D
  have hinj := corner_embedding_injective D
  have hP₀ : pD D ≠ 0 := by
    intro hp
    have h : cornerEmbedding D 1 = cornerEmbedding D 0 := by
      change coeffLeft D (1 : D.Elem) * pD D = coeffLeft D (0 : D.Elem) * pD D
      rw [hp, mul_zero, mul_zero]
    have h01 : (1 : D.Elem) = 0 := hinj h
    have hh := congrArg (fun a : D.Elem => a.val) h01
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hδ : delta i i = 1 := by classical simp [delta]
    have hh' := congrArg (fun a : B ι => a (delta i) i) hh
    change delta i i = 0 at hh'
    rw [hδ] at hh'
    exact one_ne_zero hh'
  have hr : C.set = Set.range (cornerEmbedding D) := corner_set_eq D
  refine ⟨hP, hP₀, kazhdan_spatial_zero D, ?_, ?_⟩
  · rw [hr]
    exact congrArg Set.range (funext (corner_embedding_apply D))
  · let f : D.Elem →⋆ₙₐ[ℂ] C.Elem :=
      (cornerEmbedding D).codRestrict C.alg fun d => by
        change cornerEmbedding D d ∈ C.set
        rw [hr]
        exact Set.mem_range_self d
    have hf : Function.Bijective f := by
      constructor
      · exact (NonUnitalStarAlgHom.injective_codRestrict _ _ _).2 hinj
      · intro x
        have hx : x.val ∈ C.set := x.property
        rw [hr] at hx
        obtain ⟨d,hd⟩ := hx
        exact ⟨d, Subtype.ext hd⟩
    exact ⟨(StarAlgEquiv.ofBijective f hf).symm⟩

/-- Lemma 4.1, the nonzero projection in the kernel of the canonical map onto the minimal tensor
product, and the corner it cuts out. -/
theorem kazhdan_corner_iso {ι : Type} [Nonempty ι] (D : Alg ι) :
    let M := (D ⊗ₛ Q) ⊗ₘ Qρ
    IsStarProjection (pD D) ∧ pD D ≠ 0 ∧ kappa (D ⊗ₛ Q) Qρ (kazhdanElem D) = 0 ∧
      ∃ e : D.Elem ≃⋆ₐ[ℂ] (corner M.forget (pD D)).Elem,
        ∀ d, (e d).val = maxOp (spElem d (1 : Q.Elem)) (1 : Qρ.Elem) * pD D := by
  obtain ⟨hp, hne, hzero, _, _⟩ := kazhdan_corner D
  let C := corner ((D ⊗ₛ Q) ⊗ₘ Qρ).forget (pD D)
  have hr : C.set = Set.range (cornerEmbedding D) := corner_set_eq D
  let f : D.Elem →⋆ₙₐ[ℂ] C.Elem :=
    (cornerEmbedding D).codRestrict C.alg fun d => by
      change cornerEmbedding D d ∈ C.set
      rw [hr]
      exact Set.mem_range_self d
  have hf : Function.Bijective f := by
    refine ⟨(NonUnitalStarAlgHom.injective_codRestrict _ _ _).2 (corner_embedding_injective D), ?_⟩
    intro x
    have hx : x.val ∈ C.set := x.property
    rw [hr] at hx
    obtain ⟨d, hd⟩ := hx
    exact ⟨d, Subtype.ext hd⟩
  exact ⟨hp, hne, hzero, StarAlgEquiv.ofBijective f hf, corner_embedding_apply D⟩

end CloseCStarAlgebras
