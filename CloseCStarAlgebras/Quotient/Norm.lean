module

public import CloseCStarAlgebras.Basic.Algebras

/-! # Norms modulo an ideal

If a subalgebra meets a closed ideal only in zero, adding elements of the ideal does not decrease
the norm of its elements.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

variable {ι : Type*}

private theorem ideal_star_mem (A : Alg ι) (J : Set (B ι))
    (hJ : IsClosedIdealOf A.set J) (x : A.Elem) (hx : x.val ∈ J) :
    (star x).val ∈ J := by
  rw [← hJ.1.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  let d := star x * x
  let δ := (ε / 2) ^ 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let f (t : ℝ) := (max δ t)⁻¹
  have hf : Continuous f :=
    (continuous_const.max continuous_id).inv₀ fun t =>
      (hδ.trans_le (le_max_left δ t)).ne'
  let r : A.Elem := cfc f d * d * star x
  have hd : d.val ∈ J := (hJ.2.2.2.2.2 _ (star x).property _ hx).1
  have hr : r.val ∈ J :=
    (hJ.2.2.2.2.2 _ (star x).property _
      (hJ.2.2.2.2.2 _ (cfc f d).property _ hd).1).2
  refine ⟨r.val, hr, ?_⟩
  change dist (star x) r < ε
  rw [dist_eq_norm]
  let g (t : ℝ) := 1 - f t * t
  have hg : Continuous g := continuous_const.sub (hf.mul continuous_id)
  have hs : IsSelfAdjoint d := .star_mul_self x
  have hb : cfc g d = 1 - cfc f d * d := by
    rw [show cfc g d = cfc (fun _ : ℝ => 1) d - cfc (fun t => f t * t) d from
      cfc_sub (fun _ : ℝ => 1) (fun t => f t * t) d
        continuousOn_const (hf.continuousOn.mul continuousOn_id),
      cfc_const_one ℝ d hs, cfc_mul f (fun t => t) d hf.continuousOn continuousOn_id,
      cfc_id' ℝ d hs]
  have hdiff : star x - r = cfc g d * star x := by
    rw [hb, sub_mul, one_mul]
  rw [hdiff]
  have hsq : ‖cfc g d * star x‖ * ‖cfc g d * star x‖ =
      ‖cfc (fun t => g t * t * g t) d‖ := by
    have hs' : IsSelfAdjoint (cfc g d) := IsSelfAdjoint.cfc
    have h : (cfc g d * star x) * star (cfc g d * star x) = cfc g d * d * cfc g d := by
      rw [star_mul, star_star, hs'.star_eq, ← mul_assoc, mul_assoc (cfc g d) (star x) x]
    calc
      _ = ‖(cfc g d * star x) * star (cfc g d * star x)‖ := by
        simpa only [star_star, norm_star] using
          (CStarRing.norm_star_mul_self (x := star (cfc g d * star x))).symm
      _ = _ := by
        rw [h, cfc_mul (fun t => g t * t) g d (hg.continuousOn.mul continuousOn_id) hg.continuousOn,
          cfc_mul g (fun t => t) d hg.continuousOn continuousOn_id, cfc_id' ℝ d hs]
  let := CStarAlgebra.spectralOrder A.Elem
  let := CStarAlgebra.spectralOrderedRing A.Elem
  have hbound : ‖cfc (fun t => g t * t * g t) d‖ ≤ δ := by
    apply norm_cfc_le hδ.le
    intro t ht
    have ht₀ : 0 ≤ t := spectrum_nonneg_of_nonneg (star_mul_self_nonneg x) ht
    by_cases h : δ ≤ t
    · have ht' : t ≠ 0 := (hδ.trans_le h).ne'
      simp [g, f, max_eq_right h, ht', hδ.le]
    · have htδ : t ≤ δ := le_of_not_ge h
      have hg₀ : 0 ≤ g t := by
        dsimp [g, f]
        rw [max_eq_left htδ, ← div_eq_inv_mul]
        linarith [(div_le_one hδ).2 htδ]
      have hg₁ : g t ≤ 1 := by
        dsimp [g, f]
        exact sub_le_self _ (mul_nonneg (inv_nonneg.mpr (hδ.le.trans (le_max_left _ _))) ht₀)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc
        g t * t * g t ≤ 1 * t * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hg₁ ht₀) hg₁ hg₀ (by positivity)
        _ ≤ δ := by simpa using htδ
  have hsmall : ‖cfc g d * star x‖ * ‖cfc g d * star x‖ ≤ δ := hsq.trans_le hbound
  by_contra! h
  have hlarge := mul_le_mul h h hε.le (norm_nonneg (cfc g d * star x))
  have hδ' : δ < ε * ε := by
    simpa only [δ, pow_two] using
      (sq_lt_sq₀ (by positivity : 0 ≤ ε / 2) hε.le).mpr
        (div_lt_self hε (by norm_num : (1 : ℝ) < 2))
  exact (not_lt_of_ge (hlarge.trans hsmall)) hδ'

private theorem ideal_sub_mem (A : Alg ι) {J : Set (B ι)} (hJ : IsClosedIdealOf A.set J)
    {x y : B ι} (hx : x ∈ J) (hy : y ∈ J) : x - y ∈ J := by
  rw [sub_eq_add_neg]
  let yA : A.Elem := ⟨y, hJ.2.1 hy⟩
  have hneg : ((-1 : A.Elem) * yA).val ∈ J :=
    (hJ.2.2.2.2.2 _ (-1 : A.Elem).property _ hy).1
  rw [neg_mul, one_mul] at hneg
  exact hJ.2.2.2.1 _ hx _ hneg

private def congruentPairs (A : Alg ι) (J : Set (B ι)) (hJ : IsClosedIdealOf A.set J) :
    StarSubalgebra ℂ (A.Elem × A.Elem) where
  carrier := {z | z.1.val - z.2.val ∈ J}
  zero_mem' := by change (0 : B ι) - 0 ∈ J; simpa using hJ.2.2.1
  one_mem' := by change (1 : B ι) - 1 ∈ J; simpa using hJ.2.2.1
  add_mem' := by
    intro x y hx hy
    change x.1.val + y.1.val - (x.2.val + y.2.val) ∈ J
    rw [show x.1.val + y.1.val - (x.2.val + y.2.val) =
      (x.1.val - x.2.val) + (y.1.val - y.2.val) by abel]
    exact hJ.2.2.2.1 _ hx _ hy
  mul_mem' := by
    intro x y hx hy
    change x.1.val * y.1.val - x.2.val * y.2.val ∈ J
    rw [show x.1.val * y.1.val - x.2.val * y.2.val =
      x.1.val * (y.1.val - y.2.val) + (x.1.val - x.2.val) * y.2.val by
        simp only [mul_sub, sub_mul]
        abel]
    exact hJ.2.2.2.1 _ (hJ.2.2.2.2.2 _ x.1.property _ hy).1
      _ (hJ.2.2.2.2.2 _ y.2.property _ hx).2
  algebraMap_mem' r := by
    change algebraMap ℂ (B ι) r - algebraMap ℂ (B ι) r ∈ J
    simpa using hJ.2.2.1
  star_mem' := by
    intro x hx
    have h := ideal_star_mem A J hJ (x.1 - x.2) hx
    rw [star_sub] at h
    exact h

private theorem cfc_congruent_mem (A : Alg ι) {J : Set (B ι)}
    (hJ : IsClosedIdealOf A.set J) {x y : A.Elem} (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y)
    (hxy : x.val - y.val ∈ J) (f : ℝ → ℝ) (hf : Continuous f) :
    (cfc f x).val - (cfc f y).val ∈ J := by
  let S := congruentPairs A J hJ
  let : CStarAlgebra S := StarSubalgebra.cstarAlgebra S (h_closed := by
    change IsClosed ((fun z : A.Elem × A.Elem => z.1.val - z.2.val) ⁻¹' J)
    exact hJ.1.preimage ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)))
  let z : S := ⟨(x, y), hxy⟩
  have hz : IsSelfAdjoint z := Subtype.ext (Prod.ext hx.star_eq hy.star_eq)
  let p₁ := (StarAlgHom.fst ℂ A.Elem A.Elem).comp S.subtype
  let p₂ := (StarAlgHom.snd ℂ A.Elem A.Elem).comp S.subtype
  have hp₁ : Continuous p₁ := continuous_fst.comp continuous_subtype_val
  have hp₂ : Continuous p₂ := continuous_snd.comp continuous_subtype_val
  have h := (cfc f z).property
  change (p₁ (cfc f z)).val - (p₂ (cfc f z)).val ∈ J at h
  rwa [p₁.map_cfc f z hf.continuousOn hp₁ hz hx,
    p₂.map_cfc f z hf.continuousOn hp₂ hz hy] at h

theorem norm_le_norm_add_ideal (A C : Alg ι) (J : Set (B ι))
    (hJ : IsClosedIdealOf A.set J) (hC : C.set ⊆ A.set)
    (hdisj : C.set ∩ J = {0}) (c : C.Elem) {j : B ι} (hj : j ∈ J) :
    ‖c.val‖ ≤ ‖c.val + j‖ := by
  let i := StarSubalgebra.inclusion hC
  let a : A.Elem := i c
  let b : A.Elem := ⟨j, hJ.2.1 hj⟩
  by_cases hc : c.val = 0
  · simp [hc]
  have : Nontrivial A.Elem := nontrivial_of_ne a 0 (fun hh =>
    hc (congrArg (fun z : A.Elem => z.val) hh))
  let x := star a * a
  let y := star (a + b) * (a + b)
  have hxy : x.val - y.val ∈ J := by
    have hb := ideal_star_mem A J hJ b hj
    have h₁ := (hJ.2.2.2.2.2 _ (star (a+b)).property _ hj).1
    have h₂ := (hJ.2.2.2.2.2 _ a.property _ hb).2
    change (star a).val * a.val - (star (a + b)).val * (a.val + b.val) ∈ J
    rw [show (star a).val * a.val - (star (a + b)).val * (a.val + b.val) =
      0 - ((star (a + b)).val * b.val + (star b).val * a.val) by
        rw [star_add]
        change (star a).val * a.val - ((star a).val + (star b).val) * (a.val + b.val) =
          0 - (((star a).val + (star b).val) * b.val + (star b).val * a.val)
        simp only [add_mul, mul_add]
        abel]
    exact ideal_sub_mem A hJ hJ.2.2.1 (hJ.2.2.2.1 _ h₁ _ h₂)
  let f (t : ℝ) := max (t - ‖y‖) 0
  have hf : Continuous f := (continuous_id.sub continuous_const).max continuous_const
  have hx : IsSelfAdjoint x := .star_mul_self a
  have hy : IsSelfAdjoint y := .star_mul_self (a + b)
  have hy₀ : cfc f y = 0 := by
    rw [cfc_congr (g := fun _ => 0), cfc_const_zero]
    intro t ht
    exact max_eq_right (sub_nonpos.mpr
      ((le_abs_self t).trans (spectrum.norm_le_norm_of_mem ht)))
  have hz := cfc_congruent_mem A hJ hx hy hxy f hf
  rw [hy₀] at hz
  change (cfc f x).val - 0 ∈ J at hz
  rw [sub_zero] at hz
  let w := cfc f (star c * c)
  have hw : i w = cfc f x := by
    unfold w
    rw [i.map_cfc f _ hf.continuousOn
      (continuous_subtype_val.subtype_mk (fun z : C.Elem => hC z.property))
      (.star_mul_self c), map_mul, map_star]
  have hwJ : w.val ∈ J := by
    change (i w).val ∈ J
    rwa [hw]
  have hwz : w.val = 0 :=
    Set.mem_singleton_iff.mp (hdisj ▸ (show w.val ∈ C.set ∩ J from ⟨w.property, hwJ⟩))
  have hzero : cfc f x = 0 := by
    rw [← hw]
    exact Subtype.ext hwz
  by_contra! h
  change ‖a + b‖ < ‖a‖ at h
  have hnorm : ‖y‖ < ‖x‖ := by
    change ‖star (a + b) * (a + b)‖ < ‖star a * a‖
    rw [CStarRing.norm_star_mul_self (x := a + b), CStarRing.norm_star_mul_self (x := a)]
    exact mul_self_lt_mul_self (norm_nonneg _) h
  let := CStarAlgebra.spectralOrder A.Elem
  let := CStarAlgebra.spectralOrderedRing A.Elem
  have hm : ‖x‖ ∈ spectrum ℝ x := CStarAlgebra.norm_mem_spectrum_of_nonneg x (star_mul_self_nonneg a)
  have hle := norm_apply_le_norm_cfc f x hm hf.continuousOn hx
  dsimp only [f] at hle
  rw [hzero, norm_zero, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _),
    max_eq_left (sub_nonneg.mpr hnorm.le)] at hle
  exact (sub_pos.mpr hnorm).not_ge hle

end CloseCStarAlgebras
