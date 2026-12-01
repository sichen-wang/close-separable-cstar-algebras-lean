module

public import CloseCStarAlgebras.Kazhdan.Projection

/-! # The corner invariant

The isomorphism types of corners cut out by nonzero projections in the maximal tensor product with
`Qρ` form a countable set, which is an isomorphism invariant (Lemma 5.1).
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

open scoped CStarAlgebra
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

variable {ι κ μ : Type}
abbrev CornerProjection (S : Alg ι) :=
  {p : (S ⊗ₘ Qρ).Elem // IsStarProjection p.val ∧ p.val ≠ 0}
def projCorner {S : Alg ι} (p : CornerProjection S) :=
  corner (S ⊗ₘ Qρ).forget p.val.val
def PInvariant (S : Alg ι) (D : NAlg κ) := ∃ p : CornerProjection S, IsNIso (projCorner p) D
theorem close_projections (S : Alg ι) {p q : S.Elem}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (h : ‖p-q‖ < 1) :
    ∃ u : unitary S.Elem, u.val*p*star u.val = q := by
  rcases subsingleton_or_nontrivial S.Elem with hS | hS
  · exact ⟨1, Subsingleton.elim _ _⟩
  have hp₂ : p * p = p := hp.1
  have hq₂ : q * q = q := hq.1
  have hq₃ (x : S.Elem) : q * (q * x) = q * x := by rw [← mul_assoc, hq₂]
  have hps : star p = p := hp.2
  have hqs : star q = q := hq.2
  let z := q * p + (1 - q) * (1 - p)
  have hzp : z * p = q * z := by
    dsimp [z]
    simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hp₂, hq₂, hq₃]
    abel
  have hpz : p * star z = star z * q := by
    simpa only [star_mul, hps, hqs, star_star] using congrArg star hzp
  have hzstar : star z = p * q + (1 - p) * (1 - q) := by
    simp [z, hps, hqs]
  have hprod (a b : S.Elem) (ha : a * a = a) (hb : b * b = b) :
      (a * b + (1 - a) * (1 - b)) * (b * a + (1 - b) * (1 - a)) =
        1 - (a - b)^2 := by
    have h₂ (x : S.Elem) : b * (b * x) = b * x := by rw [← mul_assoc, hb]
    simp only [pow_two, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one]
    simp only [mul_assoc, ha, hb, h₂]
    abel
  have hzz : star z * z = 1 - (p - q)^2 := by
    rw [hzstar]
    exact hprod p q hp₂ hq₂
  have hzz' : z * star z = star z * z := by
    conv_lhs => rw [hzstar]
    change (q * p + (1 - q) * (1 - p)) * _ = _
    rw [hprod q p hq₂ hp₂, hzz, ← neg_sub p q, neg_sq]
  have hunit : IsUnit (star z * z) := by
    rw [hzz]
    apply isUnit_one_sub_of_norm_lt_one
    exact (norm_pow_le _ _).trans_lt (by nlinarith [norm_nonneg (p-q)])
  let r := cfc Real.sqrt (star z * z)
  have hzsa : IsSelfAdjoint (star z * z) := by
    change star (star z * z) = star z * z
    rw [star_mul, star_star]
  have hr₂ : r * r = star z * z := by
    dsimp [r]
    rw [← cfc_mul Real.sqrt Real.sqrt _ Real.continuous_sqrt.continuousOn
      Real.continuous_sqrt.continuousOn]
    exact (cfc_congr (g := id) fun x hx =>
      Real.mul_self_sqrt (spectrum_star_mul_self_nonneg (b := z) x hx)).trans
        (cfc_id ℝ (star z * z) hzsa)
  have hrsa : IsSelfAdjoint r := cfc_predicate Real.sqrt _
  obtain ⟨v, hv⟩ : IsUnit r := ((Commute.refl r).isUnit_mul_iff.mp (hr₂ ▸ hunit)).1
  have hc : Commute (star z * z) p := by
    change (star z * z) * p = p * (star z * z)
    rw [mul_assoc, hzp, ← mul_assoc, ← hpz, mul_assoc]
  have hcr : Commute (v : S.Elem) p := by
    rw [hv]
    exact hc.cfc_real _
  have hvi : star (↑v⁻¹ : S.Elem) = ↑v⁻¹ := by
    have hvsa : star v = v := by
      apply Units.ext
      change star (v : S.Elem) = (v : S.Elem)
      rw [hv]
      exact hrsa
    exact congrArg (fun t : S.Elemˣ => (↑t : S.Elem)) (star_inv v ▸ congrArg Inv.inv hvsa)
  let u : S.Elem := z * ↑v⁻¹
  have huz : IsUnit z := (Commute.isUnit_mul_iff hzz'.symm |>.mp hunit).2
  have huu : star u * u = 1 := by
    simp only [u, star_mul, hvi]
    rw [mul_assoc, ← mul_assoc (star z), ← hr₂, ← hv]
    simp [mul_assoc]
  have hu : u ∈ unitary S.Elem := (huz.mul v⁻¹.isUnit).mem_unitary_of_star_mul_self huu
  refine ⟨⟨u, hu⟩, ?_⟩
  change u * p * star u = q
  have hui : u * p = q * u := by
    dsimp [u]
    rw [mul_assoc, (hcr.units_inv_left).eq, ← mul_assoc, hzp, mul_assoc]
  rw [hui, mul_assoc, hu.2, mul_one]

private theorem mem_corner_iff (S : Alg ι) (p : S.Elem) (hp : IsStarProjection p)
    (x : B ι) :
    x ∈ (corner S.forget p.val).set ↔
      x ∈ S.set ∧ p.val * x = x ∧ x * p.val = x := by
  let e := p.val
  have he : e * e = e := congrArg (fun t : S.Elem => t.val) hp.1
  have hs : star e = e := congrArg (fun t : S.Elem => t.val) hp.2
  let C : NonUnitalStarSubalgebra ℂ (B ι) :=
    { carrier := {x | x ∈ S.set ∧ e*x = x ∧ x*e = x}
      zero_mem' := ⟨S.alg.zero_mem, mul_zero _, zero_mul _⟩
      add_mem' := fun hx hy =>
        ⟨S.alg.add_mem hx.1 hy.1, by rw [mul_add, hx.2.1, hy.2.1],
          by rw [add_mul, hx.2.2, hy.2.2]⟩
      mul_mem' := fun hx hy =>
        ⟨S.alg.mul_mem hx.1 hy.1, by rw [← mul_assoc, hx.2.1],
          by rw [mul_assoc, hy.2.2]⟩
      smul_mem' := fun r _ hx =>
        ⟨S.alg.smul_mem hx.1 r, by rw [mul_smul_comm, hx.2.1],
          by rw [smul_mul_assoc, hx.2.2]⟩
      star_mem' := fun hx =>
        ⟨star_mem hx.1, by simpa only [star_mul, hs] using congrArg star hx.2.2,
          by simpa only [star_mul, hs] using congrArg star hx.2.1⟩ }
  have hC : IsClosed (C : Set (B ι)) :=
    S.closed.inter ((isClosed_eq (continuous_const.mul continuous_id) continuous_id).inter
      (isClosed_eq (continuous_id.mul continuous_const) continuous_id))
  have hcomp : (fun x => e*x*e) '' S.forget.set ⊆ C := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨S.alg.mul_mem (S.alg.mul_mem p.property hy) p.property,
      by rw [← mul_assoc, ← mul_assoc, he],
      by rw [mul_assoc (e*y), he]⟩
  constructor
  · intro hx
    exact closure_minimal (NonUnitalStarAlgebra.adjoin_le hcomp) hC hx
  · rintro ⟨hx, hl, hr⟩
    apply subset_closure (NonUnitalStarAlgebra.subset_adjoin ℂ _ ?_)
    exact ⟨x, hx, by change p.val * x * p.val = x; rw [hl, hr]⟩

private theorem corner_equiv {S : Alg ι} {T : Alg κ}
    (f : S.Elem ≃⋆ₐ[ℂ] T.Elem) {p : S.Elem} {q : T.Elem}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hf : f p = q) :
    IsNIso (corner S.forget p.val) (corner T.forget q.val) := by
  let F (x : (corner S.forget p.val).Elem) : S.Elem :=
    ⟨x.val, ((mem_corner_iff S p hp _).mp x.property).1⟩
  let G (y : (corner T.forget q.val).Elem) : T.Elem :=
    ⟨y.val, ((mem_corner_iff T q hq _).mp y.property).1⟩
  have hmem (x : (corner S.forget p.val).Elem) :
      (f (F x)).val ∈ (corner T.forget q.val).set := by
    obtain ⟨_, hl, hr⟩ := (mem_corner_iff S p hp _).mp x.property
    have hl' : p * F x = F x := Subtype.ext hl
    have hr' : F x * p = F x := Subtype.ext hr
    refine (mem_corner_iff T q hq _).mpr ⟨(f (F x)).property, ?_, ?_⟩
    · exact congrArg (fun z : T.Elem => z.val)
        (show q * f (F x) = f (F x) by rw [← hf, ← map_mul, hl'])
    · exact congrArg (fun z : T.Elem => z.val)
        (show f (F x) * q = f (F x) by rw [← hf, ← map_mul, hr'])
  have hback (y : (corner T.forget q.val).Elem) :
      (f.symm (G y)).val ∈ (corner S.forget p.val).set := by
    obtain ⟨_, hl, hr⟩ := (mem_corner_iff T q hq _).mp y.property
    have hfe : f.symm q = p := by rw [← hf, f.symm_apply_apply]
    have hl' : q * G y = G y := Subtype.ext hl
    have hr' : G y * q = G y := Subtype.ext hr
    refine (mem_corner_iff S p hp _).mpr ⟨(f.symm (G y)).property, ?_, ?_⟩
    · exact congrArg (fun z : S.Elem => z.val)
        (show p * f.symm (G y) = f.symm (G y) by rw [← hfe, ← map_mul, hl'])
    · exact congrArg (fun z : S.Elem => z.val)
        (show f.symm (G y) * p = f.symm (G y) by rw [← hfe, ← map_mul, hr'])
  refine ⟨{ toFun := fun x => ⟨(f (F x)).val, hmem x⟩
            invFun := fun y => ⟨(f.symm (G y)).val, hback y⟩
            left_inv := fun x => Subtype.ext (congrArg (fun z : S.Elem => z.val) (f.symm_apply_apply (F x)))
            right_inv := fun y => Subtype.ext (congrArg (fun z : T.Elem => z.val) (f.apply_symm_apply (G y)))
            map_mul' := fun x y => Subtype.ext (congrArg (fun z : T.Elem => z.val) (map_mul f (F x) (F y)))
            map_add' := fun x y => Subtype.ext (congrArg (fun z : T.Elem => z.val) (map_add f (F x) (F y)))
            map_smul' := fun r x => Subtype.ext (congrArg (fun z : T.Elem => z.val) (map_smul f r (F x)))
            map_star' := fun x => Subtype.ext (congrArg (fun z : T.Elem => z.val) (map_star f (F x))) }⟩

private theorem max_equiv {S : Alg ι} {T : Alg κ} (e : S.Elem ≃⋆ₐ[ℂ] T.Elem) :
    Nonempty ((S ⊗ₘ Qρ).Elem ≃⋆ₐ[ℂ] (T ⊗ₘ Qρ).Elem) := by
  obtain ⟨f, hf, hfu⟩ := max_functor e.toStarAlgHom (StarAlgHom.id ℂ Qρ.Elem)
  obtain ⟨g, hg, hgu⟩ := max_functor e.symm.toStarAlgHom (StarAlgHom.id ℂ Qρ.Elem)
  obtain ⟨iS, hiS, hiSu⟩ := max_functor (StarAlgHom.id ℂ S.Elem) (StarAlgHom.id ℂ Qρ.Elem)
  obtain ⟨iT, hiT, hiTu⟩ := max_functor (StarAlgHom.id ℂ T.Elem) (StarAlgHom.id ℂ Qρ.Elem)
  have hgS : g.comp f = StarAlgHom.id ℂ _ :=
    (hiSu _ (by intro a b; change g (f (maxElem a b)) = _; rw [hf, hg]; simp)).trans
      (hiSu _ (fun _ _ => rfl)).symm
  have hfT : f.comp g = StarAlgHom.id ℂ _ :=
    (hiTu _ (by intro a b; change f (g (maxElem a b)) = _; rw [hg, hf]; simp)).trans
      (hiTu _ (fun _ _ => rfl)).symm
  exact ⟨StarAlgEquiv.ofStarAlgHom f g hgS hfT⟩

private theorem right_regular_separable : TopologicalSpace.SeparableSpace Qρ.Elem := by
  let ρ : Γ →* B Γ := (unitary (B Γ)).subtype.comp (rightReg Γ)
  let s := Set.range ρ
  have hs : s ∪ star s = s := by
    apply Set.union_eq_left.mpr
    intro x hx
    obtain ⟨g, hg⟩ := Set.mem_star.mp hx
    refine ⟨g⁻¹, ?_⟩
    change ((rightReg Γ) g⁻¹).val = x
    rw [map_inv, ← Unitary.star_eq_inv]
    exact (congrArg star hg).trans (star_star x)
  have hmon : Submonoid.closure s = MonoidHom.mrange ρ :=
    Submonoid.closure_eq (S := MonoidHom.mrange ρ)
  have hss : (Qρ.set : Set (B Γ)) =
      closure (Submodule.span ℂ s : Set (B Γ)) := by
    change closure (((StarAlgebra.adjoin ℂ s).toSubalgebra.toSubmodule :
      Submodule ℂ (B Γ)) : Set (B Γ)) = _
    rw [StarAlgebra.adjoin_eq_span, hs, hmon]
    rfl
  exact TopologicalSpace.IsSeparable.separableSpace
    (hss ▸ ((Set.countable_range ρ).isSeparable.span (R := ℂ)).closure :
      TopologicalSpace.IsSeparable Qρ.set)

private theorem projection_image {S : Alg ι} {T : Alg κ}
    (e : S.Elem ≃⋆ₐ[ℂ] T.Elem) {p : S.Elem} (hp : IsStarProjection p) :
    IsStarProjection (e p) := by
  constructor
  · exact (map_mul e p p).symm.trans (congrArg e hp.1)
  · exact (map_star e p).symm.trans (congrArg e hp.2)

private theorem projection_coe_iff (S : Alg ι) (p : S.Elem) :
    IsStarProjection p.val ↔ IsStarProjection p :=
  ⟨fun h => ⟨Subtype.ext h.1, Subtype.ext h.2⟩,
    fun h => ⟨congrArg (fun x : S.Elem => x.val) h.1,
      congrArg (fun x : S.Elem => x.val) h.2⟩⟩

private theorem invariant_of_equiv {S : Alg ι} {T : Alg κ}
    (e : (S ⊗ₘ Qρ).Elem ≃⋆ₐ[ℂ] (T ⊗ₘ Qρ).Elem) (D : NAlg μ) :
    PInvariant S D → PInvariant T D := by
  rintro ⟨p, ⟨ep⟩⟩
  have hp := (projection_coe_iff (S ⊗ₘ Qρ) p.val).mp p.property.1
  have hq := projection_image e hp
  let q : CornerProjection T :=
    ⟨e p.val, (projection_coe_iff (T ⊗ₘ Qρ) _).mpr hq, fun h =>
      p.property.2 (congrArg (fun x : (S ⊗ₘ Qρ).Elem => x.val)
        (e.injective ((Subtype.ext h : e p.val = 0).trans (map_zero e).symm)))⟩
  obtain ⟨f⟩ := corner_equiv e hp hq rfl
  exact ⟨q, ⟨f.symm.trans ep⟩⟩
/-- Lemma 5.1, invariance and countability of isomorphism types of corners. -/
theorem countable_invariant (S : Alg ι) [TopologicalSpace.SeparableSpace S.Elem] :
    (∀ (S' : Alg κ), IsIso S S' → ∀ D : NAlg μ, PInvariant S D ↔ PInvariant S' D) ∧
    ∃ T : Set (CornerProjection S), T.Countable ∧ ∀ p : CornerProjection S,
      ∃ q ∈ T, IsNIso (projCorner p) (projCorner q) := by
  constructor
  · rintro T ⟨e⟩ D
    obtain ⟨f⟩ := max_equiv e
    exact ⟨invariant_of_equiv f D, invariant_of_equiv f.symm D⟩
  · let := right_regular_separable
    let := max_separable S Qρ
    let : TopologicalSpace.SeparableSpace (CornerProjection S) := inferInstance
    obtain ⟨T, hc, hd⟩ := TopologicalSpace.exists_countable_dense (CornerProjection S)
    refine ⟨T, hc, fun p => ?_⟩
    obtain ⟨q, hq, hpq⟩ := Metric.mem_closure_iff.mp (hd p) 1 zero_lt_one
    have hn : ‖p.val - q.val‖ < 1 := by
      simpa only [dist_eq_norm] using (show dist p.val q.val < 1 from hpq)
    have hp := (projection_coe_iff (S ⊗ₘ Qρ) p.val).mp p.property.1
    have hq' := (projection_coe_iff (S ⊗ₘ Qρ) q.val).mp q.property.1
    obtain ⟨u, hu⟩ := close_projections (S ⊗ₘ Qρ) hp hq' hn
    let e := Unitary.conjStarAlgAut ℂ _ u
    exact ⟨q, hq, corner_equiv e hp hq' hu⟩

end CloseCStarAlgebras
