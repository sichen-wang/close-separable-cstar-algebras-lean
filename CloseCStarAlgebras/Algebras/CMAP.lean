module

public import CloseCStarAlgebras.Algebras.Perturbation
public import CloseCStarAlgebras.Axioms

/-! # Remark 3.5

The bijections `T_t` and their inverses have completely bounded norm at most `1 + 2 c t`, and
rescaled images approximate contractions in both directions. `full_remark` collects these facts
with the constant `c t`, and `F_remark` states Remark 3.5 with the constants of the paper: the
algebras `F t` are not nuclear and have the completely bounded approximation property with constant
one, and for `0 < t ≤ 1/2` the algebras `F t` and `F 0` are within `16t` in both Kadison–Kastler
distances and within `(1 + 8t)²` in completely bounded Banach–Mazur distance, while they are not
isomorphic.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

private theorem amp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℕ) (x : Matrix (Fin n) (Fin n) (Op E)) (v : Col n E) (i : Fin n) :
    (amp n x v) i = ∑ j, x i j (v j) :=
  (exists_amp n x).choose_spec v i

private theorem amp_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℕ) (x y : Matrix (Fin n) (Fin n) (Op E)) :
    amp n (fun i j => x i j - y i j) = amp n x - amp n y := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  change (amp n _ v) i = (amp n x v) i - (amp n y v) i
  rw [amp_apply n (fun i j => x i j - y i j) v i, amp_apply n x v i, amp_apply n y v i]
  simp only [sub_apply, Finset.sum_sub_distrib]

private theorem amp_real_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℕ) (a : ℝ) (x : Matrix (Fin n) (Fin n) (Op E)) :
    amp n (fun i j => a • x i j) = a • amp n x := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  change (amp n _ v) i = a • (amp n x v) i
  rw [amp_apply n (fun i j => a • x i j) v i, amp_apply n x v i]
  simp only [smul_apply, Finset.smul_sum]

private theorem norm_of_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x y : Op E) {η : ℝ} (h : ‖y - x‖ ≤ η * ‖x‖) :
    ‖y‖ ≤ (1 + η) * ‖x‖ := by
  calc
    ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
    _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
    _ ≤ (1 + η) * ‖x‖ := by linarith [add_mul 1 η ‖x‖]

private theorem rescale_of_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x y : Op E) {η : ℝ} (hη : 0 ≤ η) (hx : ‖x‖ ≤ 1)
    (h : ‖y - x‖ ≤ η * ‖x‖) :
    ‖(1 + η)⁻¹ • y‖ ≤ 1 ∧ ‖x - (1 + η)⁻¹ • y‖ ≤ 2 * η := by
  have hpos : 0 < 1 + η := by positivity
  have hy : ‖y‖ ≤ 1 + η := (norm_of_near x y h).trans
    (mul_le_of_le_one_right hpos.le hx)
  have hy' : ‖(1 + η)⁻¹ • y‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hpos.le)).trans_eq
      (inv_mul_cancel₀ hpos.ne')
  refine ⟨hy', ?_⟩
  have hy_sub : y - (1 + η)⁻¹ • y = η • ((1 + η)⁻¹ • y) := by
    calc
      y - (1 + η)⁻¹ • y = ((1 : ℝ) - (1 + η)⁻¹) • y := by rw [sub_smul, one_smul]
      _ = η • ((1 + η)⁻¹ • y) := by rw [smul_smul]; congr 1; field_simp; ring
  calc
    ‖x - (1 + η)⁻¹ • y‖ = ‖(x - y) + (y - (1 + η)⁻¹ • y)‖ := by
      rw [sub_add_sub_cancel]
    _ ≤ ‖x-y‖ + ‖y - (1 + η)⁻¹ • y‖ := norm_add_le _ _
    _ ≤ 2 * η := by
      rw [hy_sub, norm_smul, Real.norm_of_nonneg hη, norm_sub_rev]
      linarith [h.trans (mul_le_of_le_one_right hη hx), mul_le_of_le_one_right hη hy']

private theorem cb_norm_of_near {S C : Alg HIndex} (f : S.Elem → C.Elem)
    {η : ℝ} (h : CBBound (X := S.set) (fun x => (f x).val - x.val) η) :
    CBBound (X := S.set) (fun x => (f x).val) (1 + η) := by
  refine ⟨add_nonneg zero_le_one h.1, ?_⟩
  intro n x
  have h' := h.2 n x
  rw [amp_sub n (fun i j => (f (x i j)).val) (fun i j => (x i j).val)] at h'
  exact norm_of_near _ _ h'

/-- The bijection `T_t` and its inverse have completely bounded norm at most `1 + 2 c t`. -/
theorem cb_norm_bounds {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    let T := deformationMap (show t ∈ Set.Ico 0 1 from ⟨ht.1.le, ht.2⟩)
    CBBound (X := (F 0).set) (fun x => (T x).val) (1+2*c t) ∧
    CBBound (X := (F t).set) (fun x => (T.symm x).val) (1+2*c t) := by
  dsimp only
  let ht' : t ∈ Set.Ico 0 1 := ⟨ht.1.le, ht.2⟩
  have h := (deformation_bounds ht').2.2
  exact ⟨cb_norm_of_near _ h.1, cb_norm_of_near _ h.2⟩
def RescaledClose {ι : Type} {S C : Alg ι} (f : S.Elem → C.Elem) (c : ℝ) :=
  ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) S.Elem),
    let X := amp n (fun i j => (x i j).val)
    let Y := amp n (fun i j => (1+2*c)⁻¹ • (f (x i j)).val)
    ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 ∧ ‖X-Y‖ ≤ 4*c
/-- Rescaled images under `T_t` and its inverse approximate contractions in both directions. -/
theorem contractions_approximate {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    let T := deformationMap (show t ∈ Set.Ico 0 1 from ⟨ht.1.le, ht.2⟩)
    RescaledClose (S := F 0) (C := F t) T (c t) ∧ RescaledClose T.symm (c t) := by
  dsimp only
  let ht' : t ∈ Set.Ico 0 1 := ⟨ht.1.le, ht.2⟩
  have h := (deformation_bounds ht').2.2
  have hc : 0 ≤ c t := (norm_nonneg _).trans (W_conjugates ht).2.2
  have hbound {S C : Alg HIndex} (f : S.Elem → C.Elem)
      (hf : CBBound (X := S.set) (fun x => (f x).val - x.val) (2*c t)) :
      RescaledClose f (c t) := by
    intro n x
    dsimp only
    intro hx
    have h' := hf.2 n x
    rw [amp_sub n (fun i j => (f (x i j)).val) (fun i j => (x i j).val)] at h'
    let a : ℝ := (1 + 2*c t)⁻¹
    let y : Fin n → Fin n → B HIndex := fun i j => (f (x i j)).val
    let Y : Matrix (Fin n) (Fin n) (B HIndex) := fun i j => a • y i j
    have hY : amp n Y = a • amp n y := amp_real_smul n a y
    change ‖amp n Y‖ ≤ 1 ∧
      ‖amp n (fun i j => (x i j).val) - amp n Y‖ ≤ 4*c t
    rw [hY]
    obtain ⟨h₁, h₂⟩ := rescale_of_near _ (amp n y) (mul_nonneg (by norm_num) hc) hx h'
    exact ⟨h₁, h₂.trans_eq (by ring)⟩
  exact ⟨hbound _ h.1, hbound _ h.2⟩


/-- Remark 3.5 with the constant `c t` in place of `4t`, for `0 < t < 1`. -/
theorem full_remark :
    (∀ a ∈ Set.Ico (0:ℝ) 1, HasCMAP (F a).forget ∧ ¬ IsNuclear (F a)) ∧
    (∀ t ∈ Set.Ioo (0:ℝ) 1, dKKcb (F 0).set (F t).set ≤ 4*c t ∧
      dcbLE (F 0) (F t) ((1+2*c t)^2) ∧ ¬ IsIso (F 0) (F t)) ∧
    Filter.Tendsto (fun t => dKKcb (F 0).set (F t).set) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    ∀ ε > (0:ℝ), ∃ t ∈ Set.Ioo 0 1, ∃ b < 1+ε, dcbLE (F 0) (F t) b ∧ ¬ IsIso (F 0) (F t) := by
  exact ⟨fun _ ha => (F_approximation ha).symm, fun _ ht => F_distances ht, F_no_radius⟩

/-- Remark 3.5. -/
theorem F_remark :
    (∀ t ∈ Set.Icc (0:ℝ) (1/2), HasCMAP (F t).forget ∧ ¬ IsNuclear (F t)) ∧
    (∀ t ∈ Set.Ioc (0:ℝ) (1/2), dKK (F 0).set (F t).set ≤ 16 * t ∧
      dKKcb (F 0).set (F t).set ≤ 16 * t ∧
      (∃ T : (F 0).Elem ≃ₗ[ℂ] (F t).Elem, ActsOnSplit T ∧
        CBBound (X := (F 0).set) (fun x => (T x).val) (1 + 8 * t) ∧
        CBBound (X := (F t).set) (fun x => (T.symm x).val) (1 + 8 * t)) ∧
      dcbLE (F 0) (F t) ((1 + 8 * t) ^ 2) ∧ ¬ IsIso (F 0) (F t)) ∧
    ∀ ε > (0:ℝ), ∃ t ∈ Set.Ioc (0:ℝ) (1/2), ∃ b < 1 + ε, dcbLE (F 0) (F t) b ∧
      ¬ IsIso (F 0) (F t) := by
  have hdist (t : ℝ) (ht : t ∈ Set.Ioc 0 (1/2)) :
      dKK (F 0).set (F t).set ≤ 16 * t ∧ dKKcb (F 0).set (F t).set ≤ 16 * t ∧
        (∃ T : (F 0).Elem ≃ₗ[ℂ] (F t).Elem, ActsOnSplit T ∧
          CBBound (X := (F 0).set) (fun x => (T x).val) (1 + 8 * t) ∧
          CBBound (X := (F t).set) (fun x => (T.symm x).val) (1 + 8 * t)) ∧
        dcbLE (F 0) (F t) ((1 + 8 * t) ^ 2) ∧ ¬ IsIso (F 0) (F t) := by
    have ht' : t ∈ Set.Ioo 0 1 := ⟨ht.1, ht.2.trans_lt (by norm_num)⟩
    have hconst := c_le_four_mul ⟨ht.1.le, ht.2⟩
    obtain ⟨hcb, hbm, hnot⟩ := full_remark.2.1 t ht'
    have hcb' : dKKcb (F 0).set (F t).set ≤ 16 * t := hcb.trans (by linarith)
    have hc : 0 ≤ c t := (norm_nonneg _).trans (W_conjugates ht').2.2
    have hsq : (1 + 2 * c t) ^ 2 ≤ (1 + 8 * t) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    obtain ⟨T, hT, -, hnear⟩ := T_bounds ⟨ht.1.le, ht.2⟩
    refine ⟨(dKK_le_dKKcb _ _).trans hcb', hcb',
      ⟨T, hT, cb_norm_of_near _ hnear.1, cb_norm_of_near _ hnear.2⟩, ?_, hnot⟩
    intro δ hδ
    obtain ⟨Φ, a, b, ha, hb, hΦ, hΦinv, hab⟩ := hbm δ hδ
    exact ⟨Φ, a, b, ha, hb, hΦ, hΦinv, by linarith only [hab, hsq]⟩
  refine ⟨fun t ht => full_remark.1 t ⟨ht.1, ht.2.trans_lt (by norm_num)⟩, hdist, ?_⟩
  intro ε hε
  have hlim : Filter.Tendsto (fun t : ℝ => (1 + 8 * t) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hid : Filter.Tendsto (fun t : ℝ => t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
    simpa only [mul_zero, add_zero, one_pow] using ((hid.const_mul 8).const_add 1).pow 2
  have hmem : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioc (0 : ℝ) (1/2) :=
    Ioc_mem_nhdsGT (by norm_num)
  obtain ⟨t, ht, hlt⟩ := (hmem.and (hlim.eventually_lt_const (by linarith : 1 < 1 + ε))).exists
  exact ⟨t, ht, _, hlt, (hdist t ht).2.2.2⟩

end CloseCStarAlgebras
