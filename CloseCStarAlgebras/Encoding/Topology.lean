module

public import CloseCStarAlgebras.Encoding.Spaces

/-! # Topology of star graphs

Star graphs with different numbers of rays are not homeomorphic, and every self-homeomorphism of the
disjoint union of compact star graphs maps each component onto itself (Lemma 5.2(1)).
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

open Set

private def armDir (n : ℕ) (j : Fin (n+4)) : ℂ :=
  Complex.exp ((2 * Real.pi * j.val / (n+4) : ℝ) * Complex.I)

private theorem norm_armDir (n : ℕ) (j : Fin (n+4)) : ‖armDir n j‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem armDir_injective (n : ℕ) : Function.Injective (armDir n) := by
  intro i j h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hi : (i.val : ℝ) < (n : ℝ) + 4 := by exact_mod_cast i.isLt
  have hj : (j.val : ℝ) < (n : ℝ) + 4 := by exact_mod_cast j.isLt
  have hN : 0 < (n : ℝ) + 4 := by positivity
  have hreal := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, mul_one, mul_zero,
    zero_mul, add_zero, zero_add] at hreal
  have hre : (2 * (↑Real.pi : ℂ)).re = 2 * Real.pi := by simp [Complex.mul_re]
  rw [hre] at hreal
  have hdiff : (i.val : ℝ) - j.val = (k : ℝ) * (n+4 : ℝ) := by
    field_simp [ne_of_gt hN] at hreal
    linear_combination hreal
  have hk₀ : (-1 : ℤ) < k := by
    by_contra! hh
    have hkc : (k : ℝ) ≤ -1 := by exact_mod_cast hh
    have hb := mul_le_mul_of_nonneg_right hkc hN.le
    linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have hk₁ : k < 1 := by
    by_contra! hh
    have hkc : (1 : ℝ) ≤ k := by exact_mod_cast hh
    have hb := mul_le_mul_of_nonneg_right hkc hN.le
    linarith [Nat.cast_nonneg (α := ℝ) j.val]
  have hz : k = 0 := by omega
  apply Fin.ext
  simpa [hz, sub_eq_zero] using hdiff

private def onArm (n : ℕ) (j : Fin (n+4)) (r : Icc (0 : ℝ) 1) : StarSpace n :=
  ⟨ray n j r, j, r, r.property, rfl⟩

private def vertex (n : ℕ) : StarSpace n :=
  onArm n 0 ⟨0, by norm_num⟩

private theorem onArm_zero (n : ℕ) (j : Fin (n+4)) :
    onArm n j ⟨0, by norm_num⟩ = vertex n := by
  apply Subtype.ext
  simp [onArm, vertex, ray]

private theorem norm_onArm (n : ℕ) (j : Fin (n+4)) (r : Icc (0 : ℝ) 1) :
    ‖(onArm n j r).val‖ = r.val := by
  change ‖(r.val : ℂ) * armDir n j‖ = r.val
  rw [norm_mul, norm_armDir, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg r.property.1]

private theorem onArm_eq {n : ℕ} {i j : Fin (n+4)} {r s : Icc (0 : ℝ) 1}
    (hr : r.val ≠ 0) (h : onArm n i r = onArm n j s) : i = j ∧ r = s := by
  have hrs : r = s := Subtype.ext (by
    have hn := congrArg (fun x : StarSpace n => ‖x.val‖) h
    simpa only [norm_onArm] using hn)
  subst s
  refine ⟨armDir_injective n (mul_left_cancel₀ ?_ (congrArg Subtype.val h)), rfl⟩
  exact_mod_cast hr

private theorem onArm_ne_vertex {n : ℕ} {j : Fin (n+4)} {r : Icc (0 : ℝ) 1}
    (hr : r.val ≠ 0) : onArm n j r ≠ vertex n := by
  intro h
  have hn := congrArg (fun x : StarSpace n => ‖x.val‖) h
  exact hr (by simpa only [vertex, norm_onArm] using hn)

private theorem continuous_onArm (n : ℕ) (j : Fin (n+4)) : Continuous (onArm n j) :=
  ((Complex.continuous_ofReal.comp continuous_subtype_val).mul
    continuous_const).subtype_mk _

private theorem exists_onArm {n : ℕ} (z : StarSpace n) : ∃ j r, onArm n j r = z := by
  obtain ⟨j, r, hr, hz⟩ := z.property
  exact ⟨j, ⟨r, hr⟩, Subtype.ext hz.symm⟩

private theorem connected_arms (n : ℕ) : IsConnected (univ : Set (StarSpace n)) := by
  have h : (⋃ j, range (onArm n j)) = (univ : Set (StarSpace n)) := by
    rw [iUnion_eq_univ_iff]
    intro z
    obtain ⟨j, r, hr⟩ := exists_onArm z
    exact ⟨j, r, hr⟩
  rw [← h]
  refine ⟨⟨vertex n, mem_iUnion.mpr ⟨0, _, onArm_zero n 0⟩⟩,
    isPreconnected_iUnion ⟨vertex n, mem_iInter.mpr (fun j => ⟨_, onArm_zero n j⟩)⟩ ?_⟩
  · intro j
    let : ConnectedSpace (Icc (0 : ℝ) 1) :=
      isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num))
    exact (isConnected_range (continuous_onArm n j)).isPreconnected

private abbrev Punctured {n : ℕ} (z : StarSpace n) := ↥({z}ᶜ : Set (StarSpace n))

private theorem arm_preconnected {n : ℕ} {z : StarSpace n} {j : Fin (n+4)}
    {U : Set (Icc (0 : ℝ) 1)} (hU : IsPreconnected U)
    (h : ∀ r ∈ U, onArm n j r ≠ z) :
    IsPreconnected (Subtype.val ⁻¹' (onArm n j '' U) : Set (Punctured z)) := by
  have hsub : onArm n j '' U ⊆ ({z}ᶜ : Set (StarSpace n)) := by
    rintro _ ⟨r, hr, rfl⟩
    exact h r hr
  exact (Topology.IsInducing.subtypeVal.isPreconnected_image.mp (by
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hsub]
    exact hU.image _ (continuous_onArm n j).continuousOn))

private theorem preconnected_radius {U : Set ℝ} (hU : IsPreconnected U) :
    IsPreconnected (Subtype.val ⁻¹' U : Set (Icc (0 : ℝ) 1)) := by
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  rw [Subtype.image_preimage_coe]
  exact ((isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).ordConnected.inter
    hU.ordConnected).isPreconnected

private def puncturedArm (n : ℕ) (j : Fin (n+4)) : Set (Punctured (vertex n)) :=
  Subtype.val ⁻¹' range (onArm n j)

private theorem puncturedArm_preconn (n : ℕ) (j : Fin (n+4)) :
    IsPreconnected (puncturedArm n j) := by
  have he : puncturedArm n j =
      Subtype.val ⁻¹' (onArm n j '' (Subtype.val ⁻¹' Ioi (0 : ℝ))) := by
    ext z
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r, lt_of_le_of_ne r.property.1 ?_, hr⟩
      intro h
      have hz : r = ⟨0, by norm_num⟩ := Subtype.ext h.symm
      exact z.property (hr.symm.trans (hz ▸ onArm_zero n j))
    · rintro ⟨r, _, hr⟩
      exact ⟨r, hr⟩
  rw [he]
  exact arm_preconnected (preconnected_radius isPreconnected_Ioi)
    (fun _ hr => onArm_ne_vertex (ne_of_gt hr))

private theorem puncturedArm_disjoint (n : ℕ) :
    Pairwise fun i j : Fin (n+4) => Disjoint (puncturedArm n i) (puncturedArm n j) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro z ⟨r, hr⟩ ⟨s, hs⟩
  have hn : r.val ≠ 0 := by
    intro h
    have hz : r = ⟨0, by norm_num⟩ := Subtype.ext h
    exact z.property (hr.symm.trans (hz ▸ onArm_zero n i))
  exact hij (onArm_eq hn (hr.trans hs.symm)).1

private theorem puncturedArm_cover (n : ℕ) : ⋃ j, puncturedArm n j = univ := by
  rw [iUnion_eq_univ_iff]
  intro z
  obtain ⟨j, r, hr⟩ := exists_onArm z.val
  exact ⟨j, r, hr⟩

private theorem puncturedArm_clopen (n : ℕ) (j : Fin (n+4)) :
    IsClopen (puncturedArm n j) := by
  let : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hclosed (i : Fin (n+4)) : IsClosed (puncturedArm n i) :=
    (isCompact_range (continuous_onArm n i)).isClosed.preimage continuous_subtype_val
  refine ⟨hclosed j, ?_⟩
  have he : (puncturedArm n j)ᶜ = ⋃ i : {i : Fin (n+4) // i ≠ j}, puncturedArm n i.val := by
    ext z
    simp only [mem_compl_iff, mem_iUnion]
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp (puncturedArm_cover n) z
      exact ⟨⟨i, fun h => hz (h ▸ hi)⟩, hi⟩
    · rintro ⟨i, hi⟩ hj
      exact Set.disjoint_left.mp (puncturedArm_disjoint n i.property) hi hj
  rw [← isClosed_compl_iff, he]
  exact isClosed_iUnion_of_finite (fun i => hclosed i.val)

private def centerComponents (n : ℕ) : ConnectedComponents (Punctured (vertex n)) ≃ Fin (n+4) :=
  ConnectedComponents.equivOfIsClopenOfIsConnected (puncturedArm_clopen n)
    (puncturedArm_disjoint n) (puncturedArm_cover n) fun j =>
      ⟨⟨⟨onArm n j ⟨1, by norm_num⟩, onArm_ne_vertex (by norm_num)⟩, ⟨_, rfl⟩⟩,
        puncturedArm_preconn n j⟩

private theorem card_components_le {X : Type} [TopologicalSpace X] {k : ℕ} (U : Fin k → Set X)
    (hc : ⋃ j, U j = univ) (hU : ∀ j, IsPreconnected (U j)) :
    Nat.card (ConnectedComponents X) ≤ k := by
  classical
  have h (q : ConnectedComponents X) : ∃ j, ∃ x ∈ U j, ConnectedComponents.mk x = q := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp hc x
    exact ⟨j, x, hj, rfl⟩
  choose tag point hp hq using h
  have hinj : Function.Injective tag := by
    intro q r he
    have hr : point r ∈ U (tag q) := he ▸ hp r
    have hmem : point q ∈ connectedComponent (point r) :=
      (hU (tag q)).subset_connectedComponent hr (hp q)
    exact (hq q).symm.trans ((ConnectedComponents.coe_eq_coe'.mpr hmem).trans (hq r))
  simpa using Nat.card_le_card_of_injective tag hinj

private theorem offCenterComponents {n : ℕ} {z : StarSpace n} (hz : z ≠ vertex n) :
    Nat.card (ConnectedComponents (Punctured z)) ≤ 2 := by
  obtain ⟨j, r, rfl⟩ := exists_onArm z
  have hr : r.val ≠ 0 := by
    intro h
    have he : r = ⟨0, by norm_num⟩ := Subtype.ext h
    exact hz (he ▸ onArm_zero n j)
  let P := Punctured (onArm n j r)
  let lower (i : Fin (n+4)) : Set (Icc (0 : ℝ) 1) :=
    if i = j then Subtype.val ⁻¹' Iio r.val else univ
  let L (i : Fin (n+4)) : Set P := Subtype.val ⁻¹' (onArm n i '' lower i)
  let R : Set P := Subtype.val ⁻¹' (onArm n j '' (Subtype.val ⁻¹' Ioi r.val))
  have hL (i : Fin (n+4)) : IsPreconnected (L i) := by
    apply arm_preconnected
    · by_cases h : i = j
      · simpa [lower, h] using preconnected_radius (isPreconnected_Iio (a := r.val))
      · simpa [lower, h] using preconnected_radius (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
    · intro s hs he
      by_cases h : i = j
      · have hlt : s.val < r.val := by simpa [lower, h] using hs
        have hsr := congrArg (fun x : StarSpace n => ‖x.val‖) he
        exact (ne_of_lt hlt) (by simpa only [norm_onArm] using hsr)
      · exact h (onArm_eq hr he.symm).1.symm
  have hR : IsPreconnected R := by
    apply arm_preconnected (preconnected_radius isPreconnected_Ioi)
    intro s hs he
    have hsr := congrArg (fun x : StarSpace n => ‖x.val‖) he
    exact (ne_of_gt hs) (by simpa only [norm_onArm] using hsr)
  let U : Fin 2 → Set P := fun i => if i = 0 then ⋃ j, L j else R
  have hU (i : Fin 2) : IsPreconnected (U i) := by
    by_cases hi : i = 0
    · simp only [U, hi, ite_true]
      refine isPreconnected_iUnion ⟨⟨vertex n, Ne.symm hz⟩, mem_iInter.mpr ?_⟩ hL
      intro i
      have hrpos : 0 < r.val := lt_of_le_of_ne r.property.1 (Ne.symm hr)
      refine ⟨⟨0, by norm_num⟩, ?_, onArm_zero n i⟩
      unfold lower
      split
      · exact hrpos
      · exact mem_univ _
    · simpa [U, hi] using hR
  refine card_components_le U (iUnion_eq_univ_iff.mpr ?_) hU
  intro w
  obtain ⟨i, s, h⟩ := exists_onArm w.val
  by_cases hi : i = j
  · subst i
    have hs : s.val ≠ r.val := fun he => w.property (h.symm.trans (congrArg (onArm n j) (Subtype.ext he)))
    rcases lt_or_gt_of_ne hs with hl | hg
    · refine ⟨0, ?_⟩
      exact mem_iUnion.mpr ⟨j, s, by simpa [lower] using hl, h⟩
    · refine ⟨1, ?_⟩
      exact ⟨s, hg, h⟩
  · refine ⟨0, ?_⟩
    exact mem_iUnion.mpr ⟨i, s, by simp [lower, hi], h⟩

private def mapComponents {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) : ConnectedComponents X → ConnectedComponents Y :=
  Quotient.map f fun {_ _} h =>
    ConnectedComponents.coe_eq_coe.mp (ConnectedComponents.coe_eq_coe'.mpr
      (hf.mapsTo_connectedComponent _ (connectedComponent_eq_iff_mem.mp h)))

private def equivComponents {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : ConnectedComponents X ≃ ConnectedComponents Y where
  toFun := mapComponents e e.continuous
  invFun := mapComponents e.symm e.symm.continuous
  left_inv q := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    change ConnectedComponents.mk (e.symm (e x)) = _
    rw [e.symm_apply_apply]
  right_inv q := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    change ConnectedComponents.mk (e (e.symm x)) = _
    rw [e.apply_symm_apply]

private def puncturedHomeomorph {n m : ℕ} (e : StarSpace n ≃ₜ StarSpace m)
    (x : StarSpace n) : Punctured x ≃ₜ Punctured (e x) :=
  (e.image {x}ᶜ).trans (Homeomorph.setCongr (by rw [Set.image_compl_eq e.bijective, Set.image_singleton]))

theorem distinct_stars {n m : ℕ} (h : Nonempty (StarSpace n ≃ₜ StarSpace m)) : n = m := by
  obtain ⟨e⟩ := h
  have hc := Nat.card_congr (centerComponents n)
  rw [Nat.card_fin] at hc
  have he : e (vertex n) = vertex m := by
    by_contra hne
    have hsmall := offCenterComponents hne
    rw [← Nat.card_congr (equivComponents (puncturedHomeomorph e (vertex n))), hc] at hsmall
    omega
  have hpunct := puncturedHomeomorph e (vertex n)
  rw [he] at hpunct
  have hn := Nat.card_congr ((centerComponents n).symm.trans
    ((equivComponents hpunct).trans (centerComponents m)))
  simp only [Nat.card_fin] at hn
  omega

private def includeStar (n : ℕ) (z : StarSpace n) : CompactStars := ↑(Sigma.mk n z)

private theorem includeStar_openEmbedding (n : ℕ) : Topology.IsOpenEmbedding (includeStar n) :=
  OnePoint.isOpenEmbedding_coe.comp Topology.IsOpenEmbedding.sigmaMk

private theorem includeStar_clopen (n : ℕ) : IsClopen (range (includeStar n)) := by
  refine ⟨?_, (includeStar_openEmbedding n).isOpen_range⟩
  change IsClosed (range ((fun x : Σ n, StarSpace n => (x : CompactStars)) ∘ Sigma.mk n))
  rw [range_comp, OnePoint.isClosed_image_coe]
  refine ⟨isClosed_range_sigmaMk, ?_⟩
  suffices hs : IsCompact (starSet n) by
    let := isCompact_iff_compactSpace.mp hs
    exact isCompact_range continuous_sigmaMk
  have he : starSet n = ⋃ j : Fin (n+4), ray n j '' Icc (0 : ℝ) 1 := by
    ext z
    simp only [starSet, mem_ofPred_eq, mem_iUnion, mem_image, eq_comm]
  rw [he]
  exact isCompact_iUnion (fun j =>
    isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const))

private theorem includeStar_connected (n : ℕ) : IsConnected (range (includeStar n)) := by
  rw [← Set.image_univ]
  exact (connected_arms n).image _ (includeStar_openEmbedding n).continuous.continuousOn

private theorem star_maps_into (h : CompactStars ≃ₜ CompactStars) (n m : ℕ)
    {z : CompactStars} (hz : z ∈ range (includeStar n))
    (hh : h z ∈ range (includeStar m)) :
    h '' range (includeStar n) ⊆ range (includeStar m) :=
  ((includeStar_connected n).image h h.continuous.continuousOn).2.subset_isClopen
    (includeStar_clopen m) ⟨h z, mem_image_of_mem _ hz, hh⟩

theorem component_preserved (h : CompactStars ≃ₜ CompactStars) (n : ℕ) :
    let component := Set.range (fun z : StarSpace n => (↑(Sigma.mk n z) : CompactStars))
    h '' component = component := by
  change h '' range (includeStar n) = range (includeStar n)
  let p := includeStar n (vertex n)
  have hp : p ∈ range (includeStar n) := mem_range_self _
  have hpoint : ∃ m, h p ∈ range (includeStar m) := by
    cases h₀ : h p using OnePoint.rec with
    | infty =>
      let w := onArm n 0 ⟨1, by norm_num⟩
      have hneq : includeStar n w ≠ p := fun he =>
        onArm_ne_vertex (by norm_num : (1 : ℝ) ≠ 0)
          ((includeStar_openEmbedding n).injective he)
      cases hw : h (includeStar n w) using OnePoint.rec with
      | infty => exact (hneq (h.injective (hw.trans h₀.symm))).elim
      | coe y =>
        have h' := star_maps_into h n y.1 (mem_range_self w) (by
          rw [hw]
          exact ⟨y.2, rfl⟩)
        have hh := h' (mem_image_of_mem h hp)
        rw [h₀] at hh
        obtain ⟨a, ha⟩ := hh
        exact (OnePoint.coe_ne_infty (Sigma.mk y.1 a) ha).elim
    | coe y =>
      exact ⟨y.1, ⟨y.2, rfl⟩⟩
  obtain ⟨m, hm⟩ := hpoint
  have hforward := star_maps_into h n m hp hm
  have hback := star_maps_into h.symm m n hm (by simpa only [h.symm_apply_apply] using hp)
  have he : h '' range (includeStar n) = range (includeStar m) := by
    refine hforward.antisymm fun x hx => ⟨h.symm x, ?_, h.apply_symm_apply x⟩
    exact hback (mem_image_of_mem h.symm hx)
  let e := (includeStar_openEmbedding n).toIsEmbedding.toHomeomorph.trans
    ((h.image (range (includeStar n))).trans ((Homeomorph.setCongr he).trans
      (includeStar_openEmbedding m).toIsEmbedding.toHomeomorph.symm))
  obtain rfl := distinct_stars ⟨e⟩
  exact he

end CloseCStarAlgebras
