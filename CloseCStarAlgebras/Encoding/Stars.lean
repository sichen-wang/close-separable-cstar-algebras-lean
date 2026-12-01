module

public import CloseCStarAlgebras.Algebras.Perturbation
public import CloseCStarAlgebras.Simple.Limit
public import CloseCStarAlgebras.Encoding.Spaces
import CloseCStarAlgebras.Encoding.Topology
import CloseCStarAlgebras.Basic.Lemmas

/-! # The algebras D_α

Bit sequences, the encoded algebras over star graphs, and Lemma 5.2: the algebra recovers its bit
sequence, and sequences agreeing on a prefix give close algebras. Also the countable witness index
and `ContinuumNeighbours`.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

abbrev Bits := ℕ → Bool
def Ustar := A ⊗ₛ ((splitCompacts A) ⊗ₛ (cstarGen (compactOps ℕ).set))
def encodingAmbient := starSum (fun _ => Ustar)
def parameter (n : ℕ) : ℝ := (2:ℝ)⁻¹^(n+4)
def encoded (α : Bits) := starSum (fun n => F (if α n then parameter n else 0))
section

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1000000

local instance (i : Type) : CStarAlgebra C(CompactStars, B i) := inferInstance


open Set Filter
open scoped ENNReal Topology

private abbrev AllSites := Σ n, Sites n

private def onStar (n : ℕ) (x : StarSpace n) : CompactStars := ↑(Sigma.mk n x)

private def atSite (x : AllSites) : CompactStars := onStar x.1 x.2.val

private theorem onStar_embedding (n : ℕ) : Topology.IsOpenEmbedding (onStar n) :=
  OnePoint.isOpenEmbedding_coe.comp Topology.IsOpenEmbedding.sigmaMk

private theorem compact_star (n : ℕ) : CompactSpace (StarSpace n) := by
  apply isCompact_iff_compactSpace.mp
  have h : starSet n = ⋃ j : Fin (n+4), ray n j '' Icc (0 : ℝ) 1 := by
    ext z
    simp only [starSet, mem_ofPred_eq, mem_iUnion, mem_image, eq_comm]
  rw [h]
  exact isCompact_iUnion fun j =>
    isCompact_Icc.image (Complex.continuous_ofReal.mul continuous_const)

private theorem onStar_clopen (n : ℕ) : IsClopen (range (onStar n)) := by
  let := compact_star n
  refine ⟨?_, (onStar_embedding n).isOpen_range⟩
  change IsClosed (range ((fun x : Σ n, StarSpace n => (x : CompactStars)) ∘ Sigma.mk n))
  rw [range_comp, OnePoint.isClosed_image_coe]
  exact ⟨isClosed_range_sigmaMk, isCompact_range continuous_sigmaMk⟩

private theorem outside_compact_stars {K : Set (Σ n, StarSpace n)} (h : IsCompact K) :
    (Sigma.fst '' K : Set ℕ).Finite := by
  have hf : Continuous (Sigma.fst : (Σ n, StarSpace n) → ℕ) :=
    continuous_sigma_iff.mpr (fun _ => continuous_const)
  exact (h.image hf).finite_of_discrete

private theorem siteDense : DenseRange atSite := by
  have hc : NoncompactSpace (Σ n, StarSpace n) := by
    constructor
    intro h
    have hf := outside_compact_stars h
    have hs : Sigma.fst '' (univ : Set (Σ n, StarSpace n)) = (univ : Set ℕ) := by
      ext n
      simp only [mem_univ, iff_true]
      exact ⟨⟨n, sample n (0, ⟨0, by norm_num⟩)⟩, trivial, rfl⟩
    exact Set.infinite_univ (hs ▸ hf)
  let := hc
  have hsub : range (fun x : Σ n, StarSpace n => (x : CompactStars)) ⊆ closure (range atSite) := by
    rintro _ ⟨⟨n, x⟩, rfl⟩
    have h := mem_closure_image ((onStar_embedding n).continuous.continuousAt (x := x))
      (sample_dense n x)
    refine closure_mono ?_ h
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨⟨n, sample n p, Set.mem_range_self p⟩, rfl⟩
  intro x
  exact closure_minimal hsub isClosed_closure (OnePoint.denseRange_coe x)

private theorem section_op_ext {α : Type*} {T S : B α}
    (h : ∀ i j, T (delta i) j = S (delta i) j) : T = S := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  intro i
  ext1
  change T (delta i) = S (delta i)
  exact lp.ext (funext (h i))

private theorem sectionDiag_bound {ι : Type} (f : C(CompactStars, B ι)) :
    UniformBound (fun j => f (atSite j)) :=
  ⟨‖f‖, fun j => ContinuousMap.norm_coe_le_norm f (atSite j)⟩

private def sectionDiagOp {ι : Type} (f : C(CompactStars, B ι)) : B (EncIndex ι) :=
  blockDiag (fun j => f (atSite j)) (sectionDiag_bound f)

open Classical in
private theorem sectionDiagOp_coeff {ι : Type} (f : C(CompactStars, B ι))
    (i j : AllSites) (k l : ι) :
    sectionDiagOp f (delta (i,k)) (j,l) =
      @ite ℂ (i = j) (Classical.propDecidable _) (f (atSite i) (delta k) l) 0 :=
  blockDiag_coeff (fun j => f (atSite j)) (sectionDiag_bound f) i j k l

private def sectionDiag {ι : Type} :
    C(CompactStars, B ι) →⋆ₐ[ℂ] B (EncIndex ι) := by
  classical
  let h := sectionDiag_bound (ι := ι)
  let D := sectionDiagOp (ι := ι)
  have coeff (f : C(CompactStars, B ι)) (i j : AllSites) (k l : ι) :
      D f (delta (i,k)) (j,l) = if i = j then f (atSite i) (delta k) l else 0 := by
    have hc := sectionDiagOp_coeff f i j k l
    change sectionDiagOp f (delta (i,k)) (j,l) = _
    by_cases hij : i = j <;> simpa [hij] using hc
  have one_coeff (i j : AllSites) (k l : ι) :
      delta (i,k) (j,l) = if i = j then delta k l else 0 := by
    by_cases hij : i = j
    · subst j
      by_cases hkl : k = l
      · subst l
        simp [delta]
      · simp [delta, Ne.symm hkl, Prod.mk.injEq]
    · simp [delta, hij, Ne.symm hij, Prod.mk.injEq]
  refine { toFun := D
           map_one' := ?_
           map_mul' := ?_
           map_zero' := ?_
           map_add' := ?_
           commutes' := ?_
           map_star' := ?_ }
  · apply section_op_ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    change D 1 (delta (i,k)) (j,l) = delta (i,k) (j,l)
    rw [coeff]
    exact (one_coeff i j k l).symm
  · intro f g
    exact (blockDiag_mul _ _ (h f) (h g) (h (f * g))).symm
  · apply section_op_ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    rw [coeff]
    split <;> rfl
  · intro f g
    apply section_op_ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    change D (f + g) (delta (i,k)) (j,l) = D f (delta (i,k)) (j,l) + D g (delta (i,k)) (j,l)
    rw [coeff, coeff, coeff]
    split <;> simp
  · intro z
    apply section_op_ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    rw [coeff, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change (if i = j then z * delta k l else 0) = z * delta (i,k) (j,l)
    rw [one_coeff]
    split <;> simp
  · intro f
    exact (blockDiag_star _ (h f) (h (star f))).symm

private theorem sectionDiag_injective {ι : Type} :
    Function.Injective (sectionDiag (ι := ι)) := by
  classical
  intro f g he
  apply ContinuousMap.ext
  have hsite (j : AllSites) : f (atSite j) = g (atSite j) := by
    apply section_op_ext
    intro k l
    have hc := congrArg (fun T : B (EncIndex ι) => T (delta (j,k)) (j,l)) he
    change sectionDiagOp f (delta (j,k)) (j,l) = sectionDiagOp g (delta (j,k)) (j,l) at hc
    simpa only [sectionDiagOp_coeff, ite_true] using hc
  have hs : closure (range atSite) ⊆ {x | f x = g x} :=
    closure_minimal (by rintro _ ⟨j, rfl⟩; exact hsite j) (isClosed_eq f.continuous g.continuous)
  exact fun x => hs (siteDense x)

private def sectionEval {ι : Type} (x : CompactStars) : C(CompactStars, B ι) →⋆ₐ[ℂ] B ι where
  toFun f := f x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

private theorem sectionEval_apply {ι : Type} (x : CompactStars) (f : C(CompactStars, B ι)) :
    sectionEval x f = f x := rfl

private def sectionFunctions {ι : Type} (D : ℕ → Alg ι) : StarSubalgebra ℂ C(CompactStars, B ι) :=
  (⊥ : StarSubalgebra ℂ (B ι)).comap (sectionEval OnePoint.infty) ⊓
    ⨅ (n : ℕ) (x : StarSpace n), (D n).alg.comap (sectionEval (onStar n x))

private theorem sectionFunctions_mem {ι : Type} {D : ℕ → Alg ι} {f : C(CompactStars, B ι)} :
    f ∈ sectionFunctions D ↔ f OnePoint.infty ∈ range (algebraMap ℂ (B ι)) ∧
      ∀ n (x : StarSpace n), f (onStar n x) ∈ (D n).set := by
  simp only [sectionFunctions, StarSubalgebra.mem_inf, StarSubalgebra.mem_comap,
    StarSubalgebra.mem_iInf, StarSubalgebra.mem_bot, sectionEval_apply]
  rfl

private theorem sectionFunctions_closed {ι : Type} [Nonempty ι] (D : ℕ → Alg ι) :
    IsClosed (sectionFunctions D : Set C(CompactStars, B ι)) := by
  have hι : Nontrivial (L2 ι) := by
    let i : ι := Classical.choice inferInstance
    refine ⟨⟨delta i, 0, fun h => ?_⟩⟩
    have hi := congrArg (fun x : L2 ι => x i) h
    classical
    simp [delta] at hi
  have hscalar : IsClosed (range (algebraMap ℂ (B ι))) :=
    (algebraMap_isometry ℂ (B ι)).isClosedEmbedding.isClosed_range
  have hclosed (n : ℕ) : IsClosed {f : C(CompactStars, B ι) |
      ∀ x : StarSpace n, f (onStar n x) ∈ (D n).set} := by
    have he : {f : C(CompactStars, B ι) | ∀ x : StarSpace n, f (onStar n x) ∈ (D n).set} =
        ⋂ x : StarSpace n, sectionEval (onStar n x) ⁻¹' (D n).set := by
      ext f
      simp [sectionEval_apply]
    rw [he]
    exact isClosed_iInter fun x =>
      (D n).closed.preimage (continuous_eval_const (onStar n x))
  have he : (sectionFunctions D : Set C(CompactStars, B ι)) =
      sectionEval OnePoint.infty ⁻¹' range (algebraMap ℂ (B ι)) ∩
        ⋂ n : ℕ, {f : C(CompactStars, B ι) | ∀ x : StarSpace n, f (onStar n x) ∈ (D n).set} := by
    ext f
    change f ∈ sectionFunctions D ↔ _
    simp only [sectionFunctions_mem, mem_inter_iff, mem_preimage, sectionEval_apply, mem_iInter,
      mem_ofPred_eq]
  rw [he]
  exact (hscalar.preimage (continuous_eval_const OnePoint.infty)).inter (isClosed_iInter hclosed)

private def extendSection {R : Type*} [TopologicalSpace R] [Zero R] {n : ℕ}
    (f : C(StarSpace n, R)) : C(CompactStars, R) := by
  classical
  let e := (onStar_embedding n).toIsEmbedding.toHomeomorph
  let g (x : CompactStars) := if h : x ∈ range (onStar n) then f (e.symm ⟨x, h⟩) else 0
  refine ⟨g, continuous_iff_continuousAt.mpr fun x => ?_⟩
  by_cases hx : x ∈ range (onStar n)
  · refine (onStar_clopen n).2.continuousOn_iff.mp ?_ hx
    rw [continuousOn_iff_continuous_domRestrict]
    refine (f.continuous.comp e.symm.continuous).congr ?_
    intro y
    change f (e.symm y) = (if h : y.val ∈ range (onStar n) then f (e.symm ⟨y.val, h⟩) else 0)
    rw [dite_eq_left y.property]
  · refine (onStar_clopen n).1.isOpen_compl.continuousOn_iff.mp ?_ hx
    apply continuousOn_const.congr
    intro y hy
    exact dite_eq_right hy

private theorem onStar_disjoint {n m : ℕ} (h : n ≠ m) (x : StarSpace n) :
    onStar n x ∉ range (onStar m) := by
  rintro ⟨y, hy⟩
  have hs := OnePoint.coe_injective hy
  exact h (congrArg Sigma.fst hs).symm

private theorem extendSection_at {R : Type*} [TopologicalSpace R] [Zero R] {n : ℕ}
    (f : C(StarSpace n, R)) (x : StarSpace n) : extendSection f (onStar n x) = f x := by
  classical
  change (if h : onStar n x ∈ range (onStar n) then
    f (((onStar_embedding n).toIsEmbedding.toHomeomorph).symm ⟨onStar n x, h⟩) else 0) = _
  rw [dite_eq_left (mem_range_self x)]
  apply congrArg f
  exact ((onStar_embedding n).toIsEmbedding.toHomeomorph).symm_apply_apply x

private theorem extendSection_off {R : Type*} [TopologicalSpace R] [Zero R] {n : ℕ}
    (f : C(StarSpace n, R)) {x : CompactStars} (hx : x ∉ range (onStar n)) :
    extendSection f x = 0 := by
  classical
  exact dite_eq_right hx

private theorem infty_off (n : ℕ) : (OnePoint.infty : CompactStars) ∉ range (onStar n) := by
  rintro ⟨x, hx⟩
  exact OnePoint.coe_ne_infty (Sigma.mk n x) hx

private def inclusionSection {ι : Type} {n : ℕ} {D : Alg ι} (f : C(StarSpace n, D.Elem)) :
    C(StarSpace n, B ι) := ⟨fun x => (f x).val, continuous_subtype_val.comp f.continuous⟩

private theorem sectionDiag_extend {ι : Type} {D : Alg ι} {n : ℕ} (f : C(StarSpace n, D.Elem)) :
    sectionDiag (extendSection (inclusionSection f)) = sectionOp f := by
  classical
  have hval (j : AllSites) : extendSection (inclusionSection f) (atSite j) = sectionBlock f j := by
    obtain ⟨m, j⟩ := j
    by_cases hm : m = n
    · subst m
      simp [atSite, sectionBlock, extendSection_at, inclusionSection]
    · simp [atSite, sectionBlock, hm, extendSection_off _ (onStar_disjoint hm j.val)]
  apply section_op_ext
  rintro ⟨i,k⟩ ⟨j,l⟩
  change sectionDiagOp (extendSection (inclusionSection f)) (delta (i,k)) (j,l) =
    blockDiag _ (section_bounded f) (delta (i,k)) (j,l)
  rw [sectionDiagOp_coeff, blockDiag_coeff, hval]

private theorem extendSection_mem {ι : Type} (D : ℕ → Alg ι) {n : ℕ}
    (f : C(StarSpace n, (D n).Elem)) : extendSection (inclusionSection f) ∈ sectionFunctions D := by
  rw [sectionFunctions_mem, extendSection_off _ (infty_off n)]
  refine ⟨⟨0, map_zero _⟩, fun m x => ?_⟩
  by_cases hm : m = n
  · subst m
    rw [extendSection_at]
    exact (f x).property
  · rw [extendSection_off _ (onStar_disjoint hm x)]
    exact (D m).alg.zero_mem

private theorem sectionFunctions_image {ι : Type} [Nonempty ι] (D : ℕ → Alg ι) :
    (sectionFunctions D).map (sectionDiag (ι := ι)) = (starSum D).alg := by
  classical
  have hclosed : IsClosed ((sectionFunctions D).map (sectionDiag (ι := ι)) : Set (B (EncIndex ι))) := by
    have hiso := NonUnitalStarAlgHom.isometry (sectionDiag (ι := ι)) sectionDiag_injective
    exact hiso.isClosedEmbedding.isClosedMap _ (sectionFunctions_closed D)
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨⟨s, hs⟩, hval⟩ := sectionFunctions_mem.mp hf
    let g := f - s • (1 : C(CompactStars, B ι))
    have hg : g OnePoint.infty = 0 := by
      change f OnePoint.infty - s • (1 : B ι) = 0
      rw [← Algebra.algebraMap_eq_smul_one, hs, sub_self]
    have hgval (n : ℕ) (x : StarSpace n) : g (onStar n x) ∈ (D n).set := by
      change f (onStar n x) - s • (1 : B ι) ∈ (D n).set
      exact (D n).alg.sub_mem (hval n x) ((D n).alg.smul_mem (D n).alg.one_mem s)
    have hsmall (ε : ℝ) (hε : 0 < ε) :
        ∃ E : Finset ℕ, ∀ n ∉ E, ∀ x : StarSpace n, ‖g (onStar n x)‖ < ε := by
      obtain ⟨K, _, hK, hmaps⟩ := OnePoint.continuousAt_infty.mp g.continuous.continuousAt
        (Metric.ball 0 ε) (by rw [hg]; exact Metric.ball_mem_nhds _ hε)
      let E := (outside_compact_stars hK).toFinset
      refine ⟨E, fun n hn x => ?_⟩
      have hnK : Sigma.mk n x ∈ Kᶜ := by
        intro hx
        exact hn ((Set.Finite.mem_toFinset _).mpr ⟨_, hx, rfl⟩)
      simpa only [Function.comp_apply, Metric.mem_ball, dist_zero_right, onStar] using hmaps hnK
    let sec (n : ℕ) : C(StarSpace n, (D n).Elem) :=
      ⟨fun x => ⟨g (onStar n x), hgval n x⟩,
        (g.continuous.comp (onStar_embedding n).continuous).subtype_mk _⟩
    have hgen (n : ℕ) : sectionDiag (extendSection (inclusionSection (sec n))) ∈ (starSum D).set := by
      rw [sectionDiag_extend]
      exact subset_closure (StarAlgebra.subset_adjoin ℂ _ ⟨n, sec n, rfl⟩)
    have hgmem : sectionDiag g ∈ (starSum D).set := by
      have hclosedD : IsClosed (starSum D).set := (starSum D).closed
      apply hclosedD.closure_subset_iff.mpr Subset.rfl
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨E, hE⟩ := hsmall (ε/2) (by positivity)
      let u := ∑ n ∈ E, extendSection (inclusionSection (sec n))
      refine ⟨sectionDiag u, ?_, ?_⟩
      · change sectionDiag (∑ n ∈ E, extendSection (inclusionSection (sec n))) ∈ _
        rw [map_sum]
        exact (starSum D).alg.sum_mem fun n _ => hgen n
      · rw [dist_eq_norm, ← map_sub]
        rw [NonUnitalStarAlgHom.norm_map _ sectionDiag_injective]
        refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity : 0 ≤ ε/2)).mpr ?_)
          (by linarith)
        intro x
        cases x using OnePoint.rec with
        | infty =>
          have hu : u OnePoint.infty = 0 := by
            simp [u, ContinuousMap.sum_apply, extendSection_off _ (infty_off _)]
          change ‖g OnePoint.infty - u OnePoint.infty‖ ≤ ε/2
          rw [hg, hu, sub_zero, norm_zero]
          positivity
        | coe x =>
          obtain ⟨n, x⟩ := x
          change ‖g (onStar n x) - u (onStar n x)‖ ≤ ε/2
          have hu : u (onStar n x) = if n ∈ E then g (onStar n x) else 0 := by
            simp only [u, ContinuousMap.sum_apply]
            by_cases hn : n ∈ E
            · rw [ite_eq_left hn, Finset.sum_eq_single_of_mem n hn]
              · simp [extendSection_at, inclusionSection, sec]
              · intro j _ hj
                exact extendSection_off _ (onStar_disjoint (Ne.symm hj) x)
            · rw [ite_eq_right hn]
              exact Finset.sum_eq_zero fun j hj =>
                extendSection_off _ (onStar_disjoint (fun he => hn (by simpa only [he] using hj)) x)
          by_cases hn : n ∈ E
          · rw [hu, ite_eq_left hn, sub_self, norm_zero]
            positivity
          · rw [hu, ite_eq_right hn, sub_zero]
            exact (hE n hn x).le
    have hfadd : f = g + s • (1 : C(CompactStars, B ι)) := (sub_add_cancel f _).symm
    change sectionDiag f ∈ (starSum D).set
    rw [hfadd, map_add (sectionDiag (ι := ι)), map_smul (sectionDiag (ι := ι)), map_one]
    exact (starSum D).alg.add_mem hgmem ((starSum D).alg.smul_mem (starSum D).alg.one_mem s)
  · apply StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le _) hclosed
    rintro _ ⟨n, f, rfl⟩
    exact ⟨extendSection (inclusionSection f), extendSection_mem D f, sectionDiag_extend f⟩

set_option maxHeartbeats 900000 in
private def starSum_sections {ι : Type} [Nonempty ι] (D : ℕ → Alg ι) :
    (sectionFunctions D : Type) ≃⋆ₐ[ℂ] (starSum D).Elem := by
  let a : (sectionFunctions D : Type) →⋆ₐ[ℂ] B (EncIndex ι) :=
    (sectionDiag (ι := ι)).comp (sectionFunctions D).subtype
  have ha (x : (sectionFunctions D : Type)) :
      a x ∈ (sectionFunctions D).map (sectionDiag (ι := ι)) :=
    ⟨x.val, x.property, rfl⟩
  let f : (sectionFunctions D : Type) →⋆ₐ[ℂ] (starSum D).Elem :=
    a.codRestrict (starSum D).alg (fun x => sectionFunctions_image D ▸ ha x)
  refine StarAlgEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (sectionDiag_injective (congrArg Subtype.val h))
  · intro y
    have hyv : y.val ∈ (sectionFunctions D).map (sectionDiag (ι := ι)) :=
      (sectionFunctions_image D).symm ▸ y.property
    obtain ⟨x, hx, hxy⟩ := hyv
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def oneColumn : E ≃ₗᵢ[ℂ] Col 1 E where
  toFun x := WithLp.toLp 2 (fun _ : Fin 1 => x)
  invFun v := v 0
  left_inv x := rfl
  right_inv v := by
    ext i
    rw [show i = 0 from Subsingleton.elim _ _]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    exact Real.sqrt_sq (norm_nonneg x)

private def oneAmp : Op E ≃L[ℂ] Op (Col 1 E) :=
  ContinuousLinearEquiv.arrowCongr
    (oneColumn : E ≃ₗᵢ[ℂ] Col 1 E).toContinuousLinearEquiv
    (oneColumn : E ≃ₗᵢ[ℂ] Col 1 E).toContinuousLinearEquiv

private theorem oneAmp_norm (x : Op E) : ‖(oneAmp (E := E)) x‖ = ‖x‖ := by
  change ‖(↑(oneColumn : E ≃ₗᵢ[ℂ] Col 1 E) : E →L[ℂ] Col 1 E).comp
    (x.comp (↑(oneColumn : E ≃ₗᵢ[ℂ] Col 1 E).symm : Col 1 E →L[ℂ] E))‖ = ‖x‖
  rw [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

private theorem amp_one (x : Matrix (Fin 1) (Fin 1) (Op E)) :
    amp 1 x = (oneAmp (E := E)) (x 0 0) := by
  ext v i
  have : i = 0 := Subsingleton.elim _ _
  subst i
  change (amp 1 x v) 0 = x 0 0 (v 0)
  exact ((exists_amp 1 x).choose_spec v 0).trans (Fin.sum_univ_one _)

end

private theorem section_amp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (n : ℕ) (M : Matrix (Fin n) (Fin n) (Op E)) (v : Col n E) (i : Fin n) :
    (amp n M v) i = ∑ j, M i j (v j) :=
  (exists_amp n M).choose_spec v i

private def sectionAmpHom (ι : Type*) (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) (B ι) →⋆ₙₐ[ℂ] Op (Col n (L2 ι)) where
  toFun M := amp n (CStarMatrix.ofMatrix.symm M)
  map_zero' := by
    ext1 v
    apply PiLp.ext
    intro i
    simp [section_amp_apply]
  map_add' M N := by
    ext1 v
    apply PiLp.ext
    intro i
    simp [section_amp_apply, CStarMatrix.add_apply, Finset.sum_add_distrib]
  map_smul' z M := by
    ext1 v
    apply PiLp.ext
    intro i
    simp [section_amp_apply, CStarMatrix.smul_apply, Finset.smul_sum]
  map_mul' M N := by
    ext1 v
    apply PiLp.ext
    intro i
    simp only [mul_apply_eq_comp, section_amp_apply,
      CStarMatrix.ofMatrix_symm_apply, CStarMatrix.mul_apply, sum_apply, map_sum]
    exact Finset.sum_comm
  map_star' M := by
    apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
    intro x y
    simp only [PiLp.inner_apply, section_amp_apply, CStarMatrix.ofMatrix_symm_apply,
      CStarMatrix.star_apply, sum_inner, inner_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact ContinuousLinearMap.adjoint_inner_left (M i j) (y j) (x i)

private theorem sectionAmpHom_injective (ι : Type*) (n : ℕ) :
    Function.Injective (sectionAmpHom ι n) := by
  intro M N h
  apply CStarMatrix.ext
  intro i j
  apply ContinuousLinearMap.ext
  intro v
  have hv := congrArg (fun T : Op (Col n (L2 ι)) => (T (PiLp.single 2 j v)) i) h
  change (amp n (CStarMatrix.ofMatrix.symm M) (PiLp.single 2 j v)) i =
    (amp n (CStarMatrix.ofMatrix.symm N) (PiLp.single 2 j v)) i at hv
  rw [section_amp_apply, section_amp_apply] at hv
  classical
  have hsingle (Q : CStarMatrix (Fin n) (Fin n) (B ι)) :
      (∑ k, Q i k ((show Col n (L2 ι) from PiLp.single 2 j v) k)) = Q i j v := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  exact (hsingle M).symm.trans (hv.trans (hsingle N))

private def pointwiseMatrix {ι : Type} (n : ℕ) :
    CStarMatrix (Fin n) (Fin n) C(CompactStars, B ι) →⋆ₙₐ[ℂ]
      C(CompactStars, CStarMatrix (Fin n) (Fin n) (B ι)) := by
  let ev (x : CompactStars) := CStarMatrix.mapₙₐ (n := Fin n) (sectionEval (ι := ι) x).toNonUnitalStarAlgHom
  let f (M : CStarMatrix (Fin n) (Fin n) C(CompactStars, B ι)) :
      C(CompactStars, CStarMatrix (Fin n) (Fin n) (B ι)) :=
    ⟨fun x => ev x M, (CStarMatrix.ofMatrixL.continuous).comp
      (continuous_pi fun i => continuous_pi fun j => (M i j).continuous)⟩
  refine { toFun := f
           map_zero' := ContinuousMap.ext fun x => map_zero (ev x)
           map_add' := fun M N => ContinuousMap.ext fun x => map_add (ev x) M N
           map_smul' := fun z M => ContinuousMap.ext fun x => map_smul (ev x) z M
           map_mul' := fun M N => ContinuousMap.ext fun x => map_mul (ev x) M N
           map_star' := fun M => ContinuousMap.ext fun x => map_star (ev x) M }

private theorem pointwiseMatrix_injective {ι : Type} (n : ℕ) :
    Function.Injective (pointwiseMatrix (ι := ι) n) := by
  intro M N h
  apply CStarMatrix.ext
  intro i j
  apply ContinuousMap.ext
  intro x
  exact congrArg (fun f : C(CompactStars, CStarMatrix (Fin n) (Fin n) (B ι)) => f x i j) h

private theorem sectionAmp_norm {ι : Type} (n : ℕ)
    (M : Matrix (Fin n) (Fin n) C(CompactStars, B ι)) :
    ‖amp n (fun i j => sectionDiag (M i j))‖ = ‖pointwiseMatrix n (CStarMatrix.ofMatrix M)‖ := by
  let : PartialOrder C(CompactStars, B ι) := CStarAlgebra.spectralOrder _
  let : StarOrderedRing C(CompactStars, B ι) := CStarAlgebra.spectralOrderedRing _
  let f := CStarMatrix.mapₙₐ (n := Fin n) (sectionDiag (ι := ι)).toNonUnitalStarAlgHom
  have hf : Function.Injective f := by
    intro x y h
    exact CStarMatrix.ext fun i j =>
      sectionDiag_injective (congrArg (fun z => z i j) h)
  change ‖sectionAmpHom _ n (f (CStarMatrix.ofMatrix M))‖ = _
  rw [NonUnitalStarAlgHom.norm_map (sectionAmpHom (EncIndex ι) n) (sectionAmpHom_injective _ n)]
  exact (NonUnitalStarAlgHom.norm_map f hf _).trans
    (NonUnitalStarAlgHom.norm_map (pointwiseMatrix (ι := ι) n) (pointwiseMatrix_injective n) _).symm

private theorem sectionAmp_eval_norm {ι : Type} (n : ℕ)
    (M : Matrix (Fin n) (Fin n) C(CompactStars, B ι)) (x : CompactStars) :
    ‖amp n (fun i j => M i j x)‖ =
      ‖pointwiseMatrix n (CStarMatrix.ofMatrix M) x‖ := by
  change ‖sectionAmpHom _ n (pointwiseMatrix n (CStarMatrix.ofMatrix M) x)‖ = _
  exact NonUnitalStarAlgHom.norm_map _ (sectionAmpHom_injective _ n) _


private def liftScalar {ι : Type} (D : ℕ → Alg ι) :
    C(CompactStars, ℂ) →⋆ₐ[ℂ] (sectionFunctions D : Type) := by
  let a : ℂ →⋆ₐ[ℂ] B ι :=
    { Algebra.ofId ℂ (B ι) with map_star' := algebraMap_star_comm }
  let f : C(CompactStars, ℂ) →⋆ₐ[ℂ] C(CompactStars, B ι) :=
    { toFun := fun g => ⟨fun x => a (g x), (algebraMapCLM ℂ (B ι)).continuous.comp g.continuous⟩
      map_one' := ContinuousMap.ext (fun _ => map_one a)
      map_zero' := ContinuousMap.ext (fun _ => map_zero a)
      map_add' := fun p q => ContinuousMap.ext (fun x => map_add a (p x) (q x))
      map_mul' := fun p q => ContinuousMap.ext (fun x => map_mul a (p x) (q x))
      commutes' := fun z => ContinuousMap.ext (fun x => a.commutes z)
      map_star' := fun p => ContinuousMap.ext (fun x => map_star a (p x)) }
  exact f.codRestrict _ (fun g => sectionFunctions_mem.mpr
    ⟨⟨g OnePoint.infty, rfl⟩, fun n x => (D n).alg.algebraMap_mem (g (onStar n x))⟩)

private theorem liftScalar_central {ι : Type} (D : ℕ → Alg ι) (g : C(CompactStars, ℂ))
    (f : (sectionFunctions D : Type)) : f * liftScalar D g = liftScalar D g * f := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro x
  exact (Algebra.commutes (R := ℂ) (A := B ι) (g x) (f.val x)).symm

private def fibreEval {ι : Type} (D : ℕ → Alg ι) {n : ℕ} (x : StarSpace n) :
    (sectionFunctions D : Type) →⋆ₐ[ℂ] (D n).Elem :=
  ((sectionEval (onStar n x)).comp (sectionFunctions D).subtype).codRestrict (D n).alg
    (fun f => (sectionFunctions_mem.mp f.property).2 n x)

private theorem fibreEval_surj {ι : Type} (D : ℕ → Alg ι) {n : ℕ} (x : StarSpace n) :
    Function.Surjective (fibreEval D x) := by
  intro a
  let f : C(StarSpace n, (D n).Elem) := ContinuousMap.const _ a
  refine ⟨⟨extendSection (inclusionSection f), extendSection_mem D f⟩, ?_⟩
  apply Subtype.ext
  change extendSection (inclusionSection f) (onStar n x) = a.val
  rw [extendSection_at]
  rfl

private theorem exists_liftScalar {ι : Type} [Nontrivial (L2 ι)] (D : ℕ → Alg ι)
    (hD : ∀ n, center (D n) = range (algebraMap ℂ (B ι)))
    (f : (sectionFunctions D : Type)) (hf : ∀ b, b * f = f * b) :
    ∃ g : C(CompactStars, ℂ), liftScalar D g = f := by
  classical
  have h (x : CompactStars) : f.val x ∈ range (algebraMap ℂ (B ι)) := by
    cases x using OnePoint.rec with
    | infty => exact (sectionFunctions_mem.mp f.property).1
    | coe x =>
      obtain ⟨n, z⟩ := x
      change f.val (onStar n z) ∈ _
      rw [← hD]
      refine ⟨(sectionFunctions_mem.mp f.property).2 n z, ?_⟩
      intro u hu
      obtain ⟨b, hb⟩ := fibreEval_surj D z ⟨u, hu⟩
      have H := congrArg (fibreEval D z) (hf b)
      rw [map_mul, map_mul, hb] at H
      exact congrArg Subtype.val H
  let a := algebraMap ℂ (B ι)
  let e := (algebraMap_isometry ℂ (B ι)).isEmbedding.toHomeomorph
  let g : C(CompactStars, ℂ) :=
    ⟨fun x => e.symm ⟨f.val x, h x⟩, e.symm.continuous.comp (f.val.continuous.subtype_mk _)⟩
  exact ⟨g, Subtype.ext (ContinuousMap.ext (fun x => congrArg Subtype.val
    (e.apply_symm_apply ⟨f.val x, h x⟩)))⟩

private theorem liftScalar_injective {ι : Type} [Nontrivial (L2 ι)] (D : ℕ → Alg ι) :
    Function.Injective (liftScalar D) := by
  intro a b h
  apply ContinuousMap.ext
  intro x
  exact (algebraMap_isometry ℂ (B ι)).injective
    (congrArg (fun f : (sectionFunctions D : Type) => f.val x) h)

private theorem section_factor {ι : Type} (D : ℕ → Alg ι) (f : (sectionFunctions D : Type)) :
    ∃ (g : C(CompactStars, ℂ)) (b : (sectionFunctions D : Type)),
      f = liftScalar D g * b ∧ ∀ x, f.val x = 0 → g x = 0 := by
  let r (x : CompactStars) := Real.sqrt ‖f.val x‖
  have hr : Continuous r := Real.continuous_sqrt.comp f.val.continuous.norm
  let g : C(CompactStars, ℂ) := ⟨fun x => (r x : ℂ), Complex.continuous_ofReal.comp hr⟩
  let u (x : CompactStars) := (g x)⁻¹ • f.val x
  have hg (x : CompactStars) : ‖g x‖ = r x := by
    change ‖(r x : ℂ)‖ = r x
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hn (x : CompactStars) : ‖u x‖ = r x := by
    rw [show u x = (g x)⁻¹ • f.val x from rfl, norm_smul, norm_inv, hg]
    by_cases hx : r x = 0
    · simp [hx]
    · have hs : r x ^ 2 = ‖f.val x‖ := Real.sq_sqrt (norm_nonneg _)
      rw [← hs, pow_two, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]
  have hcont : Continuous u := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : g x = 0
    · have hux : u x = 0 := by
        rw [show u x = (g x)⁻¹ • f.val x from rfl, hx, inv_zero]
        exact zero_smul ℂ (f.val x)
      have hrx : r x = 0 := by rw [← hg, hx, norm_zero]
      rw [ContinuousAt, hux, tendsto_zero_iff_norm_tendsto_zero]
      have hrt : Tendsto r (𝓝 x) (𝓝 (r x)) := hr.continuousAt
      simpa only [hn, hrx] using hrt
    · exact (g.continuous.continuousAt.inv₀ hx).smul f.val.continuous.continuousAt
  let b : (sectionFunctions D : Type) := ⟨⟨u, hcont⟩, sectionFunctions_mem.mpr (by
    obtain ⟨⟨z, hz⟩, hval⟩ := sectionFunctions_mem.mp f.property
    refine ⟨⟨(g OnePoint.infty)⁻¹ * z, ?_⟩, fun n x => (D n).alg.smul_mem (hval n x) _⟩
    change algebraMap ℂ (B ι) ((g OnePoint.infty)⁻¹ * z) = (g OnePoint.infty)⁻¹ • f.val OnePoint.infty
    rw [← hz, map_mul]
    exact (Algebra.smul_def (g OnePoint.infty)⁻¹ (algebraMap ℂ (B ι) z)).symm)⟩
  refine ⟨g, b, Subtype.ext (ContinuousMap.ext fun x => ?_), fun x hx => ?_⟩
  · change f.val x = (algebraMap ℂ (B ι) (g x)) * u x
    rw [← Algebra.smul_def]
    by_cases h : f.val x = 0
    · change f.val x = (g x) • ((g x)⁻¹ • f.val x)
      rw [h]
      have hz (s : ℂ) : s • (0 : B ι) = 0 := smul_zero (A := B ι) s
      exact ((congrArg (fun a : B ι => g x • a) (hz (g x)⁻¹)).trans (hz (g x))).symm
    · have hgx : g x ≠ 0 := by
        intro h'
        have hrx : r x = 0 := by rw [← hg, h', norm_zero]
        have hs : r x ^ 2 = ‖f.val x‖ := Real.sq_sqrt (norm_nonneg _)
        exact h (norm_eq_zero.mp (by simpa [hrx] using hs.symm))
      change f.val x = (g x) • ((g x)⁻¹ • f.val x)
      rw [smul_smul, mul_inv_cancel₀ hgx, one_smul]
  · change (r x : ℂ) = 0
    simp [r, hx]

private theorem exists_scalar_transport {ι : Type} [Nontrivial (L2 ι)] {D E : ℕ → Alg ι}
    (e : (sectionFunctions D : Type) ≃⋆ₐ[ℂ] (sectionFunctions E : Type))
    (hE : ∀ n, center (E n) = range (algebraMap ℂ (B ι))) :
    ∀ f : C(CompactStars, ℂ), ∃ g : C(CompactStars, ℂ), liftScalar E g = e (liftScalar D f) := by
  intro f
  apply exists_liftScalar E hE
  intro b
  obtain ⟨a, rfl⟩ := e.surjective b
  change e a * e (liftScalar D f) = e (liftScalar D f) * e a
  exact ((map_mul e a (liftScalar D f)).symm.trans
    (congrArg e (liftScalar_central D f a))).trans (map_mul e (liftScalar D f) a)

private theorem scalar_transport {ι : Type} [Nontrivial (L2 ι)] {D E : ℕ → Alg ι}
    (e : (sectionFunctions D : Type) ≃⋆ₐ[ℂ] (sectionFunctions E : Type))
    (hD : ∀ n, center (D n) = range (algebraMap ℂ (B ι)))
    (hE : ∀ n, center (E n) = range (algebraMap ℂ (B ι))) :
    ∃ S : C(CompactStars, ℂ) ≃⋆ₐ[ℂ] C(CompactStars, ℂ),
      ∀ f, liftScalar E (S f) = e (liftScalar D f) := by
  classical
  choose T hT using exists_scalar_transport e hE
  let f : C(CompactStars, ℂ) →⋆ₐ[ℂ] C(CompactStars, ℂ) :=
    { toFun := T
      map_one' := liftScalar_injective E (by rw [hT, map_one, map_one, map_one])
      map_zero' := liftScalar_injective E (by rw [hT, map_zero, map_zero, map_zero])
      map_add' := fun a b => liftScalar_injective E (by rw [hT, map_add, map_add, map_add, hT, hT])
      map_mul' := fun a b => liftScalar_injective E (by rw [hT, map_mul, map_mul, map_mul, hT, hT])
      commutes' := fun z => liftScalar_injective E (by
        rw [hT]
        exact (congrArg e ((liftScalar D).commutes z)).trans
          ((e.toStarAlgHom.commutes z).trans ((liftScalar E).commutes z).symm))
      map_star' := fun a => liftScalar_injective E (by rw [hT, map_star, map_star, map_star, hT]) }
  have hinj : Function.Injective f := by
    intro a b h
    change T a = T b at h
    apply liftScalar_injective D
    apply e.injective
    change e (liftScalar D a) = e (liftScalar D b)
    rw [← hT, ← hT, h]
  have hsurj : Function.Surjective f := by
    intro g
    obtain ⟨a, ha⟩ := exists_scalar_transport e.symm hD g
    refine ⟨a, liftScalar_injective E ?_⟩
    change liftScalar E (T a) = liftScalar E g
    rw [hT, ha, StarAlgEquiv.apply_symm_apply]
  exact ⟨StarAlgEquiv.ofBijective f ⟨hinj, hsurj⟩, hT⟩

private theorem scalar_homeomorphism
    (S : C(CompactStars, ℂ) ≃⋆ₐ[ℂ] C(CompactStars, ℂ)) :
    ∃ h : CompactStars ≃ₜ CompactStars, ∀ (f : C(CompactStars, ℂ)) x, S f (h x) = f x := by
  let (n : ℕ) : CompactSpace (StarSpace n) := compact_star n
  let : WeaklyLocallyCompactSpace (Σ n, StarSpace n) := ⟨fun ⟨n, z⟩ =>
    ⟨range (Sigma.mk n), isCompact_range continuous_sigmaMk,
      isOpen_range_sigmaMk.mem_nhds (mem_range_self z)⟩⟩
  let f := WeakDual.CharacterSpace.compContinuousMap S.symm.toStarAlgHom
  let b := WeakDual.CharacterSpace.compContinuousMap S.toStarAlgHom
  let E : WeakDual.characterSpace ℂ C(CompactStars, ℂ) ≃ₜ
      WeakDual.characterSpace ℂ C(CompactStars, ℂ) :=
    { toFun := f
      invFun := b
      left_inv := fun φ => by ext a; change φ (S.symm (S a)) = φ a; rw [S.symm_apply_apply]
      right_inv := fun φ => by ext a; change φ (S (S.symm a)) = φ a; rw [S.apply_symm_apply]
      continuous_toFun := f.continuous
      continuous_invFun := b.continuous }
  let Q := WeakDual.CharacterSpace.homeoEval CompactStars ℂ
  let h := Q.trans (E.trans Q.symm)
  refine ⟨h, fun g x => ?_⟩
  have hh : Q (h x) = E (Q x) := Q.apply_symm_apply _
  have H := congrArg (fun φ : WeakDual.characterSpace ℂ C(CompactStars, ℂ) => φ (S g)) hh
  change S g (h x) = (S.symm (S g)) x at H
  exact H.trans (congrArg (fun a : C(CompactStars, ℂ) => a x) (S.symm_apply_apply g))

private theorem iso_of_equal_eval_kernels {R S T : Type} [Ring R] [Ring S] [Ring T]
    [Algebra ℂ R] [Algebra ℂ S] [Algebra ℂ T] [Star R] [Star S] [Star T]
    (f : R →⋆ₐ[ℂ] S) (g : R →⋆ₐ[ℂ] T) (hf : Function.Surjective f)
    (hg : Function.Surjective g) (hk : ∀ x, f x = 0 ↔ g x = 0) :
    Nonempty (S ≃⋆ₐ[ℂ] T) := by
  classical
  have eq (a b : R) : f a = f b ↔ g a = g b := by
    simpa only [map_sub, sub_eq_zero] using hk (a - b)
  let u (a : S) := g ((hf a).choose)
  have h (a : R) : u (f a) = g a := (eq _ a).mp (hf (f a)).choose_spec
  let e : S →⋆ₐ[ℂ] T :=
    { toFun := u
      map_one' := by rw [← map_one f, h, map_one]
      map_zero' := by rw [← map_zero f, h, map_zero]
      map_add' := fun a b => by
        obtain ⟨x, rfl⟩ := hf a
        obtain ⟨y, rfl⟩ := hf b
        rw [← map_add f, h, h, h, map_add]
      map_mul' := fun a b => by
        obtain ⟨x, rfl⟩ := hf a
        obtain ⟨y, rfl⟩ := hf b
        rw [← map_mul f, h, h, h, map_mul]
      commutes' := fun z => by
        rw [← f.commutes, h]
        exact g.commutes z
      map_star' := fun a => by
        obtain ⟨x, rfl⟩ := hf a
        rw [← map_star f, h, h, map_star] }
  refine ⟨StarAlgEquiv.ofBijective e ⟨?_, ?_⟩⟩
  · intro a b
    obtain ⟨x, rfl⟩ := hf a
    obtain ⟨y, rfl⟩ := hf b
    change u (f x) = u (f y) → f x = f y
    rw [h, h]
    exact (eq x y).mpr
  · intro a
    obtain ⟨x, rfl⟩ := hg a
    exact ⟨f x, h x⟩

private theorem section_fibre_iso {ι : Type} [Nontrivial (L2 ι)] {D E : ℕ → Alg ι}
    (e : (sectionFunctions D : Type) ≃⋆ₐ[ℂ] (sectionFunctions E : Type))
    (hD : ∀ n, center (D n) = range (algebraMap ℂ (B ι)))
    (hE : ∀ n, center (E n) = range (algebraMap ℂ (B ι))) :
    ∀ n, IsIso (D n) (E n) := by
  obtain ⟨S, hS⟩ := scalar_transport e hD hE
  obtain ⟨h, hh⟩ := scalar_homeomorphism S
  intro n
  let z : StarSpace n := sample n (0, ⟨0, by norm_num⟩)
  have hc := component_preserved h n
  change h '' range (onStar n) = range (onStar n) at hc
  obtain ⟨w, hw⟩ := hc ▸ mem_image_of_mem h (mem_range_self z)
  let f := fibreEval D z
  let g := (fibreEval E w).comp e.toStarAlgHom
  apply iso_of_equal_eval_kernels f g (fibreEval_surj D z)
    ((fibreEval_surj E w).comp e.surjective)
  intro a
  constructor
  · intro ha
    obtain ⟨v, b, hab, hv⟩ := section_factor D a
    have hvz : v (onStar n z) = 0 := hv _ (congrArg Subtype.val ha)
    have hvw : S v (onStar n w) = 0 := by rw [hw, hh, hvz]
    change fibreEval E w (e a) = 0
    rw [hab, map_mul, ← hS, map_mul]
    have hzero : fibreEval E w (liftScalar E (S v)) = 0 := by
      apply Subtype.ext
      change algebraMap ℂ (B ι) (S v (onStar n w)) = 0
      rw [hvw, map_zero]
    rw [hzero, zero_mul]
  · intro ha
    obtain ⟨v, b, hab, hv⟩ := section_factor E (e a)
    have hvw : v (onStar n w) = 0 := hv _ (congrArg Subtype.val ha)
    have hvz : S.symm v (onStar n z) = 0 := by
      rw [← hh (S.symm v) (onStar n z), S.apply_symm_apply, ← hw, hvw]
    have ha' : a = liftScalar D (S.symm v) * e.symm b := by
      apply e.injective
      change e a = e (liftScalar D (S.symm v) * e.symm b)
      rw [map_mul e, ← hS, S.apply_symm_apply, e.apply_symm_apply, hab]
    change fibreEval D z a = 0
    rw [ha', map_mul]
    have hzero : fibreEval D z (liftScalar D (S.symm v)) = 0 := by
      apply Subtype.ext
      change algebraMap ℂ (B ι) (S.symm v (onStar n z)) = 0
      rw [hvz, map_zero]
    rw [hzero, zero_mul]


private theorem sectionField_bounded {ι : Type} {D E : ℕ → Alg ι}
    (R : ∀ n, (D n).Elem ≃ₗ[ℂ] (E n).Elem)
    (hR : ∀ n, CBBound (X := (D n).set) (fun a => (R n a).val - a.val) 1) :
    ∀ n (a : (D n).Elem), ‖R n a‖ ≤ 2 * ‖a‖ := by
  intro n a
  have hn (T : B ι) : ‖amp 1 (fun _ _ => T)‖ = ‖T‖ := by
    have h := amp_one (E := L2 ι) (fun _ _ => T)
    exact (congrArg norm h).trans (oneAmp_norm T)
  have h := (hR n).2 1 (fun _ _ => a)
  rw [hn, hn, one_mul] at h
  change ‖(R n a).val‖ ≤ 2 * ‖a.val‖
  linarith [norm_le_norm_add_norm_sub a.val (R n a).val, norm_sub_rev a.val (R n a).val]

private def sectionFieldMap {ι : Type} {D E : ℕ → Alg ι}
    (R : ∀ n, (D n).Elem ≃ₗ[ℂ] (E n).Elem) (h₁ : ∀ n, R n 1 = 1)
    (hR : ∀ n (a : (D n).Elem), ‖R n a‖ ≤ 2 * ‖a‖) :
    (sectionFunctions D : Type) →ₗ[ℂ] (sectionFunctions E : Type) := by
  let F (f : (sectionFunctions D : Type)) (z : CompactStars) : B ι :=
    z.elim (f.val OnePoint.infty) (fun p => (R p.1 (fibreEval D p.2 f)).val)
  have hcont (f : (sectionFunctions D : Type)) : Continuous (F f) := by
    rw [continuous_iff_continuousAt, OnePoint.forall]
    refine ⟨?_, ?_⟩
    · apply OnePoint.continuousAt_infty.mpr
      intro U hU
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
      obtain ⟨K, hK₁, hK₂, hmap⟩ := OnePoint.continuousAt_infty.mp f.val.continuous.continuousAt
        (Metric.ball (f.val OnePoint.infty) (ε / 2)) (Metric.ball_mem_nhds _ (by positivity))
      refine ⟨K, hK₁, hK₂, fun p hp => hsub ?_⟩
      obtain ⟨n, x⟩ := p
      obtain ⟨s, hs⟩ := (sectionFunctions_mem.mp f.property).1
      have H : R n (algebraMap ℂ (D n).Elem s) = algebraMap ℂ (E n).Elem s := by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, h₁]
      have hdist := hmap hp
      change f.val (onStar n x) ∈ Metric.ball (f.val OnePoint.infty) (ε / 2) at hdist
      rw [Metric.mem_ball, dist_eq_norm, ← hs] at hdist
      change dist (R n (fibreEval D x f)).val (f.val OnePoint.infty) < ε
      rw [dist_eq_norm, ← hs]
      have hh := hR n (fibreEval D x f - algebraMap ℂ (D n).Elem s)
      rw [map_sub, H] at hh
      change ‖(R n (fibreEval D x f)).val - algebraMap ℂ (B ι) s‖ ≤
        2 * ‖f.val (onStar n x) - algebraMap ℂ (B ι) s‖ at hh
      exact lt_of_le_of_lt hh (by linarith)
    · intro p
      rw [OnePoint.continuousAt_coe]
      apply Continuous.continuousAt
      rw [continuous_sigma_iff]
      intro n
      let L := (R n).toLinearMap.mkContinuous 2 (hR n)
      exact continuous_subtype_val.comp (L.continuous.comp
        ((f.val.continuous.comp (onStar_embedding n).continuous).subtype_mk _))
  let M (f : (sectionFunctions D : Type)) : (sectionFunctions E : Type) :=
    ⟨⟨F f, hcont f⟩, sectionFunctions_mem.mpr
      ⟨(sectionFunctions_mem.mp f.property).1, fun n x => (R n (fibreEval D x f)).property⟩⟩
  refine { toFun := M, map_add' := ?_, map_smul' := ?_ }
  · intro f g
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    cases x using OnePoint.rec with
    | infty => rfl
    | coe a =>
      obtain ⟨n, z⟩ := a
      change (R n (fibreEval D z (f + g))).val =
        ((R n (fibreEval D z f)) + (R n (fibreEval D z g))).val
      rw [map_add, map_add]
  · intro c f
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    cases x using OnePoint.rec with
    | infty => rfl
    | coe a =>
      obtain ⟨n, z⟩ := a
      change (R n (fibreEval D z (c • f))).val = (c • R n (fibreEval D z f)).val
      rw [map_smul, map_smul]

private def sectionFieldEquiv {ι : Type} {D E : ℕ → Alg ι}
    (R : ∀ n, (D n).Elem ≃ₗ[ℂ] (E n).Elem) (h₁ : ∀ n, R n 1 = 1)
    (hR : ∀ n (a : (D n).Elem), ‖R n a‖ ≤ 2 * ‖a‖)
    (hS : ∀ n (a : (E n).Elem), ‖(R n).symm a‖ ≤ 2 * ‖a‖) :
    (sectionFunctions D : Type) ≃ₗ[ℂ] (sectionFunctions E : Type) := by
  let F := sectionFieldMap R h₁ hR
  let B := sectionFieldMap (fun n => (R n).symm) (fun n => (R n).symm_apply_eq.mpr (h₁ n).symm) hS
  refine { F with invFun := B, left_inv := ?_, right_inv := ?_ }
  · intro f
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    cases x using OnePoint.rec with
    | infty => rfl
    | coe p =>
      obtain ⟨n, z⟩ := p
      change ((R n).symm (R n (fibreEval D z f))).val = _
      rw [LinearEquiv.symm_apply_apply]
      rfl
  · intro f
    apply Subtype.ext
    apply ContinuousMap.ext
    intro x
    cases x using OnePoint.rec with
    | infty => rfl
    | coe p =>
      obtain ⟨n, z⟩ := p
      change (R n ((R n).symm (fibreEval E z f))).val = _
      rw [LinearEquiv.apply_symm_apply]
      rfl

private theorem sectionField_inclusion {ι : Type} [Nonempty ι] {D E : ℕ → Alg ι}
    (R : ∀ n, (D n).Elem ≃ₗ[ℂ] (E n).Elem) (h₁ : ∀ n, R n 1 = 1)
    (hR : ∀ n (a : (D n).Elem), ‖R n a‖ ≤ 2 * ‖a‖) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ n, CBBound (X := (D n).set) (fun a => (R n a).val - a.val) η) :
    let F := (starSum_sections E).toAlgEquiv.toLinearEquiv.toLinearMap.comp
      ((sectionFieldMap R h₁ hR).comp (starSum_sections D).symm.toAlgEquiv.toLinearEquiv.toLinearMap)
    CBBound (X := (starSum D).set) (fun a => (F a).val - a.val) η := by
  intro F
  refine ⟨hη, ?_⟩
  intro k X
  let Y (i j : Fin k) := (starSum_sections D).symm (X i j)
  let A : Matrix (Fin k) (Fin k) C(CompactStars, B ι) := fun i j => (Y i j).val
  let B' : Matrix (Fin k) (Fin k) C(CompactStars, B ι) := fun i j =>
    (sectionFieldMap R h₁ hR (Y i j)).val - (Y i j).val
  have hA (i j : Fin k) : (X i j).val = sectionDiag (A i j) := by
    have he := (starSum_sections D).apply_symm_apply (X i j)
    exact (congrArg Subtype.val he).symm
  have hB (i j : Fin k) : (F (X i j)).val - (X i j).val = sectionDiag (B' i j) := by
    rw [hA, map_sub]
    rfl
  have hL : (fun i j => (F (X i j)).val - (X i j).val) = (fun i j => sectionDiag (B' i j)) :=
    funext fun i => funext fun j => hB i j
  have hRight : (fun i j => (X i j).val) = (fun i j => sectionDiag (A i j)) :=
    funext fun i => funext fun j => hA i j
  rw [hL, hRight, sectionAmp_norm k B', sectionAmp_norm k A]
  have hbound : 0 ≤ η * ‖pointwiseMatrix k (CStarMatrix.ofMatrix A)‖ :=
    mul_nonneg hη (norm_nonneg (pointwiseMatrix k (CStarMatrix.ofMatrix A)))
  apply (ContinuousMap.norm_le (pointwiseMatrix k (CStarMatrix.ofMatrix B')) hbound).mpr
  intro x
  have hx := (sectionAmp_eval_norm k A x).trans_le
    (ContinuousMap.norm_coe_le_norm (pointwiseMatrix k (CStarMatrix.ofMatrix A)) x)
  rw [← sectionAmp_eval_norm k B' x]
  apply le_trans ?_ (mul_le_mul_of_nonneg_left hx hη)
  cases x using OnePoint.rec with
  | infty =>
    have hz : (fun i j => B' i j OnePoint.infty) = (0 : Matrix (Fin k) (Fin k) (Op (L2 ι))) := by
      funext i j
      change (Y i j).val OnePoint.infty - (Y i j).val OnePoint.infty = 0
      exact sub_self _
    rw [hz]
    have hz' : amp k (0 : Matrix (Fin k) (Fin k) (Op (L2 ι))) = 0 := map_zero (sectionAmpHom ι k)
    rw [hz', norm_zero]
    exact mul_nonneg hη (norm_nonneg (amp k (fun i j => A i j OnePoint.infty)))
  | coe x =>
    obtain ⟨n, z⟩ := x
    exact (h n).2 k (fun i j => fibreEval D z (Y i j))

private theorem parameter_small (n : ℕ) :
    0 < parameter n ∧ parameter n ≤ (1/2 : ℝ) := by
  unfold parameter
  refine ⟨by positivity, ?_⟩
  have h := pow_le_pow_of_le_one (show 0 ≤ (2 : ℝ)⁻¹ by norm_num)
    (show (2 : ℝ)⁻¹ ≤ 1 by norm_num) (show 1 ≤ n + 4 by omega)
  simpa only [pow_one, inv_eq_one_div] using h

private theorem parameter_bound {N n : ℕ} (hn : N ≤ n) :
    2 * c (parameter n) ≤ (2 : ℝ)⁻¹ ^ (N+1) := by
  have h := parameter_small n
  calc
    _ ≤ 8 * parameter n := by linarith [c_le_four_mul ⟨h.1.le, h.2⟩]
    _ = (2 : ℝ)⁻¹ ^ (n+1) := by
      unfold parameter
      rw [show n + 4 = (n + 1) + 3 by omega, pow_add]
      ring
    _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

private theorem sectionCb_mono {ι : Type} {D : Alg ι} {f : D.Elem → B ι}
    {a b : ℝ} (h : CBBound (X := D.set) f a) (hab : a ≤ b) :
    CBBound (X := D.set) f b := by
  refine ⟨h.1.trans hab, ?_⟩
  intro n x
  exact (h.2 n x).trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _))

private theorem reflexive_near {ι : Type} (D : Alg ι) {η : ℝ} (hη : 0 ≤ η) :
    NearInclusion (LinearEquiv.refl ℂ D.Elem) η := by
  have h : CBBound (X := D.set) (fun _ : D.Elem => (0 : B ι)) η := by
    refine ⟨hη, ?_⟩
    intro n X
    have hz : amp n (0 : Matrix (Fin n) (Fin n) (Op (L2 ι))) = 0 :=
      map_zero (sectionAmpHom ι n)
    change ‖amp n (0 : Matrix (Fin n) (Fin n) (Op (L2 ι)))‖ ≤ _
    rw [hz, norm_zero]
    exact mul_nonneg hη (norm_nonneg (amp n (fun i j => (X i j).val)))
  exact ⟨by simpa using h, by simpa using h⟩


private abbrev encodingFibres (α : Bits) (n : ℕ) := F (if α n then parameter n else 0)

private theorem parameter_Ico (n : ℕ) : parameter n ∈ Ico (0 : ℝ) 1 :=
  ⟨(parameter_small n).1.le, (parameter_small n).2.trans_lt (by norm_num)⟩

private theorem fibres_Ico (α : Bits) (n : ℕ) :
    (if α n then parameter n else 0) ∈ Ico (0 : ℝ) 1 := by
  split
  · exact parameter_Ico n
  · norm_num

private theorem recover_encoding_bits (α β : Bits) (h : IsIso (encoded α) (encoded β)) : α = β := by
  let : Nonempty HIndex := ⟨(1, 1, 0)⟩
  let : Nontrivial (L2 HIndex) := by
    let i : HIndex := (1, 1, 0)
    refine ⟨⟨delta i, 0, fun he => ?_⟩⟩
    have hi := congrArg (fun x : L2 HIndex => x i) he
    classical
    simp [delta] at hi
  obtain ⟨e⟩ := h
  let ed := starSum_sections (encodingFibres α)
  let eb := starSum_sections (encodingFibres β)
  have hf := section_fibre_iso (ed.trans (e.trans eb.symm))
    (fun n => (commutant_F (fibres_Ico α n)).2) (fun n => (commutant_F (fibres_Ico β n)).2)
  funext n
  have ht : parameter n ∈ Ioo (0 : ℝ) 1 := ⟨(parameter_small n).1, (parameter_Ico n).2⟩
  have hi := hf n
  cases ha : α n <;> cases hb : β n <;> try rfl
  · have hi' : IsIso (F 0) (F (parameter n)) := by simpa [encodingFibres, ha, hb] using hi
    exact (F_not_iso ht hi').elim
  · have hi' : IsIso (F (parameter n)) (F 0) := by simpa [encodingFibres, ha, hb] using hi
    obtain ⟨g⟩ := hi'
    exact (F_not_iso ht ⟨g.symm⟩).elim

private theorem local_encoding_maps (α β : Bits) (N : ℕ) (h : ∀ n < N, α n = β n) (n : ℕ) :
    ∃ R : (encodingFibres α n).Elem ≃ₗ[ℂ] (encodingFibres β n).Elem,
      R 1 = 1 ∧ NearInclusion R ((2 : ℝ)⁻¹ ^ (N+1)) := by
  have hη : 0 ≤ (2 : ℝ)⁻¹ ^ (N+1) := by positivity
  have ht := parameter_Ico n
  have hdiff (hne : α n ≠ β n) : 2 * c (parameter n) ≤ (2 : ℝ)⁻¹ ^ (N+1) :=
    parameter_bound (Nat.le_of_not_gt (fun hn => hne (h n hn)))
  have hmap (a b : Bool)
      (hbnd : a ≠ b → 2 * c (parameter n) ≤ (2 : ℝ)⁻¹ ^ (N+1)) :
      ∃ R : (F (if a then parameter n else 0)).Elem ≃ₗ[ℂ]
          (F (if b then parameter n else 0)).Elem,
        R 1 = 1 ∧ NearInclusion R ((2 : ℝ)⁻¹ ^ (N+1)) := by
    cases a <;> cases b
    · exact ⟨LinearEquiv.refl ℂ (F 0).Elem, rfl, reflexive_near (F 0) hη⟩
    · obtain ⟨_, hOne, hDef, hInv⟩ := deformation_bounds ht
      have hh := hbnd Bool.false_ne_true
      exact ⟨deformationMap ht, hOne, sectionCb_mono hDef hh, sectionCb_mono hInv hh⟩
    · obtain ⟨_, hOne, hDef, hInv⟩ := deformation_bounds ht
      have hh := hbnd (Ne.symm Bool.false_ne_true)
      exact ⟨(deformationMap ht).symm, (deformationMap ht).symm_apply_eq.mpr hOne.symm,
        sectionCb_mono hInv hh, sectionCb_mono hDef hh⟩
    · exact ⟨LinearEquiv.refl ℂ (F (parameter n)).Elem, rfl, reflexive_near (F (parameter n)) hη⟩
  exact hmap (α n) (β n) hdiff

private theorem sections_close (α β : Bits) (N : ℕ) (h : ∀ n < N, α n = β n) :
    ∃ T : (encoded α).Elem ≃ₗ[ℂ] (encoded β).Elem, T 1 = 1 ∧
      NearInclusion T ((2:ℝ)⁻¹^(N+1)) := by
  classical
  let : Nonempty HIndex := ⟨(1, 1, 0)⟩
  let η : ℝ := (2 : ℝ)⁻¹ ^ (N+1)
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hη₁ : η ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  choose R h₁ hnear using local_encoding_maps α β N h
  have hR := sectionField_bounded R (fun n => sectionCb_mono (hnear n).1 hη₁)
  have hS := sectionField_bounded (fun n => (R n).symm)
    (fun n => sectionCb_mono (hnear n).2 hη₁)
  let e := sectionFieldEquiv R h₁ hR hS
  let f := ((starSum_sections (encodingFibres α)).symm.toAlgEquiv.toLinearEquiv.trans e).trans
    (starSum_sections (encodingFibres β)).toAlgEquiv.toLinearEquiv
  refine ⟨f, ?_, ?_⟩
  · have hOne : e 1 = 1 := by
      apply Subtype.ext
      apply ContinuousMap.ext
      intro x
      cases x using OnePoint.rec with
      | infty => rfl
      | coe p =>
        obtain ⟨n, z⟩ := p
        change (R n (fibreEval (encodingFibres α) z 1)).val = (1 : B HIndex)
        rw [map_one, h₁]
        rfl
    change starSum_sections (encodingFibres β)
      (e ((starSum_sections (encodingFibres α)).symm 1)) = 1
    rw [map_one, hOne, map_one]
  · exact ⟨sectionField_inclusion R h₁ hR hη (fun n => (hnear n).1),
      sectionField_inclusion (fun n => (R n).symm)
        (fun n => (R n).symm_apply_eq.mpr (h₁ n).symm) hS hη (fun n => (hnear n).2)⟩


end

/-- Lemma 5.2(1), the summands recover the bit sequence. -/
theorem encoding_injective (α β : Bits) (h : IsIso (encoded α) (encoded β)) : α = β := recover_encoding_bits α β h
/-- Lemma 5.2(2), agreement on a finite prefix bounds both cb defects. -/
theorem encoding_close (α β : Bits) (N : ℕ) (h : ∀ n < N, α n = β n) :
    ∃ T : (encoded α).Elem ≃ₗ[ℂ] (encoded β).Elem, T 1 = 1 ∧
      NearInclusion T ((2:ℝ)⁻¹^(N+1)) := sections_close α β N h
abbrev WitnessIndex := LimitIndex (EncIndex HIndex)
theorem witness_countable : Countable WitnessIndex := by
  have (n : ℕ) : Countable (Sites n) := (Set.countable_range (sample n)).to_subtype
  infer_instance
attribute [instance] witness_countable
def ContinuumNeighbours {ι : Type} (A : Alg ι) := ∀ ε : ℝ, 0 < ε →
  ∃ family : Bits → Alg ι, (∀ α, SimpleExact (family α) ∧ dKKcb A.set (family α).set < ε) ∧
    ∀ α β, IsIso (family α) (family β) → α = β
end CloseCStarAlgebras
