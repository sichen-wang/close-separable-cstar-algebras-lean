module

public import CloseCStarAlgebras.Algebras.ScalarQuotient
import all CloseCStarAlgebras.Algebras.Split
import all CloseCStarAlgebras.Basic.Algebras
import all CloseCStarAlgebras.Deformation.Commutant

/-! # Nonisomorphism of F_t and F_0

Proposition 3.3. An isomorphism `F 0 ≃ F t` maps the common ideal `I0` onto itself. Its
compressions by the images of finite-rank projections of `I0` lie in matrix algebras commuting with
the right translations, so the norms of sums of products with right translations are bounded by
the minimal tensor norm. The scalar quotient of Lemma 3.1 transfers this bound to `P t`, which
Lemma 2.2 excludes.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

open Filter
open scoped ENNReal InnerProductSpace Topology

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

private def embedP (a : ℝ) : (P a).Elem →⋆ₐ[ℂ] (F a).Elem :=
  (amplifyPHom.comp (P a).alg.subtype).codRestrict (F a).alg fun p =>
    mem_cstarGen (Or.inr ⟨p.val, p.property, rfl⟩)

private theorem transported_ideal {a b : ℝ} (ha : a ∈ Set.Ico 0 1) (hb : b ∈ Set.Ico 0 1)
    (e : (F a).Elem ≃⋆ₐ[ℂ] (F b).Elem) (x : (F a).Elem) :
    (e x).val ∈ I0.set ↔ x.val ∈ I0.set := by
  let J := Subtype.val '' {y : (F a).Elem | (e y).val ∈ I0.set}
  have memJ (y : (F a).Elem) : y.val ∈ J ↔ (e y).val ∈ I0.set := by
    constructor
    · rintro ⟨z, hz, hz'⟩
      rwa [Subtype.val_injective hz'] at hz
    · exact fun hy => ⟨y, hy, rfl⟩
  have hI := (ideals_F hb I0.set).2 (Or.inr (Or.inl rfl))
  have hJ : IsClosedIdealOf (F a).set J := by
    refine ⟨(F a).closed.isClosedMap_subtype_val _ ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact I0.closed.preimage (continuous_subtype_val.comp
        (AddMonoidHomClass.isometry_of_norm e (StarAlgEquiv.norm_map e)).continuous)
    · rintro _ ⟨y, -, rfl⟩
      exact y.property
    · exact (memJ 0).2 (by rw [map_zero]; exact I0.alg.zero_mem)
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
      apply (memJ (y + z)).2
      change (e.toStarAlgHom (y + z)).val ∈ I0.set
      rw [map_add]
      exact I0.alg.add_mem (show (e y).val ∈ I0.set from hy) hz
    · rintro c _ ⟨y, hy, rfl⟩
      apply (memJ (c • y)).2
      change (e.toStarAlgHom (c • y)).val ∈ I0.set
      rw [map_smul]
      exact I0.alg.smul_mem c hy
    · rintro y hy _ ⟨z, hz, rfl⟩
      let w : (F a).Elem := ⟨y, hy⟩
      have h := hI.2.2.2.2.2 _ (e w).property _ hz
      refine ⟨(memJ (w * z)).2 ?_, (memJ (z * w)).2 ?_⟩
      · change (e.toStarAlgHom (w * z)).val ∈ I0.set
        rw [map_mul]
        exact h.1
      · change (e.toStarAlgHom (z * w)).val ∈ I0.set
        rw [map_mul]
        exact h.2
  have hmem : ((1 : B G) ⊗ₒ matrixUnit (1, 0) (1, 0)) ∈ I0.set :=
    tensor_mem_spatialIdeal A.alg.one_mem (matrixUnit_mem_compact _ _)
  let r : (F b).Elem := ⟨_, hI.2.1 hmem⟩
  have hr : r ≠ 0 := by
    intro h
    have hh := congrArg (fun y : (F b).Elem => ‖y.val‖) h
    change ‖(1 : B G) ⊗ₒ matrixUnit (1, 0) (1, 0)‖ = ‖(0 : B HIndex)‖ at hh
    simp only [tensor_norm, matrixUnit_norm, mul_one, norm_zero] at hh
    have he := congrArg (fun T : B G => T (delta 1) 1) (norm_eq_zero.mp hh)
    change (delta (1 : G) : L2 G) 1 = 0 at he
    simp [delta_coord] at he
  have hn : J ≠ {0} := by
    intro h
    have hh : (e.symm r).val ∈ J := (memJ _).2 (by simpa [r] using hmem)
    rw [h, Set.mem_singleton_iff] at hh
    have he : e.symm r = (0 : (F a).Elem) := Subtype.ext hh
    exact hr (e.symm.injective (he.trans (map_zero e.symm).symm))
  have hp : J ≠ (F a).set := by
    intro h
    have hh : (e (1 : (F a).Elem)).val ∈ I0.set := (memJ 1).1 (h ▸ (1 : (F a).Elem).prop)
    rw [map_one] at hh
    obtain ⟨q, -, hq, -⟩ := split_quotient hb
    have he := (hq 1).2 hh
    rw [map_one] at he
    have hz := congrArg (fun x : (P b).Elem => x.val (delta (1, 1)) (1, 1)) he
    change (delta (1, 1) : L2 (G × G)) (1, 1) = 0 at hz
    simp [delta_coord] at hz
  have h := ((ideals_F ha J).1 hJ).resolve_left hn
  rw [← memJ, h.resolve_right hp]

private theorem split_embed {a : ℝ} (q : (F a).Elem →⋆ₐ[ℂ] (P a).Elem)
    (hq : ∀ x (k : I0.Elem) (p : (P a).Elem),
      x.val = k.val + amplifyP p.val → q x = p) (p : (P a).Elem) :
    q (embedP a p) = p :=
  hq _ 0 _ (by change amplifyP p.val = 0 + amplifyP p.val; rw [zero_add])

private theorem induced_bijective {t : ℝ} (ht : t ∈ Set.Ico 0 1)
    (e : (F 0).Elem ≃⋆ₐ[ℂ] (F t).Elem)
    (q : (F t).Elem →⋆ₐ[ℂ] (P t).Elem) (hs : Function.Surjective q)
    (hk : ∀ x, q x = 0 ↔ x.val ∈ I0.set) :
    Function.Bijective (q.comp (e.toStarAlgHom.comp (embedP 0))) := by
  have h0 : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  let f := q.comp (e.toStarAlgHom.comp (embedP 0))
  have hzero (p : (P 0).Elem) (hp : f p = 0) : p = 0 := by
    obtain ⟨q0, -, hk0, hs0, -⟩ := split_quotient h0
    have h := (transported_ideal h0 ht e (embedP 0 p)).1 ((hk _).1 hp)
    rw [← split_embed q0 hs0 p]
    exact (hk0 _).2 h
  refine ⟨?_, ?_⟩
  · intro p y h
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub, h, sub_self]
  · intro y
    obtain ⟨x, hx⟩ := hs y
    obtain ⟨⟨k, p⟩, hp, -⟩ := decomposition h0 (e.symm x)
    let k0 : (F 0).Elem := ⟨k.val, I0_ideal 0 |>.2.1 k.property⟩
    have hsum : e.symm x = k0 + embedP 0 p := Subtype.ext hp
    have he := congrArg e hsum
    rw [StarAlgEquiv.apply_symm_apply] at he
    change x = e.toStarAlgHom (k0 + embedP 0 p) at he
    rw [map_add] at he
    have hz : q (e k0) = 0 := (hk _).2 ((transported_ideal h0 ht e k0).2 k.property)
    refine ⟨p, ?_⟩
    change q (e (embedP 0 p)) = y
    calc
      _ = q (e k0 + e (embedP 0 p)) := by rw [map_add, hz, zero_add]
      _ = y := (congrArg q he.symm).trans hx

private def commutingAlgebra (a : ℝ) : Alg HIndex :=
  ⟨StarSubalgebra.centralizer ℂ (F a).set, Set.isClosed_centralizer _⟩

private theorem commute_of_mem {a : ℝ} (x : (F a).Elem) (z : (commutingAlgebra a).Elem) :
    Commute x.val z.val :=
  ((StarSubalgebra.mem_centralizer_iff ℂ).1 z.property _ x.property).1

private theorem matrixUnit_mul_p3 {ι : Type*} [DecidableEq ι] (i j k l : ι) :
    matrixUnit i j * matrixUnit k l = if j = k then matrixUnit i l else 0 := by
  ext1 x
  by_cases h : j = k
  · subst k
    simp [mul_apply_eq_comp, matrixUnit_apply, delta_coord]
  · simp [mul_apply_eq_comp, matrixUnit_apply, delta_coord, h, Ne.symm h]

private theorem matrixUnit_star_p3 {ι : Type*} (i j : ι) :
    star (matrixUnit i j) = matrixUnit j i :=
  InnerProductSpace.adjoint_rankOne _ _

private theorem tensor_commuting_sum {a : ℝ} {J : Type*} [Fintype J] [DecidableEq J]
    (e : J → J → (F a).Elem)
    (hmul : ∀ i j k l, e i j * e k l = if j = k then e i l else 0)
    (hstar : ∀ i j, star (e i j) = e j i) :
    ∃ T : CStarMatrix J J (commutingAlgebra a).Elem →⋆ₙₐ[ℂ] B HIndex,
      ∀ M, T M = ∑ i, ∑ j, (e i j).val * (M i j).val := by
  let f (M : CStarMatrix J J (commutingAlgebra a).Elem) :=
    ∑ i, ∑ j, (e i j).val * (M i j).val
  have hprod (i j k l : J) (z w : (commutingAlgebra a).Elem) :
      ((e i j).val * z.val) * ((e k l).val * w.val) =
        if j = k then (e i l).val * (z.val * w.val) else 0 := by
    calc
      _ = ((e i j).val * (e k l).val) * (z.val * w.val) := by
        rw [mul_assoc, ← mul_assoc z.val, ← (commute_of_mem (e k l) z).eq]
        simp only [mul_assoc]
      _ = _ := by
        have h := congrArg Subtype.val (hmul i j k l)
        by_cases hj : j = k
        · rw [ite_eq_left hj] at h ⊢
          rw [show (e i j).val * (e k l).val = (e i l).val from h]
        · rw [ite_eq_right hj] at h ⊢
          rw [show (e i j).val * (e k l).val = 0 from h, zero_mul]
  refine ⟨{
    toFun := f
    map_zero' := ?_
    map_add' := ?_
    map_smul' := ?_
    map_mul' := ?_
    map_star' := ?_ }, fun _ => rfl⟩
  · intro c M
    simp only [f, CStarMatrix.smul_apply, SetLike.val_smul, mul_smul_comm, Finset.smul_sum,
      MonoidHom.id_apply]
  · simp [f]
  · intro M N
    simp only [f, CStarMatrix.add_apply, AddMemClass.coe_add, mul_add, Finset.sum_add_distrib]
  · intro M N
    have hcollapse (i j : J) :
        (∑ k, ∑ l, if j = k then (e i l).val * ((M i j).val * (N k l).val) else 0) =
          ∑ l, (e i l).val * ((M i j).val * (N j l).val) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hL : f (M * N) =
        ∑ i, ∑ l, ∑ j, (e i l).val * ((M i j).val * (N j l).val) := by
      simp only [f, CStarMatrix.mul_apply, AddSubmonoidClass.coe_finsetSum,
        MulMemClass.coe_mul, Finset.mul_sum]
    have hR : f M * f N =
        ∑ i, ∑ j, ∑ k, ∑ l, if j = k then (e i l).val * ((M i j).val * (N k l).val)
          else 0 := by
      simp only [f]
      simp_rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, hprod]
    rw [hL, hR]
    simp only [hcollapse]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  · intro M
    simp only [f, CStarMatrix.star_apply, StarMemClass.coe_star, star_sum, star_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have he := congrArg Subtype.val (hstar i j)
    change star (e i j).val = (e j i).val at he
    rw [he]
    exact (commute_of_mem (e j i) (star (M i j))).eq

private def absorbIndex : Equiv.Perm HIndex where
  toFun x := (x.2.1⁻¹ * x.1, x.2)
  invFun x := (x.2.1 * x.1, x.2)
  left_inv := by rintro ⟨a, b, k⟩; simp
  right_inv := by rintro ⟨a, b, k⟩; simp

private theorem absorb_amplify (p : (P 0).Elem) :
    conjEquiv absorbIndex (amplifyP p.val) = rightLeg G (leftLeg ℕ (sigmaP p).val) := by
  classical
  apply coeff_ext
  intro x y
  obtain ⟨⟨a, b, k⟩, rfl⟩ := absorbIndex.surjective x
  obtain ⟨⟨c, d, l⟩, rfl⟩ := absorbIndex.surjective y
  rw [conj_coeff_split]
  change conjEquiv (Equiv.prodAssoc G G ℕ) (leftLeg ℕ p.val)
    (delta ((Equiv.prodAssoc G G ℕ) ((a, b), k))) ((Equiv.prodAssoc G G ℕ) ((c, d), l)) =
      rightLeg G (leftLeg ℕ (sigmaP p).val) (delta (b⁻¹ * a, (b, k))) (d⁻¹ * c, (d, l))
  rw [conj_coeff_split, left_coeff, right_coeff, left_coeff]
  have h := conj_coeff_split absorptionPerm p.val (a, b) (c, d)
  rw [absorption_conj] at h
  change rightLeg G (sigmaP p).val (delta (b⁻¹ * a, b)) (d⁻¹ * c, d) = _ at h
  rw [right_coeff] at h
  rw [← h]
  split_ifs <;> rfl

private def gammaUnit (i j : KIndex) : B HIndex :=
  (conjEquiv absorbIndex).symm (rightLeg G (matrixUnit i j))

private theorem gammaUnit_eq (i j : KIndex) :
    gammaUnit i j = (leftReg G (i.1 * j.1⁻¹)).val ⊗ₒ matrixUnit i j := by
  classical
  apply coeff_ext
  rintro ⟨a,k⟩ ⟨b,l⟩
  have h := conj_coeff_split absorbIndex (gammaUnit i j) (a,k) (b,l)
  rw [show conjEquiv absorbIndex (gammaUnit i j) = rightLeg G (matrixUnit i j) from
    (conjEquiv absorbIndex).apply_symm_apply _] at h
  rw [← h]
  change rightLeg G (matrixUnit i j) (delta (k.1⁻¹ * a,k)) (l.1⁻¹ * b,l) = _
  rw [right_coeff, tensor_coeff, left_regular_delta]
  by_cases hk : k = j <;> by_cases hl : l = i
  · subst k l
    have he : j.1⁻¹ * a = i.1⁻¹ * b ↔ i.1 * j.1⁻¹ * a = b := by
      rw [mul_assoc, eq_inv_mul_iff_mul_eq]
    simp [matrixUnit_apply, delta_coord, he]
  all_goals simp [matrixUnit_apply, delta_coord, hk, hl, Ne.symm, eq_comm]

private theorem gammaUnit_mul [DecidableEq KIndex] (i j k l : KIndex) :
    gammaUnit i j * gammaUnit k l = if j = k then gammaUnit i l else 0 := by
  let v := (conjEquiv absorbIndex).symm.toStarAlgHom.comp (rightHom G)
  change v (matrixUnit i j) * v (matrixUnit k l) = _
  rw [← map_mul, matrixUnit_mul_p3]
  split_ifs
  · rfl
  · exact map_zero v

private theorem gammaUnit_star (i j : KIndex) : star (gammaUnit i j) = gammaUnit j i := by
  let v := (conjEquiv absorbIndex).symm.toStarAlgHom.comp (rightHom G)
  change star (v (matrixUnit i j)) = v (matrixUnit j i)
  rw [← map_star, matrixUnit_star_p3]

private theorem gammaUnit_mem (i j : KIndex) : gammaUnit i j ∈ I0.set := by
  rw [gammaUnit_eq]
  exact tensor_mem_spatialIdeal (mem_cstarGen ⟨_, rfl⟩) (matrixUnit_mem_compact i j)

private def finiteCut (S : Finset KIndex) : B HIndex := rightLeg G (cutoff S)

private theorem finiteCut_sum (S : Finset KIndex) :
    finiteCut S = ∑ i : S, gammaUnit i.val i.val := by
  rw [finiteCut, cutoff]
  change rightHom G (∑ i ∈ S, matrixUnit i i) = _
  rw [map_sum, ← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro i _
  rw [gammaUnit_eq, mul_inv_cancel, map_one]
  exact right_eq_tensor _

private theorem finiteCut_mem (S : Finset KIndex) : finiteCut S ∈ I0.set := by
  rw [finiteCut_sum]
  exact I0.alg.sum_mem fun i _ => gammaUnit_mem i.val i.val

private theorem finiteCut_compress (S : Finset KIndex) (p : (P 0).Elem) :
    finiteCut S * amplifyP p.val * finiteCut S =
      ∑ i : S, ∑ j : S,
        (leftLeg ℕ (sigmaP p).val (delta j.val) i.val) • gammaUnit i.val j.val := by
  apply (conjEquiv absorbIndex).injective
  have hG (i j : KIndex) :
      conjEquiv absorbIndex (gammaUnit i j) = rightHom G (matrixUnit i j) :=
    (conjEquiv absorbIndex).apply_symm_apply _
  have hS : conjEquiv absorbIndex (finiteCut S) = rightHom G (cutoff S) := by
    rw [finiteCut_sum]
    change (conjEquiv absorbIndex).toStarAlgHom (∑ i : S, gammaUnit i.val i.val) = _
    simp only [map_sum, show ∀ i : S, (conjEquiv absorbIndex).toStarAlgHom
      (gammaUnit i.val i.val) = rightHom G (matrixUnit i.val i.val) from fun i => hG _ _]
    exact (Finset.sum_coe_sort S (fun i => rightHom G (matrixUnit i i))).trans
      (map_sum (rightHom G) (fun i => matrixUnit i i) S).symm
  change (conjEquiv absorbIndex).toStarAlgHom (_ * _ * _) =
    (conjEquiv absorbIndex).toStarAlgHom (∑ i : S, ∑ j : S, _)
  simp only [map_mul, map_sum, map_smul]
  change conjEquiv absorbIndex (finiteCut S) * conjEquiv absorbIndex (amplifyP p.val) *
    conjEquiv absorbIndex (finiteCut S) = ∑ i : S, ∑ j : S,
      _ • conjEquiv absorbIndex (gammaUnit i.val j.val)
  rw [hS, absorb_amplify]
  simp only [hG]
  change rightHom G (cutoff S) * rightHom G (leftLeg ℕ (sigmaP p).val) *
    rightHom G (cutoff S) = _
  simp only [← map_mul, ← map_smul, ← map_sum]
  congr 1
  rw [cutoff, ← Finset.sum_coe_sort]
  simp only [Finset.sum_mul, Finset.mul_sum, matrixUnit_sandwich]
  exact Finset.sum_comm

private def cutIn (a : ℝ) (S : Finset KIndex) : (F a).Elem :=
  ⟨finiteCut S, (I0_ideal a).2.1 (finiteCut_mem S)⟩

private theorem norm_finiteCut_le (S : Finset KIndex) : ‖finiteCut S‖ ≤ 1 := by
  classical
  have hc : ‖cutoff S‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun i => by
      rw [cutoff_coord]
      split <;> simp
  rw [finiteCut, right_eq_tensor, tensor_norm]
  exact (mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans hc

private theorem cut_left_tendsto {x : B HIndex} (hx : x ∈ I0.set) :
    Tendsto (fun S => finiteCut S * x) atTop (𝓝 x) := by
  have hC : IsClosed {y : B HIndex | Tendsto (fun S => finiteCut S * y) atTop (𝓝 y)} := by
    apply Equicontinuous.isClosed_setOfPred_tendsto _ continuous_id
    apply UniformEquicontinuous.equicontinuous
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    refine ⟨ε, hε, fun y z hyz S => ?_⟩
    rw [dist_eq_norm, ← mul_sub]
    exact ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (norm_finiteCut_le S))).trans_lt (by simpa only [dist_eq_norm] using hyz)
  apply closure_minimal _ hC ((spatialIdeal_dense A (compactOps KIndex)).le hx)
  intro y hy
  refine Submodule.span_induction (p := fun y _ => Tendsto (fun S => finiteCut S * y) atTop (𝓝 y))
    ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨a, -, b, hb, rfl⟩
    have h := ((tensorRight a).continuous.tendsto b).comp
      (cutoff_compact_tendsto b ((mem_compactOps b).1 hb))
    change Tendsto (fun S : Finset KIndex => a ⊗ₒ (cutoff S * b)) atTop (𝓝 (a ⊗ₒ b)) at h
    simpa only [finiteCut, right_eq_tensor, tensor_mul, one_mul] using h
  · simpa only [mul_zero] using
      (tendsto_const_nhds (f := (atTop : Filter (Finset KIndex))) (x := (0 : B HIndex)))
  · intro y z _ _ hy hz
    simpa only [mul_add] using hy.add hz
  · intro c y _ hy
    simpa only [mul_smul_comm] using hy.const_smul c

private def cutImage {t : ℝ} (e : (F 0).Elem ≃⋆ₐ[ℂ] (F t).Elem)
    (S : Finset KIndex) : B HIndex := (e (cutIn 0 S)).val

private theorem norm_cutImage_le {t : ℝ} (e : (F 0).Elem ≃⋆ₐ[ℂ] (F t).Elem)
    (S : Finset KIndex) : ‖cutImage e S‖ ≤ 1 :=
  (StarAlgEquiv.norm_map e (cutIn 0 S)).le.trans (norm_finiteCut_le S)

private theorem cutImage_tendsto {t : ℝ} (ht : t ∈ Set.Ico 0 1)
    (e : (F 0).Elem ≃⋆ₐ[ℂ] (F t).Elem) (x : L2 HIndex) :
    Tendsto (fun S => cutImage e S x) atTop (𝓝 x) := by
  have h0 : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, zero_lt_one⟩
  have hC : IsClosed {y : L2 HIndex | Tendsto (fun S => cutImage e S y) atTop (𝓝 y)} := by
    apply Equicontinuous.isClosed_setOfPred_tendsto _ continuous_id
    apply UniformEquicontinuous.equicontinuous
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    refine ⟨ε, hε, fun y z hyz S => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    exact (((cutImage e S).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (norm_cutImage_le e S))).trans_lt (by simpa only [dist_eq_norm] using hyz)
  have hδ (p : HIndex) : Tendsto (fun S => cutImage e S (delta p)) atTop (𝓝 (delta p)) := by
    have hm : rightLeg G (matrixUnit p.2 p.2) ∈ I0.set := by
      rw [right_eq_tensor]
      exact tensor_mem_spatialIdeal A.alg.one_mem (matrixUnit_mem_compact _ _)
    let r : (F t).Elem := ⟨_, (I0_ideal t).2.1 hm⟩
    have hr : r.val (delta p) = delta p := by
      obtain ⟨a, j⟩ := p
      change rightLeg G (matrixUnit j j) (delta (a, j)) = _
      rw [right_eq_tensor, right_matrixUnit_basis, ite_eq_left rfl]
    let k := e.symm r
    have hk : k.val ∈ I0.set := (transported_ideal h0 ht e k).1 (by
      change (e (e.symm r)).val ∈ I0.set
      rw [e.apply_symm_apply]
      exact hm)
    have h : Tendsto (fun S => cutIn 0 S * k) atTop (𝓝 k) := by
      apply tendsto_subtype_rng.2
      exact cut_left_tendsto hk
    have he := (AddMonoidHomClass.isometry_of_norm e (StarAlgEquiv.norm_map e)).continuous
    have h' := ((continuous_subtype_val.comp he).tendsto k).comp h
    have hh : Tendsto (fun S => cutImage e S * r.val) atTop (𝓝 r.val) := by
      have hmul (S : Finset KIndex) : e (cutIn 0 S * k) = e (cutIn 0 S) * e k :=
        map_mul e.toStarAlgHom _ _
      simpa only [Function.comp_def, hmul, MulMemClass.coe_mul, k, e.apply_symm_apply,
        cutImage] using h'
    have hev : Continuous (fun T : B HIndex => T (delta p)) :=
      ContinuousLinearMap.apply ℂ (L2 HIndex) (delta p) |>.continuous
    simpa only [Function.comp_def, mul_apply_eq_comp, hr] using (hev.tendsto r.val).comp hh
  apply hC.mem_of_tendsto (cutoff_tendsto x)
  apply Eventually.of_forall
  intro S
  change Tendsto (fun U => cutImage e U (cutoff S x)) atTop (𝓝 (cutoff S x))
  rw [cutoff_apply]
  simp only [map_sum, map_smul]
  exact tendsto_finsetSum _ (fun i _ => (hδ i).const_smul (x i))

private theorem norm_of_cutImage {t : ℝ} (ht : t ∈ Set.Ico 0 1)
    (e : (F 0).Elem ≃⋆ₐ[ℂ] (F t).Elem) (b : B HIndex) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ S, ‖cutImage e S * b * cutImage e S‖ ≤ C) : ‖b‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  have h₁ := (b.continuous.tendsto x).comp (cutImage_tendsto ht e x)
  have h₂ := cutImage_tendsto ht e (b x)
  have hlim : Tendsto (fun S => cutImage e S (b (cutImage e S x))) atTop (𝓝 (b x)) := by
    rw [Metric.tendsto_nhds] at h₁ h₂ ⊢
    intro ε hε
    filter_upwards [h₁ (ε / 2) (by positivity), h₂ (ε / 2) (by positivity)] with S h₁ h₂
    have hd : dist (cutImage e S (b (cutImage e S x))) (cutImage e S (b x)) < ε / 2 := by
      rw [dist_eq_norm, ← map_sub]
      exact (((cutImage e S).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
        (norm_cutImage_le e S))).trans_lt (by simpa only [Function.comp_def, dist_eq_norm] using h₁)
    exact (dist_triangle _ (cutImage e S (b x)) _).trans_lt (by linarith)
  apply le_of_tendsto hlim.norm
  exact Eventually.of_forall fun S => ((cutImage e S * b * cutImage e S).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (h S) (norm_nonneg x))

private theorem tensor_flip {ι κ : Type*} (a : B ι) (b : B κ) :
    conjEquiv (Equiv.prodComm ι κ) (a ⊗ₒ b) = b ⊗ₒ a := by
  apply coeff_ext
  rintro ⟨k, i⟩ ⟨l, j⟩
  change conjEquiv (Equiv.prodComm ι κ) (a ⊗ₒ b)
    (delta ((Equiv.prodComm ι κ) (i, k))) ((Equiv.prodComm ι κ) (j, l)) = _
  rw [conj_coeff_split, tensor_coeff, tensor_coeff, mul_comm]

private theorem norm_tensor_flip {ι κ : Type*} {m : ℕ} (a : Fin m → B ι) (b : Fin m → B κ) :
    ‖∑ i, a i ⊗ₒ b i‖ = ‖∑ i, b i ⊗ₒ a i‖ := by
  let u := conjEquiv (Equiv.prodComm ι κ)
  have h : u (∑ i, a i ⊗ₒ b i) = ∑ i, b i ⊗ₒ a i := by
    change u.toStarAlgHom (∑ i, a i ⊗ₒ b i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => tensor_flip _ _
  rw [← h, StarAlgEquiv.norm_map]

private theorem finite_bound {t : ℝ} (e : (F 0).Elem ≃⋆ₐ[ℂ] (F t).Elem) {m : ℕ}
    (p : Fin m → (P 0).Elem) (z : Fin m → (commutingAlgebra t).Elem) (S : Finset KIndex) :
    ‖cutImage e S * (∑ r, (e (embedP 0 (p r))).val * (z r).val) * cutImage e S‖ ≤
      ‖∑ r, (p r).val ⊗ₒ (z r).val‖ := by
  classical
  let E := (F t).alg.subtype.comp e.toStarAlgHom
  let g₀ (i j : S) : (F 0).Elem := ⟨gammaUnit i.val j.val,
    (I0_ideal 0).2.1 (gammaUnit_mem i.val j.val)⟩
  let g (i j : S) := e.toStarAlgHom (g₀ i j)
  have hmul (i j k l : S) : g i j * g k l = if j = k then g i l else 0 := by
    change e.toStarAlgHom (g₀ i j) * e.toStarAlgHom (g₀ k l) = _
    have hh : g₀ i j * g₀ k l = if j = k then g₀ i l else 0 := by
      apply Subtype.ext
      by_cases h : j = k
      · subst k
        simpa [g₀, gammaUnit_mul]
      · have h' : j.val ≠ k.val := fun hk => h (Subtype.ext hk)
        simp [g₀, gammaUnit_mul, h, h']
    rw [← map_mul, hh]
    split_ifs <;> simp [g]
  have hstar (i j : S) : star (g i j) = g j i := by
    change star (e.toStarAlgHom (g₀ i j)) = e.toStarAlgHom (g₀ j i)
    rw [← map_star]
    congr 1
    exact Subtype.ext (gammaUnit_star _ _)
  obtain ⟨f, hf⟩ := tensor_commuting_sum g hmul hstar
  let b (r : Fin m) := leftLeg ℕ (sigmaP (p r)).val
  let c (r : Fin m) (i j : S) : ℂ := b r (delta j.val) i.val
  let M : CStarMatrix S S (commutingAlgebra t).Elem :=
    CStarMatrix.ofMatrix fun i j => ∑ r, c r i j • z r
  have hentry (i j : S) : (M i j).val = ∑ r, c r i j • (z r).val := by
    change (∑ r, c r i j • z r).val = _
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
  have hcomp (r : Fin m) : cutImage e S * (e (embedP 0 (p r))).val * cutImage e S =
      ∑ i : S, ∑ j : S, c r i j • (g i j).val := by
    have hh : cutIn 0 S * embedP 0 (p r) * cutIn 0 S =
        ∑ i : S, ∑ j : S, c r i j • g₀ i j := by
      apply Subtype.ext
      change finiteCut S * amplifyP (p r).val * finiteCut S =
        (∑ i : S, ∑ j : S, c r i j • g₀ i j).val
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, g₀, c, b] using
        (finiteCut_compress S (p r))
    have he := congrArg E hh
    change E (cutIn 0 S) * E (embedP 0 (p r)) * E (cutIn 0 S) =
      ∑ i : S, ∑ j : S, c r i j • E (g₀ i j)
    simpa only [map_mul, map_sum, map_smul] using he
  have hEq :
      cutImage e S * (∑ r, (e (embedP 0 (p r))).val * (z r).val) * cutImage e S =
        f M := by
    calc
      _ = ∑ r, (cutImage e S * (e (embedP 0 (p r))).val * cutImage e S) * (z r).val := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r _
        have hcomm : cutImage e S * (z r).val = (z r).val * cutImage e S :=
          (commute_of_mem (e (cutIn 0 S)) (z r)).eq
        simp only [mul_assoc]
        rw [hcomm]
      _ = f M := by
        rw [hf]
        simp only [hcomp, hentry, Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
  let D := commutingAlgebra t
  let _ : PartialOrder D.Elem := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing D.Elem := CStarAlgebra.spectralOrderedRing _
  let incl := D.alg.subtype.toNonUnitalStarAlgHom
  have hmap : CStarMatrix.mapₙₐ incl M =
      CStarMatrix.ofMatrix (fun i j : S => ∑ r, c r i j • (z r).val) := by
    apply CStarMatrix.ext
    intro i j
    change incl (∑ r, c r i j • z r) = _
    simp only [map_sum, map_smul]
    rfl
  let σ := (leftLegHom G ℕ).comp (A.alg.subtype.comp sigmaP.toStarAlgHom)
  have hinj : Function.Injective σ :=
    left_injective.comp (Subtype.val_injective.comp sigmaP.injective)
  calc
    _ = ‖f M‖ := congrArg norm hEq
    _ ≤ ‖M‖ := NonUnitalStarAlgHom.norm_apply_le f M
    _ = ‖compress (∑ r, (z r).val ⊗ₒ b r) S‖ := by
      rw [compress_tensor_sum]
      change ‖M‖ = ‖matrixRepresentation HIndex S
        (CStarMatrix.ofMatrix (fun i j : S => ∑ r, c r i j • (z r).val))‖
      rw [← hmap, norm_matrix_image incl Subtype.val_injective]
    _ ≤ ‖∑ r, (z r).val ⊗ₒ b r‖ := norm_compress_le _ _
    _ = ‖∑ r, b r ⊗ₒ (z r).val‖ := norm_tensor_flip _ _
    _ = _ := spatial_rep_norm (P 0) σ hinj p (fun r => (z r).val)

private theorem transported_bound {t : ℝ} (ht : t ∈ Set.Ico 0 1)
    (e : (F 0).Elem ≃⋆ₐ[ℂ] (F t).Elem) {m : ℕ}
    (p : Fin m → (P 0).Elem) (z : Fin m → (commutingAlgebra t).Elem) :
    ‖∑ r, (e (embedP 0 (p r))).val * (z r).val‖ ≤ ‖∑ r, (p r).val ⊗ₒ (z r).val‖ :=
  norm_of_cutImage ht e _ (norm_nonneg _) (finite_bound e p z)

private theorem unassoc_amplify (x : B (G × G)) :
    unassoc (amplifyP x) = leftLeg ℕ x :=
  (conjEquiv (Equiv.prodAssoc G G ℕ)).symm_apply_apply _

private theorem lift_z (i : ℕ) :
    amplifyP (leftLeg G (rightReg G (s i)).val) = leftLeg KIndex (rightReg G (s i)).val := by
  let a := (rightReg G (s i)).val
  have hone : (1 : B G) ⊗ₒ (1 : B ℕ) = (1 : B KIndex) :=
    (tensor_one_split _).trans (map_one (leftLegHom G ℕ))
  have h := reindex_tensor_assoc a (1 : B G) (1 : B ℕ)
  rw [hone, tensor_one_split (κ := G) a] at h
  apply unassoc.injective
  change unassoc (amplifyP (leftLeg G a)) = unassoc (leftLeg KIndex a)
  rw [unassoc_amplify, ← tensor_one_split (κ := ℕ), ← tensor_one_split (κ := KIndex)]
  exact h.symm

private theorem lift_z_mem {t : ℝ} (ht : t ∈ Set.Ico 0 1) (i : ℕ) :
    amplifyP (leftLeg G (rightReg G (s i)).val) ∈ (commutingAlgebra t).set := by
  have h : (rightReg G (s i)).val ∈ commutant (Set.range (fun g => (leftReg G g).val)) := by
    rintro _ ⟨g, rfl⟩
    show Commute (leftReg G g).val (rightReg G (s i)).val
    apply coeff_ext
    intro x y
    simp [mul_apply_eq_comp, left_regular_delta, right_regular_delta, mul_assoc]
  have hc : amplifyP (leftLeg G (rightReg G (s i)).val) ∈ commutant (F t).set := by
    rw [(commutant_F ht).1, lift_z]
    exact ⟨_, h, rfl⟩
  apply (StarSubalgebra.mem_centralizer_iff ℂ).2
  intro g hg
  exact ⟨hc g hg, hc (star g) (star_mem hg)⟩

private theorem scalar_mem (y : B (G × G)) (k : StabIdeal.Elem) :
    leftLeg ℕ y + k.val ∈ (scalarExtension (G × G)).set :=
  (scalarExtension (G × G)).alg.add_mem (mem_cstarGen (Or.inl ⟨y, rfl⟩))
    (mem_cstarGen (Or.inr k.property))

/-- Proposition 3.3. -/
theorem F_not_iso {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : ¬ IsIso (F 0) (F t) := by
  classical
  rintro ⟨e⟩
  have ht' : t ∈ Set.Ico 0 1 := ⟨ht.1.le, ht.2⟩
  obtain ⟨q, hq, hk, hsplit, -⟩ := split_quotient ht'
  let θ := StarAlgEquiv.ofBijective (q.comp (e.toStarAlgHom.comp (embedP 0)))
    (induced_bijective ht' e q hq hk)
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / t ^ 2)
  obtain ⟨hmem, hlo, hgap, hhi⟩ := deformed_norm ℕ ht m hm
  let y (i : Fin m) : (P t).Elem := ⟨generator t (s i.val), (hmem i).1⟩
  let p (i : Fin m) := θ.symm (y i)
  let w (i : Fin m) := leftLeg G (rightReg G (s i.val)).val
  let z (i : Fin m) : (commutingAlgebra t).Elem := ⟨amplifyP (w i), lift_z_mem ht' i.val⟩
  have hp (i : Fin m) : q (e (embedP 0 (p i))) = y i := θ.apply_symm_apply (y i)
  have hspatial :
      ‖∑ i, (p i).val ⊗ₒ (z i).val‖ = ‖∑ i, (y i).val ⊗ₒ zGen ℕ i.val‖ := by
    have hy (i : Fin m) : ((P t).alg.subtype.comp θ.toStarAlgHom) (p i) = (y i).val :=
      congrArg Subtype.val (θ.apply_symm_apply (y i))
    have hnorm := spatial_rep_norm (P 0) ((P t).alg.subtype.comp θ.toStarAlgHom)
      (Subtype.val_injective.comp θ.injective) p (fun i => (z i).val)
    simp only [hy] at hnorm
    rw [← hnorm]
    let u := conjEquiv ((Equiv.refl (G × G)).prodCongr (Equiv.prodAssoc G G ℕ).symm)
    have hu : u (∑ i, (y i).val ⊗ₒ (z i).val) =
        ∑ i, (y i).val ⊗ₒ zGen ℕ i.val := by
      change u.toStarAlgHom (∑ i, (y i).val ⊗ₒ (z i).val) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      change u ((y i).val ⊗ₒ amplifyP (w i)) = _
      rw [show u ((y i).val ⊗ₒ amplifyP (w i)) = (y i).val ⊗ₒ
        conjEquiv (Equiv.prodAssoc G G ℕ).symm (amplifyP (w i)) from
          reindex_right_tensor (Equiv.prodAssoc G G ℕ).symm _ _]
      congr 1
      apply coeff_ext
      intro a b
      have h := conj_coeff_split (Equiv.prodAssoc G G ℕ).symm (amplifyP (w i))
        ((Equiv.prodAssoc G G ℕ) a) ((Equiv.prodAssoc G G ℕ) b)
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, amplifyP, conj_coeff_split] at h
      exact h
    rw [← hu, StarAlgEquiv.norm_map]
  obtain ⟨χ, -, hχ⟩ := scalar_quotient (G × G)
  let E := scalarExtension (G × G)
  have hX (i : Fin m) : ∃ X : E.Elem,
      X.val = unassoc (e (embedP 0 (p i))).val ∧ χ X = (y i).val := by
    let x := e (embedP 0 (p i))
    obtain ⟨⟨k, r⟩, hx, -⟩ := decomposition ht' x
    have hr : r = y i := (hsplit x k r hx).symm.trans (hp i)
    subst r
    let j : StabIdeal.Elem := ⟨unassoc k.val, unassoc_I0_mem k.property⟩
    refine ⟨⟨_, scalar_mem (y i).val j⟩, ?_, hχ _ _ _⟩
    change leftLeg ℕ (y i).val + unassoc k.val = unassoc x.val
    rw [hx]
    change _ = unassoc.toStarAlgHom (k.val + amplifyP (y i).val)
    rw [map_add]
    change _ = unassoc k.val + unassoc (amplifyP (y i).val)
    rw [unassoc_amplify, add_comm]
  choose X hXval hXχ using hX
  let Z (i : Fin m) : E.Elem := ⟨leftLeg ℕ (w i), mem_cstarGen (Or.inl ⟨w i, rfl⟩)⟩
  have hZχ (i : Fin m) : χ (Z i) = w i := by
    have h := hχ (w i) 0 (scalar_mem (w i) 0)
    simpa only [show (0 : StabIdeal.Elem).val = 0 from rfl, add_zero] using h
  have hleft :
      ‖∑ i, leftLeg ℕ (y i).val * zGen ℕ i.val‖ =
        ‖χ (∑ i, X i * Z i)‖ := by
    let f := leftLegHom (G × G) ℕ
    have h : f (χ (∑ i, X i * Z i)) = ∑ i, leftLeg ℕ (y i).val * zGen ℕ i.val := by
      simp only [map_sum, map_mul, hXχ, hZχ]
      rfl
    rw [← h]
    exact (left_norm _)
  have hright : ‖(∑ i, X i * Z i : E.Elem)‖ =
      ‖∑ i, (e (embedP 0 (p i))).val * (z i).val‖ := by
    let u := unassoc.toStarAlgHom
    have h : (∑ i, X i * Z i : E.Elem).val =
        u (∑ i, (e (embedP 0 (p i))).val * (z i).val) := by
      simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, map_sum, map_mul, hXval]
      apply Finset.sum_congr rfl
      intro i _
      change unassoc (e (embedP 0 (p i))).val * leftLeg ℕ (w i) =
        unassoc (e (embedP 0 (p i))).val * unassoc (amplifyP (w i))
      rw [unassoc_amplify]
    change ‖(∑ i, X i * Z i : E.Elem).val‖ = _
    rw [h]
    exact unassoc_norm _
  let _ : PartialOrder E.Elem := CStarAlgebra.spectralOrder _
  let _ : StarOrderedRing E.Elem := CStarAlgebra.spectralOrderedRing _
  have hcontract := NonUnitalStarAlgHom.norm_apply_le χ.toNonUnitalStarAlgHom
    (∑ i, X i * Z i)
  change (m : ℝ) * t ≤ ‖∑ i, leftLeg ℕ (y i).val * zGen ℕ i.val‖ at hlo
  change ‖∑ i, (y i).val ⊗ₒ zGen ℕ i.val‖ ≤ 2 * Real.sqrt m at hhi
  rw [hleft] at hlo
  change ‖χ (∑ i, X i * Z i)‖ ≤ ‖(∑ i, X i * Z i : E.Elem)‖ at hcontract
  rw [hright] at hcontract
  exact (not_lt_of_ge (hlo.trans (hcontract.trans
    ((transported_bound ht' e p z).trans (hspatial.le.trans hhi))))) hgap

end CloseCStarAlgebras
