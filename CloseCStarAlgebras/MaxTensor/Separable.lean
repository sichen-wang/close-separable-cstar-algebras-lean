module

public import CloseCStarAlgebras.MaxTensor.Matrix

/-! # Countable models

For separable factors, a countable family of commuting pairs computes the maximal tensor norm.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

open scoped ENNReal CStarAlgebra Pointwise

private theorem op_ext {α : Type*} {T U : B α}
    (h : ∀ i j, T (delta i) j = U (delta i) j) : T = U := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  intro i
  ext1
  exact lp.ext (funext (h i))

private theorem bounded_range {α β : Type*} {U : α → B β} (h : UniformBound U) :
    BddAbove (Set.range fun i => ‖U i‖) := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, fun _ ⟨i, hi⟩ => hi ▸ hM i⟩

private def boundedFamily {α β : Type*} (U : α → B β) (h : UniformBound U) :
    lp (fun _ : α => B β) ∞ :=
  ⟨U, memℓp_infty (bounded_range h)⟩

local instance {β : Type*} [Nonempty β] : Nontrivial (L2 β) := by
  classical
  let i : β := Classical.choice inferInstance
  refine ⟨⟨delta i, 0, fun h => ?_⟩⟩
  have hi := congrArg (fun x : L2 β => x i) h
  simp [delta] at hi

private def diagonal {α β : Type*} [Nonempty β] :
    lp (fun _ : α => B β) ∞ →⋆ₐ[ℂ] B (α × β) := by
  classical
  let h (U : lp (fun _ : α => B β) ∞) : UniformBound (fun i => U i) :=
    ⟨‖U‖, lp.norm_apply_le_norm ENNReal.top_ne_zero U⟩
  let D (U : lp (fun _ : α => B β) ∞) := blockDiag (fun i => U i) (h U)
  have coeff (U : lp (fun _ : α => B β) ∞) (i j : α) (k l : β) :
      D U (delta (i,k)) (j,l) = if i = j then U i (delta k) l else 0 :=
    (exists_blockDiag (fun i => U i) (h U)).choose_spec i k j l
  have one_coeff (i j : α) (k l : β) :
      delta (i,k) (j,l) = if i = j then delta k l else 0 := by
    by_cases hij : i = j
    · subst j
      by_cases hkl : k = l
      · subst l
        simp [delta]
      · simp [delta, hkl, Ne.symm hkl, Prod.mk.injEq, lp.single_apply_ne]
    · simp [delta, hij, Ne.symm hij, Prod.mk.injEq, lp.single_apply_ne]
  refine { toFun := D
           map_one' := ?_
           map_mul' := ?_
           map_zero' := ?_
           map_add' := ?_
           commutes' := ?_
           map_star' := ?_ }
  · apply op_ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    change D 1 (delta (i,k)) (j,l) = delta (i,k) (j,l)
    rw [coeff]
    exact (one_coeff i j k l).symm
  · intro U V
    exact (blockDiag_mul _ _ (h U) (h V) (h (U * V))).symm
  · apply op_ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    rw [coeff]
    split <;> rfl
  · intro U V
    apply op_ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    change D (U + V) (delta (i,k)) (j,l) = D U (delta (i,k)) (j,l) + D V (delta (i,k)) (j,l)
    rw [coeff, coeff, coeff]
    split <;> simp
  · intro z
    apply op_ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    rw [coeff, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change (if i = j then z * delta k l else 0) = z * delta (i,k) (j,l)
    rw [one_coeff]
    split <;> simp
  · intro U
    exact (blockDiag_star _ (h U) (h (star U))).symm

private theorem diagonal_norm {α β : Type*} [Nonempty β] (U : lp (fun _ : α => B β) ∞) :
    ‖diagonal U‖ = ‖U‖ :=
  norm_blockDiag (fun i => U i) ⟨‖U‖, lp.norm_apply_le_norm ENNReal.top_ne_zero U⟩

private theorem cstarGen_le {α : Type*} {X : Set (B α)} {A : StarSubalgebra ℂ (B α)}
    (hA : IsClosed (A : Set (B α))) (hX : X ⊆ A) : (cstarGen X).alg ≤ A :=
  StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le hX) hA

private theorem cstarGen_mem {α : Type*} {X : Set (B α)} {x : B α} (hx : x ∈ X) :
    x ∈ (cstarGen X).set :=
  subset_closure (StarAlgebra.subset_adjoin ℂ X hx)

private def genInclusion {α : Type*} (X : Set (B α)) :
    StarAlgebra.adjoin ℂ X →⋆ₐ[ℂ] (cstarGen X).Elem :=
  StarSubalgebra.inclusion (fun _ hx => subset_closure hx)

private theorem genInclusion_dense {α : Type*} (X : Set (B α)) :
    DenseRange (genInclusion X) := by
  intro x
  rw [closure_subtype]
  change x.val ∈ closure (Subtype.val '' Set.range (genInclusion X))
  convert (show x.val ∈ closure (StarAlgebra.adjoin ℂ X : Set (B α)) from x.property) using 2
  exact Set.ext fun z => ⟨by rintro ⟨y, ⟨a, rfl⟩, rfl⟩; exact a.property,
    fun hz => ⟨genInclusion X ⟨z,hz⟩, ⟨_, rfl⟩, rfl⟩⟩

private theorem cstarGen_relative {α : Type*} {X : Set (B α)}
    (D : StarSubalgebra ℂ (cstarGen X).Elem) (hD : IsClosed (D : Set (cstarGen X).Elem))
    (h : ∀ x (hx : x ∈ X), (⟨x,cstarGen_mem hx⟩ : (cstarGen X).Elem) ∈ D) :
    ∀ x, x ∈ D := by
  have hle : StarAlgebra.adjoin ℂ X ≤ D.map ((cstarGen X).alg.subtype) :=
    StarAlgebra.adjoin_le (fun x hx => ⟨_, h x hx, rfl⟩)
  intro x
  refine (genInclusion_dense X).induction_on x hD ?_
  intro y
  obtain ⟨z,hz,he⟩ := hle y.property
  exact (show z = genInclusion X y from Subtype.ext he) ▸ hz

private def familyLeg {α A : Type*} {ι κ : Type} {S : Alg ι} {C : Alg κ}
    [CStarAlgebra A] (π : α → A →⋆ₐ[ℂ] B (PairIndex S C)) :
    A →⋆ₐ[ℂ] lp (fun _ : α => B (PairIndex S C)) ∞ where
  toFun a := boundedFamily (fun p => π p a)
    ⟨‖a‖, fun p => NonUnitalStarAlgHom.norm_apply_le (π p) a⟩
  map_one' := lp.ext (funext fun p => map_one (π p))
  map_zero' := lp.ext (funext fun p => map_zero (π p))
  map_add' a b := lp.ext (funext fun p => map_add (π p) a b)
  map_mul' a b := lp.ext (funext fun p => map_mul (π p) a b)
  map_star' a := lp.ext (funext fun p => map_star (π p) a)
  commutes' z := lp.ext (funext fun p => (π p).commutes z)

variable {ι κ : Type} (S : Alg ι) (C : Alg κ)
variable [TopologicalSpace.SeparableSpace S.Elem] [TopologicalSpace.SeparableSpace C.Elem]
def normingPairs := (countable_norming_pairs S C).choose
instance : Countable (normingPairs S C) := (countable_norming_pairs S C).choose_spec.1
def separableMaxOp (a : S.Elem) (b : C.Elem) : B (↥(normingPairs S C) × PairIndex S C) :=
  blockDiag (fun p => p.val.first a * p.val.second b)
    (let ⟨M,hM⟩ := pair_bounded a b
     ⟨M, fun p => hM p.val⟩)
def separableMax := cstarGen {x | ∃ a b, x = separableMaxOp S C a b}
private def elementaryFamily {α : Type*} (p : α → Pairs S C) (a : S.Elem) (b : C.Elem) :
    lp (fun _ : α => B (PairIndex S C)) ∞ :=
  familyLeg (fun i => (p i).first) a * familyLeg (fun i => (p i).second) b

private theorem elementaryFamily_mul {α : Type*} (p : α → Pairs S C)
    (a c : S.Elem) (b d : C.Elem) :
    elementaryFamily S C p a b * elementaryFamily S C p c d =
      elementaryFamily S C p (a * c) (b * d) := by
  apply lp.ext
  funext i
  let q := p i
  change (q.first a * q.second b) * (q.first c * q.second d) =
    q.first (a * c) * q.second (b * d)
  rw [map_mul, map_mul]
  calc
    _ = (q.first a * (q.second b * q.first c)) * q.second d := by simp only [mul_assoc]
    _ = _ := by rw [← (q.commute c b).eq]; simp only [mul_assoc]

private theorem elementaryFamily_star {α : Type*} (p : α → Pairs S C)
    (a : S.Elem) (b : C.Elem) :
    star (elementaryFamily S C p a b) = elementaryFamily S C p (star a) (star b) := by
  apply lp.ext
  funext i
  let q := p i
  change star (q.first a * q.second b) = q.first (star a) * q.second (star b)
  rw [star_mul, ← map_star, ← map_star]
  exact (q.commute (star a) (star b)).eq.symm

private theorem elementaryFamily_smul {α : Type*} (p : α → Pairs S C)
    (z : ℂ) (a : S.Elem) (b : C.Elem) :
    z • elementaryFamily S C p a b = elementaryFamily S C p (z • a) b := by
  apply lp.ext
  funext i
  change z • ((p i).first a * (p i).second b) = (p i).first (z • a) * (p i).second b
  rw [map_smul, smul_mul_assoc]

private theorem maxOp_mul (a c : S.Elem) (b d : C.Elem) :
    maxOp a b * maxOp c d = maxOp (a * c) (b * d) := by
  change diagonal (elementaryFamily S C id a b) * diagonal (elementaryFamily S C id c d)
    = diagonal (elementaryFamily S C id (a * c) (b * d))
  rw [← map_mul, elementaryFamily_mul]

private theorem maxOp_star (a : S.Elem) (b : C.Elem) :
    star (maxOp a b) = maxOp (star a) (star b) := by
  change star (diagonal (elementaryFamily S C id a b)) =
    diagonal (elementaryFamily S C id (star a) (star b))
  rw [← map_star, elementaryFamily_star]

private theorem maxOp_smul (z : ℂ) (a : S.Elem) (b : C.Elem) :
    z • maxOp a b = maxOp (z • a) b := by
  change z • diagonal (elementaryFamily S C id a b) =
    diagonal (elementaryFamily S C id (z • a) b)
  rw [← map_smul, elementaryFamily_smul]

private theorem maxOp_one : maxOp (1 : S.Elem) (1 : C.Elem) = 1 := by
  change diagonal (elementaryFamily S C id 1 1) = 1
  rw [elementaryFamily, map_one, map_one]
  simpa only [map_mul, map_one, mul_one]

private def maxGenerators : Set (B (MaxIndex S C)) :=
  {x | ∃ a b, x = maxOp (S := S) (C := C) a b}

private theorem maxAdjoin_eq_span :
    ((StarAlgebra.adjoin ℂ (maxGenerators S C)).toSubalgebra.toSubmodule :
      Set (B (MaxIndex S C))) = (Submodule.span ℂ (maxGenerators S C) : Set (B (MaxIndex S C))) := by
  let X := maxGenerators S C
  let M : Submonoid (B (MaxIndex S C)) :=
    { carrier := X
      one_mem' := ⟨1,1,(maxOp_one S C).symm⟩
      mul_mem' := by
        rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
        exact ⟨a*c,b*d,maxOp_mul S C a c b d⟩ }
  have hs : X ∪ star X = X := by
    apply Set.union_eq_left.mpr
    intro x hx
    obtain ⟨a,b,hab⟩ := Set.mem_star.mp hx
    exact ⟨star a,star b, by rw [← maxOp_star, ← hab, star_star]⟩
  change (((StarAlgebra.adjoin ℂ X).toSubalgebra.toSubmodule : Submodule ℂ (B (MaxIndex S C))) :
    Set (B (MaxIndex S C))) = _
  rw [StarAlgebra.adjoin_eq_span, hs]
  change ((Submodule.span ℂ (Submonoid.closure (M : Set (B (MaxIndex S C))) :
    Set (B (MaxIndex S C)))) : Set (B (MaxIndex S C))) = _
  rw [Submonoid.closure_eq]
  rfl

private theorem exists_finiteTensor (x : StarAlgebra.adjoin ℂ (maxGenerators S C)) :
    ∃ (n : ℕ) (a : Fin n → S.Elem) (b : Fin n → C.Elem),
      genInclusion (maxGenerators S C) x = ∑ i, maxElem (a i) (b i) := by
  classical
  have hx : x.val ∈ Submodule.span ℂ (maxGenerators S C) := by
    change x.val ∈ (Submodule.span ℂ (maxGenerators S C) : Set (B (MaxIndex S C)))
    rw [← maxAdjoin_eq_span]
    exact x.property
  obtain ⟨f,t,ht,_,he⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hx
  choose a b hab using fun i : t => ht i.property
  let e := Fintype.equivFin t
  refine ⟨Fintype.card t, fun i => f (e.symm i).val • a (e.symm i),
    fun i => b (e.symm i), ?_⟩
  apply Subtype.ext
  change x.val = (S ⊗ₘ C).alg.subtype (∑ i, maxElem _ _)
  rw [map_sum, ← he, ← Finset.sum_attach]
  simp_rw [StarSubalgebra.subtype_apply, show ∀ (a : S.Elem) (b : C.Elem),
    (maxElem a b).val = maxOp a b from fun _ _ => rfl, ← maxOp_smul]
  change (∑ i : t, f i.val • i.val) =
    ∑ i, f (e.symm i).val • maxOp (a (e.symm i)) (b (e.symm i))
  simp_rw [← hab]
  exact (Equiv.sum_comp e.symm (fun i : t => f i.val • i.val)).symm

set_option maxHeartbeats 1000000 in
theorem separable_max_model :
    ∃ e : (S ⊗ₘ C).Elem ≃⋆ₐ[ℂ] (separableMax S C).Elem, ∀ a b,
      (e (maxElem a b)).val = separableMaxOp S C a b := by
  let D := normingPairs S C
  let π := diagonal.comp (familyLeg (fun p : D => p.val.first))
  let σ := diagonal.comp (familyLeg (fun p : D => p.val.second))
  have hπσ (a : S.Elem) (b : C.Elem) : Commute (π a) (σ b) := by
    apply Commute.map _ diagonal
    apply lp.ext
    funext p
    exact p.val.commute a b
  obtain ⟨F,hF,_⟩ := max_universal π σ hπσ
  have hg (a : S.Elem) (b : C.Elem) : F (maxElem a b) = separableMaxOp S C a b := by
    have he : diagonal (elementaryFamily S C (Subtype.val : D → Pairs S C) a b) =
        separableMaxOp S C a b := rfl
    exact (hF a b).trans ((map_mul (diagonal (α := D) (β := PairIndex S C))
      (familyLeg (fun p : D => p.val.first) a)
      (familyLeg (fun p : D => p.val.second) b)).symm.trans he)
  have hnorm (n : ℕ) (a : Fin n → S.Elem) (b : Fin n → C.Elem) :
      ‖F (∑ i, maxElem (a i) (b i))‖ = ‖∑ i, maxElem (a i) (b i)‖ := by
    let U (i : Fin n) := elementaryFamily S C (Subtype.val : D → Pairs S C) (a i) (b i)
    have he : F (∑ i, maxElem (a i) (b i)) = diagonal (∑ i, U i) := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => hg (a i) (b i)
    have hx : ‖∑ i, maxElem (a i) (b i)‖ = ‖∑ i, maxOp (a i) (b i)‖ := by
      change ‖(S ⊗ₘ C).alg.subtype (∑ i, maxElem (a i) (b i))‖ = _
      rw [map_sum]
      rfl
    rw [he, diagonal_norm, lp.norm_eq_ciSup, hx]
    rw [(countable_norming_pairs S C).choose_spec.2 n a b]
    simp only [lp.coeFn_sum, Finset.sum_apply]
    rfl
  have hall (x : (S ⊗ₘ C).Elem) : ‖F x‖ = ‖x‖ := by
    refine (genInclusion_dense (maxGenerators S C)).induction_on x
      (isClosed_eq (map_continuous F).norm continuous_norm) ?_
    intro y
    obtain ⟨n,a,b,he⟩ := exists_finiteTensor S C y
    rw [he]
    exact hnorm n a b
  have hFiso : Isometry F := AddMonoidHomClass.isometry_of_norm F hall
  have hr : ∀ x, F x ∈ (separableMax S C).set :=
    cstarGen_relative ((separableMax S C).alg.comap F)
      ((separableMax S C).closed.preimage (map_continuous F))
      (by
        rintro _ ⟨a,b,rfl⟩
        change F (maxElem a b) ∈ (separableMax S C).set
        rw [hg]
        exact cstarGen_mem ⟨a,b,rfl⟩)
  let f := F.codRestrict (separableMax S C).alg hr
  have hc : IsClosed (F.range : Set (B (D × PairIndex S C))) :=
    hFiso.isClosedEmbedding.isClosed_range
  have hle : (separableMax S C).alg ≤ F.range := cstarGen_le hc (by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨maxElem a b,hg a b⟩)
  have hbij : Function.Bijective f :=
    ⟨fun _ _ h => hFiso.injective (congrArg Subtype.val h),
      fun y => by obtain ⟨x,h⟩ := hle y.property; exact ⟨x,Subtype.ext h⟩⟩
  exact ⟨StarAlgEquiv.ofBijective f hbij, fun a b => hg a b⟩

end CloseCStarAlgebras
