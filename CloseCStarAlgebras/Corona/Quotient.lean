module

public import CloseCStarAlgebras.Basic.Algebras

/-! # Multipliers and coronas

Multipliers as double centralizers, the corona as the quotient by the algebra, the strict topology,
and Vignati's topologically and algebraically trivial isomorphisms of coronas (Section 1).
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

open scoped MultiplierAlgebra
variable {ι κ : Type}
abbrev Mult (U : NAlg ι) := 𝓜(ℂ, U.Elem)
def embedMult (U : NAlg ι) : U.Elem →⋆ₙₐ[ℂ] Mult U := DoubleCentralizer.coeHom
def coronaCon (U : NAlg ι) : RingCon (Mult U) :=
  ringConGen (fun x y => x-y ∈ Set.range (embedMult U))
abbrev Corona (U : NAlg ι) := (coronaCon U).Quotient
def dot (U : NAlg ι) : Mult U →ₐ[ℂ] Corona U := (coronaCon U).mkₐ ℂ

private theorem embedMult_left (U : NAlg ι) (m : Mult U) (a : U.Elem) :
    m * embedMult U a = embedMult U (m.fst a) := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← DoubleCentralizer.norm_snd]
  have h : (m * embedMult U a - embedMult U (m.fst a)).snd = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change m.snd x * a - x * m.fst a = 0
    rw [m.central, sub_self]
  rw [h, norm_zero]

private theorem embedMult_right (U : NAlg ι) (m : Mult U) (a : U.Elem) :
    embedMult U a * m = embedMult U (m.snd a) := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← DoubleCentralizer.norm_fst]
  have h : (embedMult U a * m - embedMult U (m.snd a)).fst = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    change a * m.fst x - m.snd a * x = 0
    rw [m.central, sub_self]
  rw [h, norm_zero]

private def embeddedIdeal (U : NAlg ι) : Ideal (Mult U) where
  carrier := Set.range (embedMult U)
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (embedMult U).map_add a b⟩
  smul_mem' := by
    rintro m _ ⟨a, rfl⟩
    exact ⟨m.fst a, (embedMult_left U m a).symm⟩

private instance (U : NAlg ι) : (embeddedIdeal U).IsTwoSided :=
  ⟨by
    rintro _ m ⟨a, rfl⟩
    exact ⟨m.snd a, (embedMult_right U m a).symm⟩⟩

theorem dot_eq {U : NAlg ι} (x y : Mult U) :
    dot U x = dot U y ↔ x-y ∈ Set.range (embedMult U) := by
  change ((x : (coronaCon U).Quotient) = (y : (coronaCon U).Quotient)) ↔ _
  rw [RingCon.eq]
  have hc : coronaCon U = Ideal.Quotient.ringCon (embeddedIdeal U) := by
    apply le_antisymm
    · exact RingCon.ringConGen_le.mpr (fun _ _ h => (Submodule.quotientRel_def (embeddedIdeal U)).mpr h)
    · exact fun _ _ h => RingCon.le_ringConGen _ _ ((Submodule.quotientRel_def (embeddedIdeal U)).mp h)
  rw [hc]
  exact Submodule.quotientRel_def (embeddedIdeal U)
theorem corona_star_congr (U : NAlg ι) {x y : Mult U} (h : (coronaCon U) x y) :
    (coronaCon U) (star x) (star y) := by
  apply ringConGen_star (r := fun x y : Mult U => x - y ∈ Set.range (embedMult U)) _ h
  rintro a b ⟨z, hz⟩
  exact ⟨star z, by rw [map_star, hz, star_sub]⟩
instance (U : NAlg ι) : Star (Corona U) :=
  ⟨Quotient.map' star (fun _ _ h => corona_star_congr U h)⟩
theorem corona_star_laws (U : NAlg ι) :
    Function.Involutive (star : Corona U → Corona U) ∧
    (∀ x y : Corona U, star (x*y) = star y * star x) ∧
    (∀ x y : Corona U, star (x+y) = star x + star y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    induction x using Quotient.inductionOn' with
    | h x =>
      change dot U (star (star x)) = dot U x
      rw [star_star]
  · intro x y
    induction x using Quotient.inductionOn' with
    | h x =>
      induction y using Quotient.inductionOn' with
      | h y =>
        change dot U (star (x * y)) = dot U (star y * star x)
        rw [star_mul]
  · intro x y
    induction x using Quotient.inductionOn' with
    | h x =>
      induction y using Quotient.inductionOn' with
      | h y =>
        change dot U (star (x + y)) = dot U (star x + star y)
        rw [star_add]
instance (U : NAlg ι) : StarRing (Corona U) where
  star_involutive := (corona_star_laws U).1
  star_mul := (corona_star_laws U).2.1
  star_add := (corona_star_laws U).2.2
@[instance_reducible] def strictTopology (U : NAlg ι) : TopologicalSpace (Mult U) :=
  ⨅ a : U.Elem, TopologicalSpace.induced (fun m : Mult U => (m.fst a, m.snd a)) inferInstance
def MultBall (U : NAlg ι) := {m : Mult U // ‖m‖ ≤ 1}
@[instance_reducible] def strictBall (U : NAlg ι) : TopologicalSpace (MultBall U) :=
  TopologicalSpace.induced Subtype.val (strictTopology U)
abbrev CoronaIso (U : NAlg ι) (V : NAlg κ) := Corona U ≃⋆ₐ[ℂ] Corona V
/-- Vignati's topological triviality: the pairs of multipliers of norm at most one whose classes
correspond under `Ψ` form a Borel set for the product of the strict topologies. -/
def IsTopologicallyTrivial {U : NAlg ι} {V : NAlg κ} (Ψ : CoronaIso U V) :=
  letI : TopologicalSpace (MultBall U) := strictBall U
  letI : TopologicalSpace (MultBall V) := strictBall V
  @MeasurableSet (MultBall U × MultBall V) (borel _) {xy | Ψ (dot U xy.1.val) = dot V xy.2.val}
def hereditaryMult (U : NAlg ι) (a : Mult U) (S : Set (Mult U)) :=
  (NonUnitalStarAlgebra.adjoin ℂ ((fun x => a*x*a) '' S)).topologicalClosure
def smallHereditary (U : NAlg ι) (a : Mult U) := hereditaryMult U a (Set.range (embedMult U))
def bigHereditary (U : NAlg ι) (a : Mult U) := hereditaryMult U a Set.univ
/-- Vignati's algebraic triviality: positive multipliers `a` and `b` with `1 - a ∈ U` and
`1 - b ∈ V`, an isomorphism `θ` between the hereditary subalgebras of `U` and `V` they cut out, and
a strictly continuous extension `Θ` to the hereditary subalgebras of the multiplier algebras that
induces `Ψ`. -/
def IsAlgebraicallyTrivial {U : NAlg ι} {V : NAlg κ} (Ψ : CoronaIso U V) :=
  ∃ (a : Mult U) (b : Mult V), (∃ x, a = star x*x) ∧ (∃ y, b = star y*y) ∧
    1-a ∈ Set.range (embedMult U) ∧ 1-b ∈ Set.range (embedMult V) ∧
    ∃ θ : ↥(smallHereditary U a) ≃⋆ₐ[ℂ] ↥(smallHereditary V b),
    ∃ Θ : ↥(bigHereditary U a) ≃⋆ₐ[ℂ] ↥(bigHereditary V b),
      @Continuous _ _ (TopologicalSpace.induced Subtype.val (strictTopology U))
        (TopologicalSpace.induced Subtype.val (strictTopology V)) (⇑Θ) ∧
      (∀ (x : smallHereditary U a) (y : bigHereditary U a), x.val = y.val →
        (θ x).val = (Θ y).val) ∧ ∀ y, Ψ (dot U y.val) = dot V (Θ y).val
def AlgebraicallyIsomorphic (U : NAlg ι) (V : NAlg κ) :=
  ∃ Ψ : CoronaIso U V, IsAlgebraicallyTrivial Ψ


local instance operatorContinuousStar : ContinuousStar (B ι) :=
  ⟨(ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := L2 ι) (F := L2 ι)).continuous⟩

private def sandwichSubalgebra (S : Alg ι) (a : S.Elem) (ha : star a.val = a.val) :
    NonUnitalStarSubalgebra ℂ (B ι) where
  carrier := (fun x => a.val * x * a.val) '' S.set
  zero_mem' := ⟨0, S.alg.zero_mem, by simp only [mul_zero, zero_mul]⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, S.alg.add_mem hx hy, by simp only [mul_add, add_mul]⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * a.val * a.val * y, S.alg.mul_mem
      (S.alg.mul_mem (S.alg.mul_mem hx a.property) a.property) hy, by simp only [mul_assoc]⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩
    exact ⟨c • x, S.alg.smul_mem hx c, by simp only [mul_smul_comm, smul_mul_assoc]⟩
  star_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨star x, S.alg.star_mem' hx, by simp only [star_mul, ha, mul_assoc]⟩

private theorem sandwich_ambient (S : Alg ι) (a : S.Elem) (ha : star a.val = a.val) :
    ((sandwichSubalgebra S a ha).topologicalClosure : Set (B ι)) ⊆ S.set := by
  apply closure_minimal _ S.closed
  rintro _ ⟨x, hx, rfl⟩
  exact S.alg.mul_mem (S.alg.mul_mem a.property hx) a.property

private theorem sandwich_absorbs (S : Alg ι) (a : S.Elem) (ha : star a.val = a.val)
    {b x c : B ι} (hb : b ∈ (sandwichSubalgebra S a ha).topologicalClosure)
    (hx : x ∈ S.set) (hc : c ∈ (sandwichSubalgebra S a ha).topologicalClosure) :
    b * x * c ∈ (sandwichSubalgebra S a ha).topologicalClosure := by
  let H := sandwichSubalgebra S a ha
  have hclosed : IsClosed (closure (H : Set (B ι))) := isClosed_closure
  have extendMem (f : B ι → B ι) (hf : Continuous f)
      (h : ∀ z ∈ H, f z ∈ H.topologicalClosure) :
      ∀ z ∈ H.topologicalClosure, f z ∈ H.topologicalClosure :=
    (hclosed.preimage hf).closure_subset_iff.mpr h
  refine extendMem (fun t => t * x * c) (by fun_prop) (fun b hb => ?_) b hb
  refine extendMem (fun t => b * x * t) (by fun_prop) (fun c hc => ?_) c hc
  obtain ⟨y, hy, rfl⟩ := hb
  obtain ⟨z, hz, rfl⟩ := hc
  apply subset_closure
  refine ⟨y * a.val * x * a.val * z, ?_, by simp only [mul_assoc]⟩
  exact S.alg.mul_mem
    (S.alg.mul_mem (S.alg.mul_mem (S.alg.mul_mem hy a.property) hx) a.property) hz

private def extendedSandwichIdeal (S : Alg ι) (H : Set (B ι)) (J : Set (B ι)) :=
  {x ∈ S.set | ∀ s ∈ S.set, ∀ t ∈ S.set, ∀ b ∈ H, ∀ c ∈ H, b * (s * x * t) * c ∈ J}

private theorem extendedSandwichIdeal_closed (S : Alg ι) {H J : Set (B ι)}
    (hJ : IsClosed J) : IsClosed (extendedSandwichIdeal S H J) := by
  apply S.closed.inter
  change IsClosed {x | ∀ s ∈ S.set, ∀ t ∈ S.set, ∀ b ∈ H, ∀ c ∈ H, b * (s * x * t) * c ∈ J}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro s
  apply isClosed_iInter
  intro hs
  apply isClosed_iInter
  intro t
  apply isClosed_iInter
  intro ht
  apply isClosed_iInter
  intro b
  apply isClosed_iInter
  intro hb
  apply isClosed_iInter
  intro c
  apply isClosed_iInter
  intro hc
  exact hJ.preimage (show Continuous (fun x => b * (s * x * t) * c) by fun_prop)

private theorem extendedSandwichIdeal_isIdeal (S : Alg ι) {H J : Set (B ι)}
    (hJ : IsClosedIdealOf H J) : IsClosedIdealOf S.set (extendedSandwichIdeal S H J) := by
  refine ⟨extendedSandwichIdeal_closed S hJ.1, fun _ hx => hx.1, ?_, ?_, ?_, ?_⟩
  · exact ⟨S.alg.zero_mem, by intros; simpa only [mul_zero, zero_mul] using hJ.2.2.1⟩
  · rintro x hx y hy
    refine ⟨S.alg.add_mem hx.1 hy.1, fun s hs t ht b hb c hc => ?_⟩
    simpa only [mul_add, add_mul] using hJ.2.2.2.1 _ (hx.2 s hs t ht b hb c hc) _
      (hy.2 s hs t ht b hb c hc)
  · rintro k x hx
    refine ⟨S.alg.smul_mem hx.1 k, fun s hs t ht b hb c hc => ?_⟩
    simpa only [mul_smul_comm, smul_mul_assoc] using hJ.2.2.2.2.1 k _ (hx.2 s hs t ht b hb c hc)
  · rintro x hx y hy
    constructor
    · refine ⟨S.alg.mul_mem hx hy.1, fun s hs t ht b hb c hc => ?_⟩
      simpa only [mul_assoc] using hy.2 (s * x) (S.alg.mul_mem hs hx) t ht b hb c hc
    · refine ⟨S.alg.mul_mem hy.1 hx, fun s hs t ht b hb c hc => ?_⟩
      simpa only [mul_assoc] using hy.2 s hs (x * t) (S.alg.mul_mem hx ht) b hb c hc

open scoped CStarAlgebra in
private theorem selfAdjoint_mul_self_ne_zero {z : B ι} (hz : star z = z) (hn : z ≠ 0) :
    z * z ≠ 0 := by
  intro h
  have h' := CStarRing.norm_star_mul_self (x := z)
  rw [hz, h, norm_zero] at h'
  exact hn (norm_eq_zero.mp (by nlinarith [norm_nonneg z]))

open scoped CStarAlgebra in
theorem hereditary_simple (S : Alg ι) (hS : IsSimple S.set) (a : S.Elem)
    (ha : ∃ x : S.Elem, a = star x*x) (hn : a ≠ 0) :
    IsSimple (nonUnitalGen ((fun x => a.val*x*a.val) '' S.set)).set := by
  classical
  obtain ⟨u, hu⟩ := ha
  have ha₀ : 0 ≤ a.val := by
    rw [show a.val = star u.val * u.val from congrArg Subtype.val hu]
    exact star_mul_self_nonneg _
  have ha' : star a.val = a.val := ha₀.isSelfAdjoint.star_eq
  let H := (sandwichSubalgebra S a ha').topologicalClosure
  have hH : (nonUnitalGen ((fun x => a.val * x * a.val) '' S.set)).alg = H := by
    change (NonUnitalStarAlgebra.adjoin ℂ _).topologicalClosure =
      (sandwichSubalgebra S a ha').topologicalClosure
    apply congrArg NonUnitalStarSubalgebra.topologicalClosure
    apply le_antisymm
    · exact NonUnitalStarAlgebra.adjoin_le_iff.mpr (fun _ h => h)
    · exact NonUnitalStarAlgebra.subset_adjoin ℂ _
  change IsSimple (↑(nonUnitalGen ((fun x => a.val * x * a.val) '' S.set)).alg : Set (B ι))
  rw [hH]
  have hsq : a.val * a.val ∈ H :=
    subset_closure ⟨1, S.alg.one_mem, by simp only [mul_one]⟩
  have ha_ne : a.val ≠ 0 := fun h => hn (Subtype.ext h)
  have hsq_ne := selfAdjoint_mul_self_ne_zero ha' ha_ne
  refine ⟨fun h => hsq_ne (Set.mem_singleton_iff.mp (h ▸ hsq)), ?_⟩
  intro J hJ
  by_cases hz : J = {0}
  · exact Or.inl hz
  right
  obtain ⟨j, hj, hjn⟩ : ∃ j ∈ J, j ≠ (0 : B ι) := by
    by_contra! h
    exact hz (Set.Subset.antisymm (fun j hj => h j hj) (Set.singleton_subset_iff.mpr hJ.2.2.1))
  have hjH : j ∈ H := hJ.2.1 hj
  let z := star j * j
  have hzJ : z ∈ J := (hJ.2.2.2.2.2 _ (H.star_mem' hjH) _ hj).1
  have hzH : z ∈ H := hJ.2.1 hzJ
  have hz' : star z = z := by simp [z, star_mul]
  have hzn : z ≠ 0 := by
    intro h
    have h' := CStarRing.norm_star_mul_self (x := j)
    change ‖z‖ = _ at h'
    rw [h, norm_zero] at h'
    exact hjn (norm_eq_zero.mp (by nlinarith [norm_nonneg j]))
  have hzzn := selfAdjoint_mul_self_ne_zero hz' hzn
  have hcube : z * z * z ≠ 0 := by
    intro h
    apply selfAdjoint_mul_self_ne_zero (z := z * z) (by rw [star_mul, hz']) hzzn
    rw [← mul_assoc, h, zero_mul]
  let I := extendedSandwichIdeal S (H : Set (B ι)) J
  have hmem : z * z * z ∈ I := by
    have hzS := sandwich_ambient S a ha' hzH
    refine ⟨S.alg.mul_mem (S.alg.mul_mem hzS hzS) hzS, fun s hs t ht b hb c hc => ?_⟩
    have hleft := sandwich_absorbs S a ha' hb hs hzH
    have hright := sandwich_absorbs S a ha' hzH ht hc
    have hmid := (hJ.2.2.2.2.2 _ hleft _ hzJ).1
    simpa only [mul_assoc] using (hJ.2.2.2.2.2 _ hright _ hmid).2
  have hI : I = S.set :=
    (hS.2 I (extendedSandwichIdeal_isIdeal S hJ)).resolve_left
      (fun h => hcube (Set.mem_singleton_iff.mp (h ▸ hmem)))
  apply Set.Subset.antisymm hJ.2.1
  have hmul {b c : B ι} (hb : b ∈ H) (hc : c ∈ H) : b * c ∈ J := by
    have hOne : (1 : B ι) ∈ I := hI ▸ S.alg.one_mem
    simpa only [one_mul, mul_one] using
      hOne.2 1 S.alg.one_mem 1 S.alg.one_mem b hb c hc
  letI : NonUnitalCStarAlgebra H :=
    NonUnitalStarSubalgebra.nonUnitalCStarAlgebra H (h_closed := isClosed_closure)
  letI : PartialOrder H := CStarAlgebra.spectralOrder H
  let : StarOrderedRing H := CStarAlgebra.spectralOrderedRing H
  intro x hx
  let y : H := ⟨x, hx⟩
  have ht := (CStarAlgebra.increasingApproximateUnit H).tendsto_mul_right y
  have ht' := (continuous_subtype_val.tendsto y).comp ht
  exact hJ.1.mem_of_tendsto ht' (Filter.Eventually.of_forall fun b : H => hmul b.property hx)

end CloseCStarAlgebras
