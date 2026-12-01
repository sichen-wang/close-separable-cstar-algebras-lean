module

public import CloseCStarAlgebras.FreeGroup.Tree

/-! # The deformed representations

The representations `piDef t` of the free group and Lemma 2.1: the generator coefficient, the
finite-rank perturbation, and the unitaries `W t` conjugating `λ ⊗ λ` onto `λ ⊗ π_t`, within
`c t ≤ 4t` of the identity. Also the constant `c`, the algebras `P t` and the isomorphism of `P 0`
with `A`.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

open Filter CStarRing
open scoped ENNReal InnerProductSpace
def r (t : ℝ) := Real.sqrt (1-t^2)
def c (t : ℝ) := 2*(1-r t)+t+t/(1-t)
def xi (t : ℝ) (x : G) : L2 G :=
  (t^(wordLength x) : ℝ) • delta 1 +
    ∑ j ∈ Finset.range (wordLength x),
      (r t * t^(wordLength x - (j+1))) • delta (prefixVertex x (j+1))

open Classical in
private theorem delta_coord {ι : Type*} (i j : ι) :
    (delta i : L2 ι) j = if i = j then 1 else 0 := by
  classical
  by_cases h : i = j
  · subst j
    simp [delta]
  · simp [delta, lp.single_apply, h, Ne.symm h]

private theorem xi_one (t : ℝ) : xi t 1 = delta 1 := by
  simp [xi, wordLength, FreeGroup.toWord_one]

private theorem prefix_word (x : G) (n : ℕ) : (prefixVertex x n).toWord = x.toWord.take n := by
  rw [prefixVertex, FreeGroup.toWord_mk]
  exact FreeGroup.IsReduced.reduce_eq (FreeGroup.isReduced_toWord.prefix (List.take_prefix n x.toWord))

private theorem prefix_length (x : G) (n : ℕ) (h : n ≤ wordLength x) :
    wordLength (prefixVertex x n) = n := by
  simp only [wordLength, prefix_word, List.length_take]
  exact min_eq_left h

private theorem prefix_full (x : G) : prefixVertex x (wordLength x) = x := by
  apply FreeGroup.toWord_injective
  simp [prefix_word, wordLength]

private theorem prefix_zero (x : G) : prefixVertex x 0 = 1 := by
  apply FreeGroup.toWord_injective
  simp only [prefix_word, List.take_zero, FreeGroup.toWord_one]

private theorem prefix_prefix (x : G) (n j : ℕ) (h : j ≤ n) :
    prefixVertex (prefixVertex x n) j = prefixVertex x j := by
  apply FreeGroup.toWord_injective
  simp [prefix_word, List.take_take, min_eq_left h]

private theorem wordLength_pos {x : G} (h : x ≠ 1) : 0 < wordLength x := by
  apply Nat.pos_of_ne_zero
  intro hz
  apply h
  exact FreeGroup.toWord_eq_nil_iff.mp (List.length_eq_zero_iff.mp hz)

private theorem parent_prefix (x : G) : parent x = prefixVertex x (wordLength x - 1) := by
  rw [parent, prefixVertex, List.dropLast_eq_take]
  rfl

private theorem xi_rec (t : ℝ) {x : G} (hx : x ≠ 1) :
    xi t x = t • xi t (parent x) + r t • delta x := by
  let n := wordLength x - 1
  have hw : wordLength x = n + 1 := by have := wordLength_pos hx; omega
  have hparent : parent x = prefixVertex x n := parent_prefix x
  have hp : wordLength (parent x) = n := hparent ▸ prefix_length x n (by omega)
  have he : prefixVertex x (n+1) = x := hw ▸ prefix_full x
  simp only [xi, hw, hp, Finset.sum_range_succ (n := n), he, Nat.sub_self, pow_zero, mul_one,
    smul_add, Finset.smul_sum, ← add_assoc, add_left_inj]
  congr 1
  · rw [pow_succ, smul_smul, mul_comm]
  · apply Finset.sum_congr rfl
    intro j hj
    have h : j + 1 ≤ n := by simpa using Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    rw [hparent, prefix_prefix x n (j+1) h, show n+1-(j+1) = (n-(j+1))+1 by omega,
      pow_succ, smul_smul]
    congr 1
    ring

private theorem dense_delta_span {v : G → L2 G}
    (h : ∀ x, delta x ∈ Submodule.span ℂ (Set.range v)) :
    DenseRange (Finsupp.linearCombination ℂ v) := by
  classical
  intro w
  have hr : Set.range (Finsupp.linearCombination ℂ v) = (Submodule.span ℂ (Set.range v) : Set (L2 G)) :=
    congrArg SetLike.coe (Finsupp.range_linearCombination ℂ (v := v))
  rw [hr, ← Submodule.topologicalClosure_coe]
  let V := Submodule.span ℂ (Set.range v)
  have hV : IsClosed (V.topologicalClosure : Set (L2 G)) := V.isClosed_topologicalClosure
  refine hV.mem_of_tendsto (lp.hasSum_single (by norm_num) w) (Filter.Eventually.of_forall fun s => ?_)
  change (∑ i ∈ s, lp.single 2 i (w i)) ∈ V.topologicalClosure
  apply Submodule.sum_mem
  intro i _
  have hδ : lp.single 2 i (w i) = (w i) • delta i := by
    apply lp.ext
    funext j
    by_cases hij : i = j
    · subst j
      simp [lp.single_apply, delta_coord]
    · simp [lp.single_apply, delta_coord, hij, Ne.symm hij]
  rw [hδ]
  exact V.le_topologicalClosure (V.smul_mem _ (h i))

private theorem rep_of_gram (v : G → L2 G)
    (hd : DenseRange (Finsupp.linearCombination ℂ v))
    (hg : ∀ g x y : G, inner ℂ (v (g*x)) (v (g*y)) = inner ℂ (v x) (v y)) :
    ∃ π : Rep G G, ∀ g x, (π g).val (v x) = v (g*x) := by
  let e := Finsupp.linearCombination ℂ v
  let f (g : G) := Finsupp.linearCombination ℂ (fun x => v (g*x))
  have hn (g : G) (a : G →₀ ℂ) : ‖f g a‖ = ‖e a‖ := by
    have he : inner ℂ (f g a) (f g a) = inner ℂ (e a) (e a) := by
      simp only [f, e, Finsupp.linearCombination_apply, Finsupp.sum_inner, Finsupp.inner_sum,
        inner_smul_left, inner_smul_right, hg]
    have hh := congrArg (RCLike.re (K := ℂ)) he
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hh
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh
  let L (g : G) := (f g).extendOfIsometry hd (hn g)
  have hL (g x : G) : L g (v x) = v (g*x) := by
    have h := (f g).extendOfIsometry_eq hd (hn g) (Finsupp.single x (1 : ℂ))
    simpa only [e, f, Finsupp.linearCombination_single, one_smul] using h
  have ext_v {F H : B G} (h : ∀ x, F (v x) = H (v x)) : F = H := by
    apply DFunLike.coe_injective
    apply Continuous.ext_on hd F.continuous H.continuous
    rintro _ ⟨a, rfl⟩
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, h]
  have hm (g h : G) : (L (g*h)).toContinuousLinearMap =
      (L g).toContinuousLinearMap * (L h).toContinuousLinearMap := by
    apply ext_v
    intro x
    change L (g*h) (v x) = L g (L h (v x))
    simp only [hL, mul_assoc]
  have h1 : (L 1).toContinuousLinearMap = 1 := by
    apply ext_v
    intro x
    change L 1 (v x) = v x
    rw [hL, one_mul]
  let u (g : G) := Unitary.linearIsometryEquiv.symm <| LinearIsometryEquiv.ofSurjective (L g) (by
    intro w
    refine ⟨L g⁻¹ w, ?_⟩
    have h : (L g).toContinuousLinearMap * (L g⁻¹).toContinuousLinearMap = 1 := by
      rw [← hm, mul_inv_cancel, h1]
    exact DFunLike.congr_fun h w)
  refine ⟨{ toFun := u, map_one' := Subtype.ext h1, map_mul' := fun g h => Subtype.ext (hm g h) }, hL⟩

private def overlap (x y : G) : ℕ :=
  ((x.toWord.zip y.toWord).takeWhile (fun p => p.1 == p.2)).length

private theorem le_common_length {α : Type*} [BEq α] [LawfulBEq α] (j : ℕ)
    (a b : List α) :
    j ≤ ((a.zip b).takeWhile (fun p => p.1 == p.2)).length ↔
      j ≤ a.length ∧ j ≤ b.length ∧ a.take j = b.take j := by
  induction j generalizing a b with
  | zero => simp
  | succ j ih =>
    cases a with
    | nil => simp
    | cons a as =>
      cases b with
      | nil => simp
      | cons b bs =>
        by_cases h : a = b
        · subst b
          simp [ih]
        · simp [h]

private theorem le_overlap (x y : G) (j : ℕ) : j ≤ overlap x y ↔
    j ≤ wordLength x ∧ j ≤ wordLength y ∧ prefixVertex x j = prefixVertex y j := by
  unfold overlap wordLength
  rw [le_common_length, ← FreeGroup.toWord_injective.eq_iff, prefix_word, prefix_word]

private theorem overlap_symm (x y : G) : overlap x y = overlap y x := by
  have hl (a b : G) : overlap a b ≤ overlap b a := by
    obtain ⟨h₁,h₂,h₃⟩ := (le_overlap a b _).mp le_rfl
    exact (le_overlap b a _).mpr ⟨h₂,h₁,h₃.symm⟩
  exact le_antisymm (hl x y) (hl y x)

private theorem dist_overlap (x y : G) :
    treeDist x y = wordLength x + wordLength y - 2 * overlap x y := by
  rw [prefix_distance]
  have h : sharedPrefix x y = prefixVertex x (overlap x y) := rfl
  rw [h, prefix_length x _ ((le_overlap x y _).mp le_rfl).1]

private theorem parent_length (x : G) : wordLength (parent x) = wordLength x - 1 := by
  rw [parent_prefix, prefix_length x _ (Nat.sub_le _ _)]

private theorem overlap_parent {x y : G} (h : overlap x y < wordLength x) :
    overlap (parent x) y = overlap x y := by
  refine le_antisymm ?_ ?_
  · obtain ⟨h₁,h₂,h₃⟩ := (le_overlap (parent x) y _).mp le_rfl
    rw [parent_length] at h₁
    have hp : prefixVertex (parent x) (overlap (parent x) y) =
        prefixVertex x (overlap (parent x) y) := by
      conv_lhs => arg 1; rw [parent_prefix]
      exact prefix_prefix _ _ _ h₁
    rw [hp] at h₃
    exact (le_overlap x y _).mpr ⟨by omega,h₂,h₃⟩
  · obtain ⟨_,h₂,h₃⟩ := (le_overlap x y _).mp le_rfl
    have hj : overlap x y ≤ wordLength x - 1 := by omega
    apply (le_overlap (parent x) y _).mpr
    rw [parent_length, parent_prefix, prefix_prefix _ _ _ hj]
    exact ⟨hj,h₂,h₃⟩

private theorem lt_len_ne_one {x : G} {n : ℕ} (h : n < wordLength x) : x ≠ 1 := by
  intro he
  simp [he, wordLength, FreeGroup.toWord_one] at h

private theorem xi_inner_delta (x : G) (v : L2 G) : inner ℂ (delta x) v = v x := by
  classical
  simp [delta, lp.inner_single_left]

private theorem xi_coord_off {x y : G} (t : ℝ) (h : overlap x y < wordLength x) : xi t y x = 0 := by
  classical
  have hne : x ≠ 1 := lt_len_ne_one h
  have hp {n : ℕ} (hn : n ≤ wordLength y) : prefixVertex y n ≠ x := by
    intro he
    have hw : wordLength x = n := he ▸ (prefix_length y n hn)
    have ho := (le_overlap x y n).mpr ⟨hw.ge, hn, by rw [← hw, prefix_full, hw, he]⟩
    omega
  let eval := lp.evalCLM ℂ (fun _ : G => ℂ) 2 x
  have hs (a : ℝ) (v : L2 G) : eval (a • v) = a • eval v := rfl
  have hd (i : G) : eval (delta i) = (delta i : L2 G) x := rfl
  change eval (xi t y) = 0
  rw [xi, map_add, map_sum, hs, hd, delta_coord, ite_eq_right hne.symm, smul_zero, zero_add]
  apply Finset.sum_eq_zero
  intro j hj
  rw [hs, hd, delta_coord, ite_eq_right (hp (Finset.mem_range.mp hj)), smul_zero]

private theorem complex_smul (a : ℝ) (v : L2 G) : a • v = (a : ℂ) • v :=
  RCLike.real_smul_eq_coe_smul (K := ℂ) a v

private theorem r_pos {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : 0 < r t := by
  apply Real.sqrt_pos.2
  have h : 0 < (1-t) * (1+t) := mul_pos (sub_pos.mpr ht.2) (by linarith [ht.1])
  nlinarith

private theorem r_sq {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : r t ^ 2 = 1 - t^2 := by
  apply Real.sq_sqrt
  nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le), ht.2]

private theorem xi_inner_self {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (x : G) :
    inner ℂ (xi t x) (xi t x) = 1 := by
  suffices ∀ n (x : G), wordLength x = n → inner ℂ (xi t x) (xi t x) = 1 from this _ x rfl
  intro n
  induction n with
  | zero =>
      intro x hx
      have he : x = 1 := by simpa [wordLength, FreeGroup.toWord_eq_nil_iff] using hx
      rw [he, xi_one, xi_inner_delta]
      simp [delta_coord]
  | succ n ih =>
      intro x hx
      have hne : x ≠ 1 := lt_len_ne_one (show 0 < wordLength x by omega)
      have hp : overlap x (parent x) < wordLength x := by
        have h := ((le_overlap x (parent x) _).mp le_rfl).2.1
        rw [parent_length] at h
        omega
      have hcross : inner ℂ (delta x) (xi t (parent x)) = 0 := by
        rw [xi_inner_delta, xi_coord_off t hp]
      have hcross' := (inner_eq_zero_symm (𝕜 := ℂ)).mp hcross
      have hd : inner ℂ (delta x) (delta x) = 1 := by rw [xi_inner_delta]; simp [delta_coord]
      have hi := ih (parent x) (by rw [parent_length]; omega)
      rw [xi_rec t hne]
      simp only [inner_add_left, inner_add_right, complex_smul,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        hi, hd, hcross, hcross', mul_zero, mul_one, add_zero, zero_add]
      have hsq := congrArg Complex.ofReal (r_sq ht)
      push_cast at hsq
      linear_combination hsq

private theorem xi_gram_local {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (x y : G) :
    inner ℂ (xi t x) (xi t y) = (t : ℂ) ^ treeDist x y := by
  suffices ∀ n (x y : G), wordLength x + wordLength y = n →
      inner ℂ (xi t x) (xi t y) = (t : ℂ) ^ treeDist x y from this _ x y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y hxy
    by_cases he : x = y
    · subst y
      rw [xi_inner_self ht]
      simp [treeDist, wordLength, FreeGroup.toWord_one]
    have step (x y : G) (hlen : wordLength x + wordLength y = n)
        (hn : overlap x y < wordLength x) :
        inner ℂ (xi t x) (xi t y) = (t : ℂ) ^ treeDist x y := by
      have hi := ih (wordLength (parent x) + wordLength y) (by rw [parent_length]; omega)
        (parent x) y rfl
      have hh : treeDist x y = treeDist (parent x) y + 1 := by
        rw [dist_overlap x y, dist_overlap (parent x), overlap_parent hn, parent_length]
        have hk := ((le_overlap x y _).mp le_rfl).2.1
        omega
      have hz : inner ℂ (delta x) (xi t y) = 0 := by rw [xi_inner_delta, xi_coord_off _ hn]
      rw [xi_rec t (lt_len_ne_one hn), hh, pow_succ]
      simp only [inner_add_left, complex_smul, inner_smul_left, Complex.conj_ofReal,
        hi, hz, mul_zero, add_zero]
      exact mul_comm _ _
    by_cases hl : overlap x y < wordLength x
    · exact step x y hxy hl
    · have hr : overlap y x < wordLength y := by
        rw [overlap_symm y x]
        by_contra! hh
        obtain ⟨h₁,h₂,h₃⟩ := (le_overlap x y _).mp le_rfl
        have hx : overlap x y = wordLength x := by omega
        have hy : overlap x y = wordLength y := by omega
        rw [hx, prefix_full, ← hx, hy, prefix_full] at h₃
        exact he h₃
      have hd : treeDist x y = treeDist y x := by
        rw [dist_overlap x y, dist_overlap y x, overlap_symm y x, Nat.add_comm]
      rw [← inner_conj_symm, step y x (by omega) hr, hd]
      simp

theorem exists_translate_xi {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    ∃ π : Rep G G, ∀ g x, (π g).val (xi t x) = xi t (g*x) := by
  apply rep_of_gram
  · let V := Submodule.span ℂ (Set.range (xi t))
    have hv (x : G) : xi t x ∈ V := Submodule.subset_span (Set.mem_range_self x)
    apply dense_delta_span
    intro x
    by_cases hx : x = 1
    · simpa [hx, xi_one] using hv 1
    have h : (r t : ℂ) • delta x ∈ V := by
      have hh : (r t : ℂ) • delta x = xi t x - (t : ℂ) • xi t (parent x) := by
        rw [xi_rec t hx, complex_smul t, complex_smul (r t)]
        abel
      rw [hh]
      exact V.sub_mem (hv x) (V.smul_mem (t : ℂ) (hv (parent x)))
    have hr : (r t : ℂ) ≠ 0 := by exact_mod_cast (r_pos ht).ne'
    have hu := V.smul_mem ((r t : ℂ)⁻¹) h
    change (r t : ℂ)⁻¹ • ((r t : ℂ) • delta x) ∈ V at hu
    rw [smul_smul, inv_mul_cancel₀ hr, one_smul] at hu
    exact hu
  · intro g x y
    rw [xi_gram_local ht, xi_gram_local ht, translate_treeDist]
open Classical in
def piDef (t : ℝ) : Rep G G :=
  if h : t ∈ Set.Ioo 0 1 then (exists_translate_xi h).choose else leftReg G
def twistBlock (t : ℝ) (x : G) := (piDef t x).val * star (leftReg G x).val
private theorem regular_delta (g x : G) : (leftReg G g).val (delta x) = delta (g * x) := by
  simpa only [leftReg, ite_true] using (regular_exists (Λ := G) true).choose_spec g x

private theorem pi_delta_xi {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (g x : G) :
    (piDef t g).val (xi t x) = xi t (g * x) := by
  simpa only [piDef, dite_eq_left ht] using (exists_translate_xi ht).choose_spec g x

private theorem pi_zero : piDef 0 = leftReg G := by
  simp [piDef]

private theorem delta_ext {ι : Type*} {E : Type*} [AddCommMonoid E] [Module ℂ E]
    [TopologicalSpace E] [T2Space E] {f g : L2 ι →L[ℂ] E}
    (h : ∀ i, f (delta i) = g (delta i)) : f = g := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num)
  intro i
  apply ContinuousLinearMap.ext
  intro z
  change f (lp.single 2 i z) = g (lp.single 2 i z)
  have hz : lp.single 2 i z = z • (delta i : L2 ι) := by
    apply lp.ext
    funext j
    by_cases hij : i = j
    · subst j
      simp [lp.single_apply, delta_coord]
    · simp [lp.single_apply, delta_coord, hij, Ne.symm hij]
  rw [hz, map_smul, map_smul, h]

private theorem norm_sq_l2 {ι : Type*} (v : L2 ι) : ‖v‖ ^ 2 = ∑' i, ‖v i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v

private theorem summable_sq_l2 {ι : Type*} (v : L2 ι) : Summable (fun i => ‖v i‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
    (lp.memℓp v).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

private def row {ι κ : Type*} (i : ι) : L2 (ι × κ) →L[ℂ] L2 κ := by
  have hi : Function.Injective (fun k : κ => (i,k)) := fun _ _ h => congrArg Prod.snd h
  let vrow (v : L2 (ι × κ)) : L2 κ :=
    ⟨fun k => v (i, k), by
      apply memℓp_gen
      simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
      with_unfolding_all exact (summable_sq_l2 v).comp_injective hi⟩
  let f : L2 (ι × κ) →ₗ[ℂ] L2 κ := ⟨⟨vrow, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine f.mkContinuous 1 (fun v => ?_)
  change ‖vrow v‖ ≤ 1 * ‖v‖
  have h : ‖vrow v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [norm_sq_l2, norm_sq_l2]
    exact tsum_comp_le_tsum_of_inj (summable_sq_l2 v) (fun _ => sq_nonneg _) hi
  simpa only [one_mul] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private theorem row_apply {ι κ : Type*} (i : ι) (v : L2 (ι × κ)) (k : κ) :
    row i v k = v (i, k) := rfl

open Classical in
private theorem row_delta {ι κ : Type*} (i j : ι) (k : κ) :
    row j (delta (i, k)) = if i = j then delta k else 0 := by
  apply lp.ext
  funext l
  by_cases hij : i = j <;> simp [row_apply, delta_coord, Prod.mk.injEq, hij]

private theorem row_block {ι κ : Type*} (U : ι → B κ) (h : UniformBound U) (j : ι)
    (v : L2 (ι × κ)) : row j (blockDiag U h v) = U j (row j v) := by
  classical
  have he : (row j).comp (blockDiag U h) = (U j).comp (row j) := by
    apply delta_ext
    rintro ⟨i, k⟩
    apply lp.ext
    funext l
    change row j (blockDiag U h (delta (i,k))) l = U j (row j (delta (i,k))) l
    rw [row_apply, blockDiag, (exists_blockDiag U h).choose_spec, row_delta]
    by_cases hij : i = j
    · subst i
      simp
    · simp [hij]
  exact DFunLike.congr_fun he v

private theorem row_tensor_regular (g x : G) (b : B G) (v : L2 (G × G)) :
    row (g * x) (((leftReg G g).val ⊗ₒ b) v) = b (row x v) := by
  classical
  have he : (row (g*x)).comp ((leftReg G g).val ⊗ₒ b) = b.comp (row x) := by
    apply delta_ext
    rintro ⟨i, k⟩
    apply lp.ext
    funext l
    change row (g*x) (((leftReg G g).val ⊗ₒ b) (delta (i,k))) l = b (row x (delta (i,k))) l
    rw [row_apply, tensor_coeff, regular_delta, delta_coord, row_delta]
    by_cases hi : i = x <;> simp [hi]
  exact DFunLike.congr_fun he v

private theorem block_sub_one (U : G → B G) (h : UniformBound U)
    (h' : UniformBound (fun i => U i - 1)) :
    blockDiag U h - 1 = blockDiag (fun i => U i - 1) h' := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext ⟨j, l⟩
  change (blockDiag U h v) (j,l) - v (j,l) = _
  rw [← row_apply j (blockDiag U h v), ← row_apply j v, ← row_apply j (blockDiag _ h' v)]
  rw [row_block, row_block]
  rfl

private theorem unitary_norm_le_one (u : unitary (B G)) : ‖(u : B G)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [Unitary.norm_map, one_mul]

theorem twist_bounded (t : ℝ) : UniformBound (twistBlock t) := by
  refine ⟨1, fun x => ?_⟩
  change ‖(↑(piDef t x) : B G) * ↑(star (leftReg G x))‖ ≤ 1
  rw [norm_coe_unitary_mul]
  exact unitary_norm_le_one _
def W (t : ℝ) := blockDiag (twistBlock t) (twist_bounded t)
/-- The constant `c` is strictly increasing on `[0, 1)` and tends to `0` at `0`. -/
theorem deformation_constant : StrictMonoOn c (Set.Ico 0 1) ∧
    Tendsto c (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  constructor
  · intro a ha b hb hab
    have hs : r b ≤ r a := Real.sqrt_le_sqrt (by nlinarith [ha.1, hab, mul_nonneg ha.1 (sub_nonneg.mpr hab.le)])
    have hd : a / (1 - a) < b / (1 - b) := by
      rw [div_lt_div_iff₀ (sub_pos.mpr ha.2) (sub_pos.mpr hb.2)]
      nlinarith
    dsimp [c]
    linarith
  · have h : ContinuousAt c 0 := by
      unfold c r
      fun_prop (disch := norm_num)
    have h0 : c 0 = 0 := by norm_num [c, r]
    change Tendsto c (nhds 0) (nhds (c 0)) at h
    rw [h0] at h
    exact h.mono_left nhdsWithin_le_nhds
/-- Lemma 2.1(1), the generator coefficient. -/
theorem pi_generator {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (i : ℕ) :
    (piDef t (s i)).val (delta 1) 1 = (t : ℂ) := by
  have hi : s i ≠ (1 : G) := by
    intro h
    have := congrArg FreeGroup.toWord h
    simp [FreeGroup.toWord_of, FreeGroup.toWord_one] at this
  rw [← xi_one t, pi_delta_xi ht, mul_one]
  have hw : wordLength (s i) = 1 := by simp [wordLength, FreeGroup.toWord_of]
  have hp : prefixVertex (s i) 1 = s i := rfl
  simp only [xi, hw, pow_one, Finset.sum_range_one, zero_add, hp, Nat.sub_self, pow_zero, mul_one]
  change t • ((delta 1 : L2 G) 1) + r t • ((delta (s i) : L2 G) 1) = (t : ℂ)
  simp [delta_coord, hi, Complex.real_smul]

private def rootPath (g : G) : Finset G :=
  (Finset.range (wordLength g + 1)).image (prefixVertex g)

private theorem prefix_mem_rootPath (g : G) {n : ℕ} (hn : n ≤ wordLength g) :
    prefixVertex g n ∈ rootPath g :=
  Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))

private theorem eq_one_or_prefix (g z : G)
    (h : treeDist 1 z + treeDist z g = treeDist 1 g) : z ∈ rootPath g := by
  have ht : wordLength z + (wordLength z + wordLength g - 2 * overlap z g) = wordLength g := by
    rw [dist_overlap z g] at h
    simpa only [treeDist, inv_one, one_mul] using h
  obtain ⟨h₁,h₂,h₃⟩ := (le_overlap z g _).mp le_rfl
  have he : overlap z g = wordLength z := by omega
  rw [he, prefix_full] at h₃
  rw [h₃]
  exact prefix_mem_rootPath g (by omega)

private theorem twist_delta (t : ℝ) (g y : G) :
    twistBlock t g (delta (g*y)) = (piDef t g).val (delta y) := by
  have h : star (leftReg G g).val ((leftReg G g).val (delta y)) = delta y :=
    DFunLike.congr_fun (Unitary.star_mul_self_of_mem (leftReg G g).prop) (delta y)
  change (piDef t g).val (star (leftReg G g).val (delta (g*y))) = _
  rw [← regular_delta, h]

private theorem twist_fixed_off_path {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (g z : G)
    (hz : z ∉ rootPath g) : twistBlock t g (delta z) = delta z := by
  have hg : g ∈ rootPath g := by simpa only [prefix_full] using prefix_mem_rootPath g le_rfl
  have h1 : (1 : G) ∈ rootPath g := by simpa only [prefix_zero] using prefix_mem_rootPath g (Nat.zero_le _)
  let y := g⁻¹ * z
  have hyz : g*y = z := by simp [y]
  have hy : y ≠ 1 := by
    intro he
    rw [he, mul_one] at hyz
    exact hz (hyz ▸ hg)
  have hz1 : z ≠ 1 := fun he => hz (he.symm ▸ h1)
  have hpar := translated_parent g y hy (by
    rw [hyz]
    exact fun h => hz (eq_one_or_prefix g z h))
  rw [hyz] at hpar
  have hπ := congrArg ((piDef t g).val) (xi_rec t hy)
  simp only [complex_smul, map_add, map_smul, pi_delta_xi ht, hyz, hpar] at hπ
  have hzrec := xi_rec t hz1
  simp only [complex_smul] at hzrec
  have hne : (r t : ℂ) ≠ 0 := by exact_mod_cast (r_pos ht).ne'
  rw [← hyz, twist_delta, hyz]
  exact smul_right_injective (L2 G) hne (add_left_cancel (hπ.symm.trans hzrec))

private theorem finite_rank_of_delta_support (F : B G) (S : Finset G)
    (hF : ∀ x, x ∉ S → F (delta x) = 0) :
    FiniteDimensional ℂ (LinearMap.range F.toLinearMap) := by
  classical
  let s := (fun x => F (delta x)) '' (S : Set G)
  let V := Submodule.span ℂ s
  have hfin : s.Finite := S.finite_toSet.image _
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ hfin
  have hv (x : G) : F (delta x) ∈ V := by
    by_cases hx : x ∈ S
    · exact Submodule.subset_span ⟨x, hx, rfl⟩
    · rw [hF x hx]
      exact V.zero_mem
  have hsub : LinearMap.range F.toLinearMap ≤ V := by
    rintro w ⟨v, rfl⟩
    refine V.closed_of_finiteDimensional.mem_of_tendsto
      ((lp.hasSum_single (by norm_num) v).map F F.continuous) (Filter.Eventually.of_forall fun s => ?_)
    apply Submodule.sum_mem
    intro i _
    change F (lp.single 2 i (v i)) ∈ V
    have hδ : lp.single 2 i (v i) = (v i) • delta i := by
      apply lp.ext
      funext j
      by_cases h : i = j
      · subst j
        simp [lp.single_apply, delta_coord]
      · simp [lp.single_apply, delta_coord, h, Ne.symm h]
    rw [hδ, map_smul]
    exact V.smul_mem _ (hv i)
  exact FiniteDimensional.of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)

private theorem twist_sub_mul_regular (t : ℝ) (g : G) :
    (twistBlock t g - 1) * (leftReg G g).val = (piDef t g).val - (leftReg G g).val := by
  rw [sub_mul, one_mul, twistBlock, mul_assoc, Unitary.star_mul_self_of_mem (leftReg G g).prop, mul_one]

/-- Lemma 2.1(2), finite rank of the perturbation. -/
theorem pi_finiteRank {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (g : G) :
    FiniteDimensional ℂ (LinearMap.range ((piDef t g).val - (leftReg G g).val).toLinearMap) := by
  let F := twistBlock t g - 1
  have : FiniteDimensional ℂ (LinearMap.range F.toLinearMap) :=
    finite_rank_of_delta_support F (rootPath g) (by
      intro x hx
      change twistBlock t g (delta x) - delta x = 0
      rw [twist_fixed_off_path ht g x hx, sub_self])
  rw [← twist_sub_mul_regular]
  have h : LinearMap.range ((F * (leftReg G g).val).toLinearMap) ≤ LinearMap.range F.toLinearMap := by
    rintro _ ⟨v, rfl⟩
    exact ⟨(leftReg G g).val v, rfl⟩
  exact FiniteDimensional.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

private theorem prefix_injective_on (g : G) {i j : ℕ} (hi : i ≤ wordLength g)
    (hj : j ≤ wordLength g) (h : prefixVertex g i = prefixVertex g j) : i = j := by
  simpa only [prefix_length g _ hi, prefix_length g _ hj] using congrArg wordLength h

private theorem suffix_word (g : G) (k : ℕ) :
    (g⁻¹ * prefixVertex g k).toWord = FreeGroup.invRev (g.toWord.drop k) := by
  let v := FreeGroup.mk (g.toWord.drop k)
  have hv : prefixVertex g k * v = g := by
    rw [prefixVertex, show v = FreeGroup.mk (g.toWord.drop k) from rfl, FreeGroup.mul_mk,
      List.take_append_drop, FreeGroup.mk_toWord]
  have hrel : g⁻¹ * prefixVertex g k = v⁻¹ := by
    calc
      g⁻¹ * prefixVertex g k = (prefixVertex g k * v)⁻¹ * prefixVertex g k :=
        congrArg (fun a => a⁻¹ * prefixVertex g k) hv.symm
      _ = v⁻¹ := by simp [mul_assoc]
  have hvw : v.toWord = g.toWord.drop k :=
    FreeGroup.toWord_mk.trans (FreeGroup.IsReduced.reduce_eq
      (FreeGroup.isReduced_toWord.suffix (List.drop_suffix k g.toWord)))
  rw [hrel, FreeGroup.toWord_inv, hvw]

private theorem parent_on_path (g : G) (k : ℕ) :
    g * parent (g⁻¹ * prefixVertex g k) = prefixVertex g (k+1) := by
  have h : (FreeGroup.invRev (g.toWord.drop k)).dropLast =
      FreeGroup.invRev (g.toWord.drop (k+1)) := by
    simp [FreeGroup.invRev]
  have hp : parent (g⁻¹ * prefixVertex g k) = g⁻¹ * prefixVertex g (k+1) := by
    rw [parent, suffix_word, h, ← suffix_word, FreeGroup.mk_toWord]
  rw [hp, mul_inv_cancel_left]

private theorem twist_on_path {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (g : G) (k : ℕ)
    (hk : k < wordLength g) :
    twistBlock t g (delta (prefixVertex g k)) =
      (r t : ℂ) • xi t (prefixVertex g k) - (t : ℂ) • delta (prefixVertex g (k+1)) := by
  let x := prefixVertex g k
  let z := prefixVertex g (k+1)
  let y := g⁻¹*x
  have hyx : g*y = x := by simp [y]
  have hy : y ≠ 1 := by
    intro h
    rw [h, mul_one] at hyx
    have he : wordLength g = k := (congrArg wordLength hyx).trans (prefix_length g k hk.le)
    omega
  have hz : z ≠ 1 := lt_len_ne_one (show 0 < wordLength z by
    change 0 < wordLength (prefixVertex g (k+1))
    rw [prefix_length _ _ (by omega)]
    omega)
  have hzpar : parent z = x := by
    change parent (prefixVertex g (k+1)) = prefixVertex g k
    rw [parent_prefix, prefix_length _ _ (by omega), Nat.add_sub_cancel,
      prefix_prefix _ _ _ (by omega)]
  have hπ := congrArg ((piDef t g).val) (xi_rec t hy)
  have hpar : g * parent y = z := parent_on_path g k
  simp only [complex_smul, map_add, map_smul, pi_delta_xi ht, hyx, hpar] at hπ
  have hξ : xi t z = (t : ℂ) • xi t x + (r t : ℂ) • delta z := by
    simpa only [hzpar, complex_smul] using xi_rec t hz
  have hne : (r t : ℂ) ≠ 0 := by exact_mod_cast (r_pos ht).ne'
  have hc : (1 : ℂ) - (t : ℂ) * (t : ℂ) = (r t : ℂ) * (r t : ℂ) := by
    have hh := congrArg Complex.ofReal (r_sq ht)
    push_cast at hh
    linear_combination -hh
  change twistBlock t g (delta x) = _
  rw [← hyx, twist_delta]
  apply smul_right_injective (L2 G) hne
  calc
    (r t : ℂ) • (piDef t g).val (delta y) = xi t x - (t : ℂ) • xi t z := by
      rw [hπ, add_sub_cancel_left]
    _ = (1 - (t : ℂ) * (t : ℂ)) • xi t x - ((t : ℂ) * (r t : ℂ)) • delta z := by
      rw [hξ]
      module
    _ = (r t : ℂ) • ((r t : ℂ) • xi t x - (t : ℂ) • delta z) := by
      rw [hc]
      module

private theorem twist_last {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (g : G) :
    twistBlock t g (delta g) = xi t g := by
  simpa only [mul_one, xi_one] using (twist_delta t g 1).trans (by
    rw [← xi_one t, pi_delta_xi ht, mul_one])

private def partialShift {n : ℕ} (a b : Fin n → G) : B G :=
  ∑ k, InnerProductSpace.rankOne ℂ (delta (a k)) (delta (b k))

private theorem partialShift_basis {n : ℕ} (a b : Fin n → G) (hb : Function.Injective b)
    (k : Fin n) : partialShift a b (delta (b k)) = delta (a k) := by
  classical
  simp only [partialShift, sum_apply, InnerProductSpace.rankOne_apply,
    xi_inner_delta, delta_coord]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    have h : b k ≠ b j := fun e => hj (hb e.symm)
    simp [h]
  · simp

private theorem partialShift_off {n : ℕ} (a b : Fin n → G) {x : G}
    (hx : ∀ k, x ≠ b k) : partialShift a b (delta x) = 0 := by
  classical
  simp only [partialShift, sum_apply, InnerProductSpace.rankOne_apply,
    xi_inner_delta, delta_coord, hx, ite_false, zero_smul, Finset.sum_const_zero]

private theorem orthonormal_delta_family {n : ℕ} (a : Fin n → G) (ha : Function.Injective a) :
    Orthonormal ℂ (fun i => delta (a i)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [xi_inner_delta, delta_coord]
  by_cases h : i = j
  · subst j
    simp
  · have h' : a j ≠ a i := fun e => h (ha e.symm)
    simp [h, h']

private theorem partialShift_le_one {n : ℕ} (a b : Fin n → G)
    (ha : Function.Injective a) (hb : Function.Injective b) : ‖partialShift a b‖ ≤ 1 := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  have hsq : ‖partialShift a b v‖ ^ 2 = ∑ k, ‖inner ℂ (delta (b k)) v‖ ^ 2 := by
    let w (k : Fin n) := inner ℂ (delta (b k)) v
    have hv : partialShift a b v = ∑ k, w k • delta (a k) := by
      simp only [partialShift, sum_apply, InnerProductSpace.rankOne_apply, w]
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ, hv, (orthonormal_delta_family a ha).inner_sum]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hz := congrArg (RCLike.re (K := ℂ)) (RCLike.mul_conj (w k))
    rw [← RCLike.ofReal_pow, RCLike.ofReal_re] at hz
    simpa only [mul_comm] using hz
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [hsq]
  exact (orthonormal_delta_family b hb).sum_inner_products_le v

private theorem star_partialShift {n : ℕ} (a b : Fin n → G) :
    star (partialShift a b) = partialShift b a := by
  simp [partialShift, ContinuousLinearMap.star_eq_adjoint]

private theorem diagonal_bound (F : B G) (a : G → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖a i‖ ≤ C) (hF : ∀ v i, F v i = a i * v i) : ‖F‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow, norm_sq_l2, norm_sq_l2, ← (summable_sq_l2 v).tsum_mul_left]
  apply Summable.tsum_le_tsum _ (summable_sq_l2 (F v)) ((summable_sq_l2 v).mul_left _)
  intro i
  rw [hF, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hC).2 (h i)) (sq_nonneg _)

private def diagonal (a : G → ℂ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, ‖a i‖ ≤ C) : B G := by
  let f (v : L2 G) : L2 G := ⟨fun i => a i * v i, by
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_)
      ((summable_sq_l2 v).mul_left (C^2))
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hC).2 (h i)) (sq_nonneg _)⟩
  let L : L2 G →ₗ[ℂ] L2 G :=
    ⟨⟨f, by
      intro v w
      apply lp.ext
      funext i
      exact mul_add _ _ _⟩, by
      intro z v
      apply lp.ext
      funext i
      exact mul_left_comm _ _ _⟩
  apply L.mkContinuous C
  intro v
  change ‖f v‖ ≤ C * ‖v‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow, norm_sq_l2, norm_sq_l2, ← (summable_sq_l2 v).tsum_mul_left]
  apply Summable.tsum_le_tsum _ (summable_sq_l2 (f v)) ((summable_sq_l2 v).mul_left _)
  intro i
  change ‖a i * v i‖ ^ 2 ≤ _
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hC).2 (h i)) (sq_nonneg _)

private theorem diagonal_apply (a : G → ℂ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, ‖a i‖ ≤ C)
    (v : L2 G) (i : G) : diagonal a C hC h v i = a i * v i := rfl

private theorem diagonal_basis (a : G → ℂ) (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, ‖a i‖ ≤ C)
    (i : G) : diagonal a C hC h (delta i) = a i • delta i := by
  classical
  apply lp.ext
  funext j
  change diagonal a C hC h (delta i) j = a i * (delta i : L2 G) j
  rw [diagonal_apply, delta_coord]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij]

private theorem contraction_inverse_estimate {z : B G} {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (hz : ‖z‖ ≤ t) :
    ∃ Y : B G, Y * (1 - z) = 1 ∧ ‖Y - 1‖ ≤ t / (1 - t) := by
  let u := Units.oneSub z (hz.trans_lt ht.2)
  let Y : B G := (↑u⁻¹ : B G)
  have hY : Y * (1 - z) = 1 := u.inv_val
  refine ⟨Y, hY, ?_⟩
  have hsub : Y - 1 = Y * z := by
    rw [mul_sub, mul_one] at hY
    rw [← hY]
    abel
  have hnorm : ‖Y‖ ≤ ‖Y - 1‖ + 1 := by
    have hone : ‖(1 : B G)‖ ≤ 1 := ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := L2 G)
    calc
      ‖Y‖ = ‖(Y - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖Y - 1‖ + ‖(1 : B G)‖ := norm_add_le _ _
      _ ≤ ‖Y - 1‖ + 1 := add_le_add_right hone _
  have h : ‖Y - 1‖ ≤ (‖Y - 1‖ + 1) * t := by
    calc
      ‖Y - 1‖ = ‖Y * z‖ := congrArg norm hsub
      _ ≤ ‖Y‖ * ‖z‖ := norm_mul_le _ _
      _ ≤ (‖Y - 1‖ + 1) * t := mul_le_mul hnorm hz (norm_nonneg _) (by positivity)
  apply (le_div_iff₀ (sub_pos.mpr ht.2)).2
  linarith

private def pathWeight (t : ℝ) (g e x : G) : ℂ :=
  if x ∈ rootPath g ∧ x ≠ e then r t else 1

private theorem r_le_one (t : ℝ) : r t ≤ 1 := by
  calc
    r t ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg t))
    _ = 1 := Real.sqrt_one

private theorem pathWeight_norm {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (g e x : G) :
    ‖pathWeight t g e x‖ ≤ 1 := by
  unfold pathWeight
  split
  · simpa [Real.norm_of_nonneg (r_pos ht).le] using r_le_one t
  · simp

private def pathDiagonal {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (g e : G) : B G :=
  diagonal (pathWeight t g e) 1 zero_le_one (pathWeight_norm ht g e)

private theorem pathDiagonal_basis {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (g e x : G) :
    pathDiagonal ht g e (delta x) = pathWeight t g e x • delta x :=
  diagonal_basis _ _ _ _ x

private theorem pathDiagonal_norm {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (g e : G) :
    ‖pathDiagonal ht g e‖ ≤ 1 :=
  diagonal_bound _ _ zero_le_one (pathWeight_norm ht g e) (diagonal_apply _ _ _ _)

private theorem pathDiagonal_sub_one {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (g e : G) :
    ‖pathDiagonal ht g e - 1‖ ≤ 1 - r t := by
  apply diagonal_bound _ (fun x => pathWeight t g e x - 1) (sub_nonneg.mpr (r_le_one _))
  · intro i
    unfold pathWeight
    split
    · have he : (r t : ℂ) - 1 = ((r t - 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (r_le_one _))]
      linarith
    · simp [sub_nonneg.mpr (r_le_one _)]
  · intro v i
    change diagonal _ _ _ _ v i - v i = _
    rw [diagonal_apply]
    ring

private abbrev pathSrc (g : G) (k : Fin (wordLength g)) := prefixVertex g k
private abbrev pathDst (g : G) (k : Fin (wordLength g)) := prefixVertex g (k.val + 1)

private def pathShift (g : G) : B G := partialShift (pathDst g) (pathSrc g)

private theorem pathSrc_injective (g : G) : Function.Injective (pathSrc g) := by
  intro i j h
  exact Fin.ext (prefix_injective_on g i.isLt.le j.isLt.le h)

private theorem pathDst_injective (g : G) : Function.Injective (pathDst g) := by
  intro i j h
  have he := prefix_injective_on g (Nat.succ_le_of_lt i.isLt) (Nat.succ_le_of_lt j.isLt) h
  exact Fin.ext (by omega)

private theorem twist_factorization {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (g : G) (X : B G)
    (hXv : ∀ v, X v = pathDiagonal ht g 1 v + (t : ℂ) • X (star (pathShift g) v)) :
    twistBlock t g = X * pathDiagonal ht g g - (t : ℂ) • pathShift g := by
  let n := wordLength g
  let p := prefixVertex g
  let src := pathSrc g
  let dst := pathDst g
  let S := pathShift g
  let R := pathDiagonal ht g g
  have hsrc : Function.Injective src := pathSrc_injective g
  have hdst : Function.Injective dst := pathDst_injective g
  have hSb (k : Fin n) : S (delta (p k)) = delta (p (k+1)) := partialShift_basis _ _ hsrc k
  have hSstar (k : Fin n) : star S (delta (p (k+1))) = delta (p k) := by
    rw [show star S = partialShift src dst from star_partialShift _ _]
    exact partialShift_basis _ _ hdst k
  have hSoff (x : G) (hx : x ∉ rootPath g) : S (delta x) = 0 := by
    exact partialShift_off _ _ fun j h => hx (h.symm ▸ prefix_mem_rootPath g j.isLt.le)
  have hSstaroff (x : G) (hx : x ∉ rootPath g) : star S (delta x) = 0 := by
    rw [show star S = partialShift src dst from star_partialShift _ _]
    exact partialShift_off _ _ fun j h => hx (h.symm ▸ prefix_mem_rootPath g (Nat.succ_le_of_lt j.isLt))
  have hp0 : p 0 = 1 := prefix_zero g
  have hpn : p n = g := prefix_full g
  have hXpath : ∀ k ≤ n, X (delta (p k)) = xi t (p k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hstar0 : star S (delta (p 0)) = 0 := by
        rw [show star S = partialShift src dst from star_partialShift _ _]
        apply partialShift_off
        intro j hj
        have he := prefix_injective_on g (Nat.zero_le _) (Nat.succ_le_of_lt j.isLt) hj
        omega
      rw [hXv, hstar0, map_zero, smul_zero, add_zero, hp0, xi_one, pathDiagonal_basis]
      simp [pathWeight]
    | succ k ih =>
      intro hk
      have hp : p (k+1) ≠ 1 := by
        intro h
        rw [← hp0] at h
        have he := prefix_injective_on g hk (Nat.zero_le _) h
        omega
      have hpar : parent (p (k+1)) = p k := by
        change parent (prefixVertex g (k+1)) = prefixVertex g k
        rw [parent_prefix, prefix_length _ _ hk, Nat.add_sub_cancel, prefix_prefix _ _ _ (by omega)]
      have hw : pathWeight t g 1 (p (k+1)) = (r t : ℂ) := by
        unfold pathWeight
        rw [ite_eq_left (show p (k+1) ∈ rootPath g ∧ p (k+1) ≠ 1 from ⟨prefix_mem_rootPath g hk, hp⟩)]
      rw [hXv, hSstar ⟨k, by omega⟩, ih (by omega), pathDiagonal_basis, xi_rec t hp,
        hpar, hw, complex_smul t, complex_smul (r t), add_comm]
  have hT : twistBlock t g = X * R - (t : ℂ) • S := by
    apply delta_ext
    intro x
    change twistBlock t g (delta x) = X (R (delta x)) - (t : ℂ) • S (delta x)
    rw [pathDiagonal_basis, map_smul]
    by_cases hx : x ∈ rootPath g
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
      have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
      rw [hXpath k hkn]
      change twistBlock t g (delta (p k)) =
        pathWeight t g g (p k) • xi t (p k) - (t : ℂ) • S (delta (p k))
      by_cases he : k = n
      · subst k
        have hsg : S (delta g) = 0 := by
          apply partialShift_off
          intro j hj
          have he := prefix_injective_on g le_rfl j.isLt.le (hpn.trans hj)
          omega
        rw [hpn, hsg, twist_last ht]
        simp [pathWeight]
      · have hlt : k < n := by omega
        have hne : p k ≠ g := by
          intro hh
          rw [← hpn] at hh
          exact he (prefix_injective_on g hkn le_rfl hh)
        have hw : pathWeight t g g (p k) = (r t : ℂ) := by
          unfold pathWeight
          rw [ite_eq_left (show p k ∈ rootPath g ∧ p k ≠ g from ⟨prefix_mem_rootPath g hkn, hne⟩)]
        rw [hSb ⟨k,hlt⟩, twist_on_path ht g k hlt, hw]
    · have hxD : pathWeight t g 1 x = 1 := by simp [pathWeight, hx]
      have hxR : pathWeight t g g x = 1 := by simp [pathWeight, hx]
      rw [twist_fixed_off_path ht g x hx, hxR, one_smul, hSoff x hx, smul_zero, sub_zero,
        hXv, hSstaroff x hx, map_zero, smul_zero, add_zero, pathDiagonal_basis, hxD, one_smul]
  exact hT

private theorem norm_product_sub_one (D Y : B G) (hD : ‖D‖ ≤ 1) :
    ‖D * Y - 1‖ ≤ ‖Y - 1‖ + ‖D - 1‖ := by
  have he : D * Y - 1 = D * (Y - 1) + (D - 1) := by
    rw [mul_sub, mul_one]
    abel
  rw [he]
  have hm := (norm_mul_le D (Y - 1)).trans (mul_le_of_le_one_left (norm_nonneg _) hD)
  exact (norm_add_le _ _).trans (add_le_add hm le_rfl)

private theorem norm_factored_sub_one (X R Z : B G) (hR : ‖R‖ ≤ 1) :
    ‖X * R - Z - 1‖ ≤ ‖X - 1‖ + ‖R - 1‖ + ‖Z‖ := by
  have he : X * R - Z - 1 = (X - 1) * R + (R - 1) - Z := by
    rw [sub_mul, one_mul]
    abel
  rw [he]
  have hm := (norm_mul_le (X - 1) R).trans (mul_le_of_le_one_right (norm_nonneg _) hR)
  apply (norm_sub_le _ _).trans
  exact add_le_add ((norm_add_le _ _).trans (add_le_add hm le_rfl)) le_rfl

private theorem norm_twist_bound {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (g : G) :
    ‖twistBlock t g - 1‖ ≤ c t := by
  let S := pathShift g
  let D := pathDiagonal ht g 1
  let R := pathDiagonal ht g g
  have hs : ‖S‖ ≤ 1 := partialShift_le_one _ _ (pathDst_injective g) (pathSrc_injective g)
  have hs' : ‖star S‖ ≤ 1 := by
    rw [show star S = partialShift (pathSrc g) (pathDst g) from star_partialShift _ _]
    exact partialShift_le_one _ _ (pathSrc_injective g) (pathDst_injective g)
  have hsm (F : B G) (hF : ‖F‖ ≤ 1) : ‖(t : ℂ) • F‖ ≤ t := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hF ht.1.le
  obtain ⟨Y,hY,hYn⟩ := contraction_inverse_estimate ht (hsm (star S) hs')
  let X := D * Y
  have hX : X * (1 - (t : ℂ) • star S) = D := by
    change D * Y * _ = D
    rw [mul_assoc, hY, mul_one]
  rw [mul_sub, mul_one] at hX
  have hXv (v : L2 G) : X v = D v + (t : ℂ) • X (star S v) := by
    have he := DFunLike.congr_fun (sub_eq_iff_eq_add.mp hX) v
    change X v = D v + X ((t : ℂ) • star S v) at he
    simpa only [map_smul] using he
  have hT : twistBlock t g = X * R - (t : ℂ) • S := twist_factorization ht g X hXv
  have hnX : ‖X - 1‖ ≤ t / (1-t) + (1-r t) := by
    exact (norm_product_sub_one D Y (pathDiagonal_norm ht g 1)).trans
      (add_le_add hYn (pathDiagonal_sub_one ht g 1))
  rw [hT]
  apply (norm_factored_sub_one X R ((t : ℂ) • S) (pathDiagonal_norm ht g g)).trans
  apply (add_le_add (add_le_add hnX (pathDiagonal_sub_one ht g g)) (hsm S hs)).trans
  unfold c
  linarith
/-- Proof of Lemma 2.1, the bound `‖π_t(g) - λ(g)‖ ≤ c t`. -/
theorem pi_close {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (g : G) :
    ‖(piDef t g).val - (leftReg G g).val‖ ≤ c t := by
  rw [← twist_sub_mul_regular]
  exact (norm_mul_coe_unitary (twistBlock t g - 1) (leftReg G g)).le.trans (norm_twist_bound ht g)
def generator (t : ℝ) (g : G) := (leftReg G g).val ⊗ₒ (piDef t g).val
def P (t : ℝ) := cstarGen (Set.range (generator t))
/-- Lemma 2.1, the unitary `W t` conjugating `λ ⊗ λ` onto `λ ⊗ π_t`, with `‖W t - 1‖ ≤ c t`. -/
theorem W_conjugates {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    W t ∈ unitary _ ∧ (∀ g, W t * generator 0 g * star (W t) = generator t g) ∧
    ‖W t - 1‖ ≤ c t := by
  let u (x : G) : unitary (B G) := piDef t x * star (leftReg G x)
  have hW : W t ∈ unitary (B (G × G)) := blockDiag_unitary u (twist_bounded t)
  refine ⟨hW, ?_, ?_⟩
  · intro g
    have hc : W t * generator 0 g = generator t g * W t := by
      apply ContinuousLinearMap.ext
      intro v
      apply lp.ext
      funext ⟨j,l⟩
      obtain ⟨x, rfl⟩ : ∃ x, g * x = j := ⟨g⁻¹ * j, by simp⟩
      change (W t (generator 0 g v)) (g*x,l) = (generator t g (W t v)) (g*x,l)
      rw [← row_apply, ← row_apply]
      simp only [W, generator, pi_zero, row_block, row_tensor_regular]
      have h : twistBlock t (g*x) * (leftReg G g).val = (piDef t g).val * twistBlock t x := by
        simp only [twistBlock, map_mul, Submonoid.coe_mul, star_mul, mul_assoc,
          Unitary.star_mul_self_of_mem (leftReg G g).prop, mul_one]
      exact congrArg (fun F : B G => F (row x v) l) h
    rw [hc, mul_assoc, Unitary.mul_star_self_of_mem hW, mul_one]
  · have hn : ∀ x, ‖twistBlock t x - 1‖ ≤ c t := by
      intro x
      have h : twistBlock t x - 1 = ((piDef t x).val - (leftReg G x).val) * star (leftReg G x).val := by
        rw [sub_mul, Unitary.mul_star_self_of_mem (leftReg G x).prop]
        rfl
      rw [h]
      exact (norm_mul_coe_unitary _ (star (leftReg G x))).le.trans (pi_close ht x)
    have hb : UniformBound (fun i => twistBlock t i - 1) := ⟨c t, hn⟩
    calc
      ‖W t - 1‖ = ‖blockDiag _ hb‖ := congrArg norm (block_sub_one _ _ hb)
      _ = ⨆ i, ‖twistBlock t i - 1‖ := norm_blockDiag _ hb
      _ ≤ c t := ciSup_le hn
theorem inverseRegular_bounded : UniformBound (fun x => star (leftReg G x).val) := by
  refine ⟨1, fun x => ?_⟩
  change ‖((star (leftReg G x) : unitary (B G)) : B G)‖ ≤ 1
  exact unitary_norm_le_one (star (leftReg G x))
def absorptionUnitary := conjEquiv (Equiv.prodComm G G)
  (blockDiag _ inverseRegular_bounded)

private theorem rightLeg_row (b : B G) (j : G) (v : L2 (G × G)) :
    row j (rightLeg G b v) = b (row j v) :=
  row_block (fun _ => b) _ j v

private theorem eq_of_rows {f g : B (G × G)} (h : ∀ j v, row j (f v) = row j (g v)) :
    f = g := by
  apply ContinuousLinearMap.ext
  intro v
  apply lp.ext
  funext ⟨j,l⟩
  exact congrArg (fun z : L2 G => z l) (h j v)

private def rightLegHom : B G →⋆ₐ[ℂ] B (G × G) where
  toFun := rightLeg G
  map_zero' := by
    apply eq_of_rows
    intro j v
    rw [rightLeg_row]
    rfl
  map_one' := by
    apply eq_of_rows
    intro j v
    rw [rightLeg_row]
    rfl
  map_mul' a b := blockDiag_mul (fun _ => a) (fun _ => b)
    ⟨‖a‖, fun _ => le_rfl⟩ ⟨‖b‖, fun _ => le_rfl⟩ ⟨‖a*b‖, fun _ => le_rfl⟩ |>.symm
  map_add' a b := by
    apply eq_of_rows
    intro j v
    change row j (rightLeg G (a+b) v) = row j (rightLeg G a v + rightLeg G b v)
    rw [rightLeg_row, map_add, rightLeg_row, rightLeg_row]
    rfl
  map_star' a := (blockDiag_star (fun _ => a) ⟨‖a‖, fun _ => le_rfl⟩
    ⟨‖star a‖, fun _ => le_rfl⟩).symm
  commutes' z := by
    simp only [Algebra.algebraMap_eq_smul_one]
    apply eq_of_rows
    intro j v
    change row j (rightLeg G (z • 1) v) = row j (z • v)
    rw [rightLeg_row, map_smul]
    rfl

private theorem rightLeg_injective : Function.Injective rightLegHom := by
  classical
  intro a b h
  apply delta_ext
  intro i
  have he := congrArg (fun F : B (G × G) => row (1 : G) (F (delta (1,i)))) h
  change row 1 (rightLeg G a (delta (1,i))) = row 1 (rightLeg G b (delta (1,i))) at he
  simpa only [rightLeg_row, row_delta, ite_self, ite_true] using he

private theorem reindex_swap_coord (v : L2 (G × G)) (i j : G) :
    reindex (Equiv.prodComm G G) v (i,j) = v (j,i) :=
  (exists_reindex (Equiv.prodComm G G)).choose_spec v (j,i)

private theorem reindex_swap_symm_delta (i j : G) :
    (reindex (Equiv.prodComm G G)).symm (delta (i,j)) = delta (j,i) := by
  classical
  apply (reindex (Equiv.prodComm G G)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply lp.ext
  funext ⟨k,l⟩
  simp only [reindex_swap_coord, delta_coord, Prod.mk.injEq]
  by_cases h₁ : i = k <;> by_cases h₂ : j = l <;> simp [h₁, h₂]

private theorem regular_star_delta (g x : G) :
    (star (leftReg G g).val) (delta x) = delta (g⁻¹*x) := by
  have h : (leftReg G g).val (delta (g⁻¹*x)) = delta x := by simp [regular_delta]
  rw [← h]
  exact DFunLike.congr_fun (Unitary.star_mul_self_of_mem (leftReg G g).prop) _

private theorem absorption_delta (i k : G) :
    absorptionUnitary (delta (i,k)) = delta (k⁻¹*i,k) := by
  classical
  apply lp.ext
  funext ⟨j,l⟩
  change (conjEquiv (Equiv.prodComm G G) (blockDiag _ inverseRegular_bounded)) (delta (i,k)) (j,l) = _
  rw [conjEquiv, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, reindex_swap_symm_delta,
    reindex_swap_coord, blockDiag, (exists_blockDiag _ inverseRegular_bounded).choose_spec]
  by_cases h : k = l <;> simp [h, delta_coord, regular_star_delta, Prod.mk.injEq]

private theorem absorption_unitary : absorptionUnitary ∈ unitary (B (G × G)) := by
  let u (x : G) := star (leftReg G x)
  let e := conjEquiv (Equiv.prodComm G G)
  have h : blockDiag _ inverseRegular_bounded ∈ unitary (B (G × G)) :=
    blockDiag_unitary u inverseRegular_bounded
  change e (blockDiag _ inverseRegular_bounded) ∈ unitary (B (G × G))
  rw [Unitary.mem_iff]
  constructor
  · rw [← map_star, ← map_mul, Unitary.star_mul_self_of_mem h, map_one]
  · rw [← map_star, ← map_mul, Unitary.mul_star_self_of_mem h, map_one]

private theorem absorption_generator (g : G) :
    absorptionUnitary * generator 0 g * star absorptionUnitary = rightLeg G (leftReg G g).val := by
  classical
  have hgen (i k : G) : generator 0 g (delta (i,k)) = delta (g*i,g*k) := by
    apply lp.ext
    funext ⟨j,l⟩
    simp only [generator, pi_zero, tensor_coeff, regular_delta, delta_coord, Prod.mk.injEq]
    by_cases h : g*i = j <;> simp [h]
  have hleg (i k : G) : rightLeg G (leftReg G g).val (delta (i,k)) = delta (i,g*k) := by
    apply lp.ext
    funext ⟨j,l⟩
    rw [← row_apply, rightLeg_row, row_delta]
    by_cases h : i = j <;> simp [h, regular_delta, delta_coord, Prod.mk.injEq]
  have h : absorptionUnitary * generator 0 g = rightLeg G (leftReg G g).val * absorptionUnitary := by
    apply delta_ext
    rintro ⟨i,k⟩
    change absorptionUnitary (generator 0 g (delta (i,k))) =
      rightLeg G (leftReg G g).val (absorptionUnitary (delta (i,k)))
    rw [hgen, absorption_delta, absorption_delta, hleg]
    simp [mul_assoc]
  rw [h, mul_assoc, Unitary.mul_star_self_of_mem absorption_unitary, mul_one]

private theorem map_cstarGen {ι κ : Type*} (f : B ι →⋆ₐ[ℂ] B κ) (hf : Isometry f)
    (s : Set (B ι)) : (cstarGen s).alg.map f = (cstarGen (f '' s)).alg := by
  change (StarAlgebra.adjoin ℂ s).topologicalClosure.map f = _
  rw [← StarSubalgebra.topologicalClosure_map _ f hf.isClosedEmbedding.isClosedMap hf.continuous,
    StarAlgHom.map_adjoin]
  rfl

theorem absorption_iso : ∃ σ : (P 0).Elem ≃⋆ₐ[ℂ] A.Elem, ∀ p,
    absorptionUnitary * p.val * star absorptionUnitary = rightLeg G (σ p).val := by
  let e : B (G × G) ≃⋆ₐ[ℂ] B (G × G) := Unitary.conjStarAlgAut ℂ _ ⟨_, absorption_unitary⟩
  let f := e.toStarAlgHom
  let leg := rightLegHom
  have hgen : f '' Set.range (generator 0) = leg '' Set.range (fun g => (leftReg G g).val) := by
    rw [← Set.range_comp, ← Set.range_comp]
    apply congrArg Set.range
    funext g
    exact absorption_generator g
  have hmap : (P 0).alg.map f = A.alg.map leg := by
    change (cstarGen (Set.range (generator 0))).alg.map f =
      (cstarGen (Set.range fun g => (leftReg G g).val)).alg.map leg
    rw [map_cstarGen f (NonUnitalStarAlgHom.isometry f e.injective),
      map_cstarGen leg (NonUnitalStarAlgHom.isometry leg rightLeg_injective), hgen]
  let f' := (f.comp (P 0).alg.subtype).codRestrict (A.alg.map leg) (fun p => by
    rw [← hmap]
    exact ⟨p.val, p.prop, rfl⟩)
  let leg' := (leg.comp A.alg.subtype).codRestrict (A.alg.map leg) (fun a => ⟨a.val, a.prop, rfl⟩)
  have h₁ : Function.Bijective f' := by
    constructor
    · intro a b hab
      exact Subtype.ext (e.injective (congrArg Subtype.val hab))
    · intro b
      have hb : b.val ∈ (P 0).alg.map f := by rw [hmap]; exact b.prop
      obtain ⟨a, ha, eqa⟩ := hb
      exact ⟨⟨a, ha⟩, Subtype.ext eqa⟩
  have h₂ : Function.Bijective leg' := by
    constructor
    · intro a b hab
      exact Subtype.ext (rightLeg_injective (congrArg Subtype.val hab))
    · intro b
      obtain ⟨a, ha, eqa⟩ := b.prop
      exact ⟨⟨a, ha⟩, Subtype.ext eqa⟩
  let a : (P 0).Elem ≃⋆ₐ[ℂ] ↥(A.alg.map leg) := StarAlgEquiv.ofBijective f' h₁
  let b : A.Elem ≃⋆ₐ[ℂ] ↥(A.alg.map leg) := StarAlgEquiv.ofBijective leg' h₂
  refine ⟨a.trans b.symm, fun p => ?_⟩
  exact congrArg Subtype.val ((b.apply_symm_apply (a p)).symm)
def sigmaP := absorption_iso.choose

/-- For `0 ≤ t ≤ 1/2` the constant `c t` is at most `4t`. -/
theorem c_le_four_mul {t : ℝ} (ht : t ∈ Set.Icc 0 (1/2)) : c t ≤ 4 * t := by
  obtain ⟨h₀, h₁⟩ := ht
  have hs : r t ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith)
  have hr₀ : 0 ≤ r t := Real.sqrt_nonneg _
  have hr₁ : r t ≤ 1 := by nlinarith
  have hr : 1 - r t ≤ t ^ 2 := by nlinarith [mul_nonneg hr₀ (sub_nonneg.mpr hr₁)]
  have hd : t / (1-t) ≤ 2*t := by
    apply (div_le_iff₀ (by linarith : 0 < 1-t)).2
    nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]
  unfold c
  nlinarith [mul_nonneg h₀ (sub_nonneg.mpr h₁)]

end CloseCStarAlgebras
