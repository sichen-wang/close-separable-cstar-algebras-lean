module

public import CloseCStarAlgebras.Deformation.Representation
public import CloseCStarAlgebras.FreeGroup.Tree

/-! # Expansion along geodesics

The expansion of the vectors `xi` along geodesics of the tree of the free group (the formula for
the vectors `ξ` in the proof of Lemma 2.1), their inner products, and the parameter zero.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

private theorem prefix_word (x : G) (n : ℕ) :
    (prefixVertex x n).toWord = x.toWord.take n := by
  rw [prefixVertex, FreeGroup.toWord_mk,
    (FreeGroup.isReduced_toWord.infix (List.take_prefix n x.toWord).isInfix).reduce_eq]

private theorem prefix_length_min (x : G) (n : ℕ) :
    wordLength (prefixVertex x n) = min n (wordLength x) := by
  rw [wordLength, prefix_word, List.length_take]
  rfl

private theorem prefix_length (x : G) {n : ℕ} (hn : n ≤ wordLength x) :
    wordLength (prefixVertex x n) = n :=
  (prefix_length_min x n).trans (min_eq_left hn)

private theorem xi_parent (t : ℝ) (x : G) (hx : x ≠ 1) :
    xi t x = t • xi t (parent x) + r t • delta x := by
  have hpos : 0 < wordLength x := by
    by_contra! h
    apply hx
    apply FreeGroup.norm_eq_zero.mp
    change wordLength x = 0
    omega
  let n := wordLength x - 1
  have hn : wordLength x = n + 1 := by omega
  have hp : parent x = prefixVertex x n := by simp only [parent, prefixVertex, List.dropLast_eq_take]; rfl
  have hlen : wordLength (parent x) = n := by rw [hp]; exact prefix_length x (by omega)
  have hprefix {j : ℕ} (hj : j ≤ n) : prefixVertex (parent x) j = prefixVertex x j := by
    rw [hp, prefixVertex, prefix_word, List.take_take, min_eq_left hj]
    rfl
  have hend : prefixVertex x (n + 1) = x := by
    rw [← hn, prefixVertex, wordLength, List.take_length, FreeGroup.mk_toWord]
  unfold xi
  rw [hn, hlen, Finset.sum_range_succ, hend, Nat.sub_self, pow_zero, mul_one,
    smul_add, Finset.smul_sum, smul_smul, ← add_assoc]
  rw [pow_succ, mul_comm (t ^ n)]
  have hsum :
      (∑ j ∈ Finset.range n, (r t * t ^ (n + 1 - (j + 1))) • delta (prefixVertex x (j + 1))) =
        ∑ j ∈ Finset.range n, t • (r t * t ^ (n - (j + 1))) • delta (prefixVertex (parent x) (j + 1)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [hprefix (by omega), smul_smul, show n + 1 - (j + 1) = n - (j + 1) + 1 by omega,
      pow_succ]
    congr 1
    ring
  rw [hsum]

/-- Proof of Lemma 2.1, the expansion of the vectors `ξ` along the geodesic. -/
theorem geodesic_expansion {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (x : G) :
    xi t 1 = delta 1 ∧ (x ≠ 1 → xi t x = t • xi t (parent x) + r t • delta x) ∧
    xi t x = (t^wordLength x) • delta 1 +
      ∑ j ∈ Finset.range (wordLength x), (r t * t^(wordLength x-(j+1))) • delta (prefixVertex x (j+1)) := by
  clear ht
  exact ⟨by simp [xi, wordLength], xi_parent t x, rfl⟩

private def commonLength (u v : List (ℕ × Bool)) : ℕ :=
  ((u.zip v).takeWhile (fun p => p.1 == p.2)).length

private theorem common_length_bound (u v : List (ℕ × Bool)) :
    commonLength u v ≤ min u.length v.length := by
  rw [← List.length_zip]
  exact (List.takeWhile_prefix _).length_le

private theorem take_eq_iff (u v : List (ℕ × Bool)) {n : ℕ} (hu : n ≤ u.length)
    (hv : n ≤ v.length) : u.take n = v.take n ↔ n ≤ commonLength u v := by
  induction n generalizing u v with
  | zero => simp
  | succ n ih =>
    cases u with
    | nil => simp at hu
    | cons a u =>
      cases v with
      | nil => simp at hv
      | cons b v =>
        by_cases hab : a = b
        · subst b
          simpa [commonLength] using ih u v (by simpa using hu) (by simpa using hv)
        · simp [commonLength, hab]

private theorem delta_coord (x y : G) : delta x y = if x = y then 1 else 0 := by
  classical
  by_cases h : x = y
  · subst y
    simp [delta]
  · simp [delta, h, Ne.symm h]

private theorem real_smul_coord (a : ℝ) (f : L2 G) (z : G) :
    (a • f) z = (a : ℂ) * f z := rfl

private theorem xi_coords (t : ℝ) (x z : G) :
    xi t x z =
      (t : ℂ) ^ wordLength x * (if (1 : G) = z then 1 else 0) +
        ∑ j ∈ Finset.range (wordLength x),
          (r t : ℂ) * (t : ℂ) ^ (wordLength x - (j + 1)) *
            (if prefixVertex x (j + 1) = z then 1 else 0) := by
  simp only [xi, lp.coeFn_add, Pi.add_apply, lp.coeFn_sum, Finset.sum_apply, real_smul_coord,
    Complex.ofReal_pow, Complex.ofReal_mul, delta_coord]

private theorem prefix_ne_one (x : G) {n : ℕ} (hn : n ≤ wordLength x) (hpos : n ≠ 0) :
    prefixVertex x n ≠ 1 := by
  intro h
  have := congrArg wordLength h
  rw [prefix_length x hn] at this
  exact hpos (this.trans (by simp [wordLength]))

private theorem xi_root_coord (t : ℝ) (x : G) :
    xi t x 1 = (t : ℂ) ^ wordLength x := by
  rw [xi_coords, ite_eq_left rfl, mul_one]
  apply add_eq_left.mpr
  apply Finset.sum_eq_zero
  intro j hj
  rw [ite_eq_right (prefix_ne_one x (Finset.mem_range.mp hj) (Nat.succ_ne_zero j)), mul_zero]

private theorem xi_prefix_coord (t : ℝ) (x y : G) {j : ℕ} (hj : j < wordLength x) :
    xi t y (prefixVertex x (j + 1)) =
      if j < commonLength x.toWord y.toWord then
        (r t : ℂ) * (t : ℂ) ^ (wordLength y - (j + 1)) else 0 := by
  have hk : commonLength x.toWord y.toWord ≤ wordLength y :=
    (common_length_bound x.toWord y.toWord).trans (min_le_right _ _)
  have hshort (h : ¬ j < wordLength y) :
      prefixVertex y (j + 1) ≠ prefixVertex x (j + 1) := by
    intro he
    have hlen := congrArg wordLength he
    rw [prefix_length_min y, min_eq_right (by omega : wordLength y ≤ j + 1),
      prefix_length x hj] at hlen
    omega
  rw [xi_coords, ite_eq_right (prefix_ne_one x hj (Nat.succ_ne_zero j)).symm, mul_zero, zero_add]
  rw [Finset.sum_eq_single j]
  · by_cases hjy : j < wordLength y
    · have he : prefixVertex y (j + 1) = prefixVertex x (j + 1) ↔
          j < commonLength x.toWord y.toWord := by
        rw [← FreeGroup.toWord_inj, prefix_word, prefix_word, eq_comm]
        exact take_eq_iff x.toWord y.toWord hj hjy
      by_cases h : j < commonLength x.toWord y.toWord <;> simp [h, he]
    · have hfalse : ¬ j < commonLength x.toWord y.toWord := by omega
      simp [hfalse, hshort hjy]
  · intro i hi hij
    have hi' := Finset.mem_range.mp hi
    have hne : prefixVertex y (i + 1) ≠ prefixVertex x (j + 1) := by
      intro he
      have hh := congrArg wordLength he
      rw [prefix_length y hi', prefix_length x hj] at hh
      omega
    simp [hne]
  · intro h
    simp [hshort (fun hjy => h (Finset.mem_range.mpr hjy))]

private theorem inner_real_delta (a : ℝ) (x : G) (f : L2 G) :
    inner ℂ (a • delta x) f = (a : ℂ) * f x := by
  classical
  have h : inner ℂ (delta x) f = f x := by
    rw [lp.inner_eq_tsum]
    have hterm (j : G) :
        inner ℂ (delta x j) (f j) = if j = x then f x else 0 := by
      rcases eq_or_ne j x with rfl | hj
      · simp [delta_coord]
      · simp [delta_coord, hj, Ne.symm hj]
    simp_rw [hterm]
    simp
  calc
    _ = a • inner ℂ (delta x) f := inner_smul_real_left (𝕜 := ℂ) (delta x) f a
    _ = _ := by rw [h]; rfl

private theorem gram_telescope {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (n k : ℕ) (hk : 2 * k ≤ n) :
    t ^ n + ∑ j ∈ Finset.range k, r t ^ 2 * t ^ (n - 2 * (j + 1)) =
      t ^ (n - 2 * k) := by
  have ht' : 0 ≤ 1 - t ^ 2 := by
    have h₀ := ht.1
    have h₁ := ht.2
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁.le) (show 0 ≤ 1 + t by linarith)]
  have hr : r t ^ 2 = 1 - t ^ 2 := Real.sq_sqrt ht'
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih (by omega),
      show n - 2 * k = n - 2 * (k + 1) + 2 by omega, pow_add, hr]
    ring

theorem xi_gram {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (x y : G) :
    inner ℂ (xi t x) (xi t y) = ((t:ℂ)^treeDist x y) := by
  let k := commonLength x.toWord y.toWord
  let n := wordLength x + wordLength y
  have hb := common_length_bound x.toWord y.toWord
  change k ≤ min (wordLength x) (wordLength y) at hb
  have hx := hb.trans (min_le_left _ _)
  have hy := hb.trans (min_le_right _ _)
  have hd : treeDist x y = n - 2 * k := by
    rw [prefix_distance]
    change n - 2 * wordLength (prefixVertex x k) = _
    rw [prefix_length x hx]
  rw [hd]
  conv_lhs => rw [xi]
  rw [inner_add_left, sum_inner, inner_real_delta, xi_root_coord, Complex.ofReal_pow, ← pow_add]
  change (t : ℂ) ^ n + _ = _
  have hsum : (∑ j ∈ Finset.range (wordLength x),
      inner ℂ ((r t * t ^ (wordLength x - (j + 1))) • delta (prefixVertex x (j + 1))) (xi t y)) =
        ∑ j ∈ Finset.range k, (r t : ℂ) ^ 2 * (t : ℂ) ^ (n - 2 * (j + 1)) := by
    calc
      _ = ∑ j ∈ Finset.range (wordLength x),
          if j < k then (r t : ℂ) ^ 2 * (t : ℂ) ^ (n - 2 * (j + 1)) else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [inner_real_delta, xi_prefix_coord t x y (Finset.mem_range.mp hj)]
        by_cases hjk : j < k
        · rw [ite_eq_left hjk, ite_eq_left hjk, Complex.ofReal_mul, Complex.ofReal_pow,
            show n - 2 * (j + 1) =
              (wordLength x - (j + 1)) + (wordLength y - (j + 1)) by dsimp [n]; omega,
            pow_add]
          ring
        · rw [ite_eq_right hjk, ite_eq_right hjk, mul_zero]
      _ = _ := by
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
  rw [hsum]
  exact_mod_cast gram_telescope ht n k (by dsimp [n]; omega)

private theorem block_diag_one (h : UniformBound (fun _ : G => (1 : B G))) :
    blockDiag (fun _ : G => (1 : B G)) h = 1 := by
  classical
  have hdelta (p : G × G) : blockDiag (fun _ : G => (1 : B G)) h (delta p) = delta p := by
    obtain ⟨i, k⟩ := p
    apply lp.ext
    funext p
    obtain ⟨j, l⟩ := p
    unfold blockDiag
    rw [(exists_blockDiag _ h).choose_spec]
    by_cases h : i = j
    · subst j
      by_cases h : k = l
      · subst l; simp [delta]
      · simp [delta, Ne.symm h]
    · simp [delta, h, Ne.symm h]
  apply lp.ext_continuousLinearMap (by norm_num)
  intro p
  apply ContinuousLinearMap.ext
  intro a
  simp only [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
    one_apply_eq_self]
  have hs : (lp.single 2 p a : L2 (G × G)) = a • delta p := by
    apply lp.ext
    funext q
    rcases eq_or_ne q p with rfl | hq
    · simp [delta, lp.coeFn_smul, Pi.smul_apply]
    · simp [delta, lp.coeFn_smul, Pi.smul_apply, hq]
  rw [hs, map_smul, hdelta]

theorem zero_parameter : piDef 0 = leftReg G ∧ W 0 = 1 ∧ c 0 = 0 := by
  have hp : piDef 0 = leftReg G := by simp [piDef]
  refine ⟨hp, ?_, by norm_num [c, r]⟩
  have htwist : twistBlock 0 = fun _ => 1 := by
    funext x
    rw [twistBlock, hp]
    exact congrArg Subtype.val (Unitary.mul_star_self (leftReg G x))
  unfold W
  generalize twist_bounded 0 = h
  revert h
  rw [htwist]
  exact block_diag_one

end CloseCStarAlgebras
