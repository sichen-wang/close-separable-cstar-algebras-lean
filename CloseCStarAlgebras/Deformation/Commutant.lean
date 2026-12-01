module

public import CloseCStarAlgebras.Deformation.Representation

/-! # The norm identity

For `P 0` the norm of a sum of products with right translations equals the norm of the
corresponding sum in the spatial tensor product, while for the deformed generators of `P t` it is
strictly larger (Lemma 2.2).
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

open scoped ENNReal InnerProductSpace

variable {ι κ μ : Type*}

open Classical in
private theorem delta_coord (i j : ι) :
    delta i j = (if i = j then 1 else 0 : ℂ) := by
  by_cases h : i = j
  · subst j
    simp [delta]
  · rw [ite_eq_right h, delta, lp.single_apply_ne _ _ _ (Ne.symm h)]

private theorem delta_norm (i : ι) : ‖delta i‖ = 1 := by
  classical
  simp [delta]

private theorem delta_ext {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T S : L2 ι →L[ℂ] E} (h : ∀ i, T (delta i) = S (delta i)) : T = S := by
  classical
  apply lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  intro i
  apply ContinuousLinearMap.ext
  intro a
  change T (lp.single 2 i a) = S (lp.single 2 i a)
  have ha : lp.single 2 i a = a • delta i := by
    apply lp.ext
    funext j
    by_cases hij : j = i
    · subst j
      simp [delta]
    · rw [lp.single_apply_ne _ _ _ hij]
      change 0 = a * delta i j
      rw [delta_coord, ite_eq_right (Ne.symm hij), mul_zero]
  rw [ha, map_smul, map_smul, h]

private theorem coeff_ext {T S : B ι}
    (h : ∀ i j, T (delta i) j = S (delta i) j) : T = S :=
  delta_ext fun i => lp.ext (funext (h i))

private theorem reindex_delta_eq (e : ι ≃ κ) (i : ι) :
    reindex e (delta i) = delta (e i) := by
  classical
  apply lp.ext
  funext j
  obtain ⟨k, rfl⟩ := e.surjective j
  calc
    reindex e (delta i) (e k) = delta i k := (exists_reindex e).choose_spec _ _
    _ = delta (e i) (e k) := by simp only [delta_coord, e.injective.eq_iff]

private theorem conj_coeff (e : ι ≃ κ) (T : B ι) (i j : ι) :
    conjEquiv e T (delta (e i)) (e j) = T (delta i) j := by
  rw [← reindex_delta_eq e i]
  change reindex e (T ((reindex e).symm (reindex e (delta i)))) (e j) = _
  rw [LinearIsometryEquiv.symm_apply_apply]
  exact (exists_reindex e).choose_spec _ _

open Classical in
private theorem right_coeff (T : B κ) (i j : ι) (x y : κ) :
    rightLeg ι T (delta (i, x)) (j, y) = if i = j then T (delta x) y else 0 :=
  (exists_blockDiag (fun _ : ι => T) ⟨‖T‖, fun _ => le_rfl⟩).choose_spec i x j y

open Classical in
private theorem left_coeff (T : B ι) (i j : ι) (x y : κ) :
    leftLeg κ T (delta (i, x)) (j, y) = if x = y then T (delta i) j else 0 := by
  change conjEquiv (Equiv.prodComm κ ι) (rightLeg κ T)
    (delta ((Equiv.prodComm κ ι) (x, i))) ((Equiv.prodComm κ ι) (y, j)) = _
  rw [conj_coeff, right_coeff]

private def rightHom (ι : Type*) : B κ →⋆ₐ[ℂ] B (ι × κ) where
  toFun := rightLeg ι
  map_zero' := by
    classical
    apply coeff_ext
    rintro ⟨i, x⟩ ⟨j, y⟩
    by_cases h : i = j <;> simp [right_coeff, h]
  map_add' T S := by
    classical
    apply coeff_ext
    rintro ⟨i, x⟩ ⟨j, y⟩
    by_cases h : i = j <;> simp [right_coeff, h]
  map_one' := by
    classical
    apply coeff_ext
    rintro ⟨i, x⟩ ⟨j, y⟩
    by_cases h : i = j <;> simp [right_coeff, delta_coord, Prod.mk.injEq, h]
  map_mul' T S :=
    (blockDiag_mul (fun _ : ι => T) (fun _ => S)
      ⟨‖T‖, fun _ => le_rfl⟩ ⟨‖S‖, fun _ => le_rfl⟩ ⟨‖T * S‖, fun _ => le_rfl⟩).symm
  map_star' T := (blockDiag_star _ _ _).symm
  commutes' a := by
    classical
    apply coeff_ext
    rintro ⟨i, x⟩ ⟨j, y⟩
    by_cases h : i = j <;>
      simp [right_coeff, Algebra.algebraMap_eq_smul_one, lp.coeFn_smul, delta_coord,
        Prod.mk.injEq, h]

private def leftHom (κ : Type*) : B ι →⋆ₐ[ℂ] B (ι × κ) :=
  (conjEquiv (Equiv.prodComm κ ι)).toStarAlgHom.comp (rightHom κ)

private theorem right_norm [Nonempty ι] (T : B κ) : ‖rightLeg ι T‖ = ‖T‖ := by
  calc
    ‖rightLeg ι T‖ = ⨆ _ : ι, ‖T‖ :=
      norm_blockDiag (fun _ : ι => T) ⟨‖T‖, fun _ => le_rfl⟩
    _ = ‖T‖ := ciSup_const

private theorem left_norm [Nonempty κ] (T : B ι) : ‖leftLeg κ T‖ = ‖T‖ := by
  rw [leftLeg, StarAlgEquiv.norm_map, right_norm]

private theorem left_injective [Nonempty κ] :
    Function.Injective (leftHom κ : B ι →⋆ₐ[ℂ] B (ι × κ)) := by
  intro T S h
  have hs : (leftHom κ) (T - S) = 0 := by rw [map_sub, h, sub_self]
  have hn := left_norm (κ := κ) (T - S)
  change ‖(leftHom κ) (T - S)‖ = ‖T - S‖ at hn
  rw [hs, norm_zero, eq_comm, norm_eq_zero] at hn
  exact sub_eq_zero.mp hn

private theorem left_delta_shift (T : B ι) {i j : ι} (h : T (delta i) = delta j)
    (k : κ) : leftLeg κ T (delta (i, k)) = delta (j, k) := by
  classical
  apply lp.ext
  funext p
  obtain ⟨x, y⟩ := p
  by_cases hk : k = y <;> simp [left_coeff, h, delta_coord, Prod.mk.injEq, hk]

private theorem left_regular_delta (g x : G) :
    (leftReg G g).val (delta x) = delta (g * x) :=
  (regular_exists (Λ := G) true).choose_spec g x

private theorem right_regular_delta (g x : G) :
    (rightReg G g).val (delta x) = delta (x * g⁻¹) :=
  (regular_exists (Λ := G) false).choose_spec g x

private theorem sum_coeff {n : ℕ} (T : Fin n → B ι) (x : L2 ι) (y : ι) :
    (∑ i, T i) x y = ∑ i, T i x y := by
  rw [sum_apply, lp.coeFn_sum, Finset.sum_apply]

def CM (M : Type*) : Set (B ((G × G) × M)) :=
  commutant (Set.range (fun g => leftLeg M (leftLeg G (leftReg G g).val)) ∪
    Set.range (fun b : B G => leftLeg M (rightLeg G b)))
def zGen (M : Type*) (i : ℕ) := leftLeg M (leftLeg G (rightReg G (s i)).val)

private theorem right_eq_tensor (T : B κ) : rightLeg ι T = (1 : B ι) ⊗ₒ T := by
  change _ = leftHom κ (1 : B ι) * _
  rw [map_one, one_mul]

private theorem left_eq_tensor (T : B ι) : leftLeg κ T = T ⊗ₒ (1 : B κ) := by
  change _ = _ * rightHom ι (1 : B κ)
  rw [map_one, mul_one]

private theorem legs_commute (T : B ι) (S : B κ) :
    Commute (leftLeg κ T) (rightLeg ι S) := by
  show leftLeg κ T * rightLeg ι S = rightLeg ι S * leftLeg κ T
  change T ⊗ₒ S = _
  rw [right_eq_tensor, left_eq_tensor, tensor_mul, one_mul, mul_one]

private theorem zGen_mem (M : Type*) (i : ℕ) : zGen M i ∈ CM M := by
  intro T hT
  rcases hT with hT | hT
  · obtain ⟨g, rfl⟩ := hT
    change Commute (leftHom M (leftHom G (leftReg G g).val))
      (leftHom M (leftHom G (rightReg G (s i)).val))
    apply Commute.map
    apply Commute.map
    show (leftReg G g).val * (rightReg G (s i)).val =
      (rightReg G (s i)).val * (leftReg G g).val
    apply delta_ext
    intro x
    simp only [mul_apply_eq_comp, right_regular_delta, left_regular_delta, mul_assoc]
  · obtain ⟨b, rfl⟩ := hT
    change Commute (leftHom M (rightLeg G b))
      (leftHom M (leftLeg G (rightReg G (s i)).val))
    exact (legs_commute _ _).symm.map (leftHom M)

private theorem generator_mem (t : ℝ) (g : G) : generator t g ∈ (P t).set :=
  StarSubalgebra.le_topologicalClosure _
    (StarAlgebra.subset_adjoin ℂ (Set.range (generator t)) ⟨g, rfl⟩)

private theorem deformed_lower (M : Type*) [Nonempty M] {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) (m : ℕ) :
    (m : ℝ) * t ≤ ‖∑ i : Fin m, leftLeg M (generator t (s i.val)) * zGen M i.val‖ := by
  classical
  let k : M := Classical.choice inferInstance
  let e : (G × G) × M := ((1, 1), k)
  let T : B ((G × G) × M) := ∑ i : Fin m, leftLeg M (generator t (s i.val)) * zGen M i.val
  have h_entry (i : Fin m) :
      (leftLeg M (generator t (s i.val)) * zGen M i.val) (delta e) e = (t : ℂ) := by
    have h_shift : zGen M i.val (delta e) = delta (((s i.val)⁻¹, 1), k) := by
      have h := left_delta_shift (κ := G) _ (right_regular_delta (s i.val) 1) (1 : G)
      simpa [zGen, e] using left_delta_shift (κ := M) _ h k
    rw [mul_apply_eq_comp, h_shift]
    change leftLeg M (generator t (s i.val))
      (delta (((s i.val)⁻¹, 1), k)) ((1, 1), k) = _
    rw [left_coeff, ite_eq_left rfl, generator, tensor_coeff, left_regular_delta,
      mul_inv_cancel, pi_generator ht]
    simp [delta]
  have h_coeff : T (delta e) e = (m : ℂ) * (t : ℂ) := by
    change (∑ i : Fin m, leftLeg M (generator t (s i.val)) * zGen M i.val)
      (delta e) e = _
    rw [sum_coeff]
    simp only [h_entry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    (m : ℝ) * t = ‖T (delta e) e‖ := by
      rw [h_coeff, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    _ ≤ ‖T (delta e)‖ := lp.norm_apply_le_norm (by norm_num) _ _
    _ ≤ ‖T‖ := by simpa only [delta_norm, mul_one] using T.le_opNorm (delta e)

private theorem sqrt_gap {t : ℝ} (ht : 0 < t) (m : ℕ) (hm : 4 / t ^ 2 < m) :
    2 * Real.sqrt m < (m : ℝ) * t := by
  have hsq := (div_lt_iff₀ (sq_pos_of_pos ht)).mp hm
  have hmpos : 0 < (m : ℝ) := by
    exact (div_pos (by norm_num) (sq_pos_of_pos ht)).trans hm
  have hsqrt := Real.sq_sqrt hmpos.le
  have hpos := Real.sqrt_pos.2 hmpos
  have h : 2 < Real.sqrt m * t := by
    have he : (Real.sqrt m * t) ^ 2 = (m : ℝ) * t ^ 2 := by rw [mul_pow, hsqrt]
    nlinarith [mul_pos hpos ht]
  calc
    2 * Real.sqrt m < (Real.sqrt m * t) * Real.sqrt m :=
      mul_lt_mul_of_pos_right h hpos
    _ = Real.sqrt m ^ 2 * t := by ring
    _ = (m : ℝ) * t := by rw [hsqrt]

open Classical in
private def mask (S : Set ι) : B ι := by
  let f (v : L2 ι) : L2 ι :=
    ⟨fun k => if k ∈ S then v k else 0,
      (lp.memℓp v).mono' (fun k => by split <;> simp)⟩
  have h (v : L2 ι) : ‖f v‖ ≤ ‖v‖ :=
    lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun k => by
      change ‖(if k ∈ S then v k else 0 : ℂ)‖ ≤ ‖v k‖
      split <;> simp
  exact LinearMap.mkContinuous
    { toFun := f
      map_add' := fun v w => lp.ext (funext fun k => by
        change (if k ∈ S then v k + w k else 0) =
          (if k ∈ S then v k else 0) + (if k ∈ S then w k else 0)
        split <;> simp)
      map_smul' := fun a v => lp.ext (funext fun k => by
        change (if k ∈ S then a * v k else 0) = a * (if k ∈ S then v k else 0)
        split <;> simp) }
    1 (fun v => by change ‖f v‖ ≤ 1 * ‖v‖; rw [one_mul]; exact h v)

open Classical in
private theorem mask_coord (S : Set ι) (v : L2 ι) (k : ι) :
    mask S v k = if k ∈ S then v k else 0 := rfl

private theorem mask_delta (S : Set ι) (k : ι) :
    mask S (delta k) = S.indicator (fun j => delta j) k := by
  classical
  apply lp.ext
  funext j
  by_cases hk : k ∈ S
  · by_cases hj : j = k
    · subst j
      simp [mask_coord, hk]
    · simp [mask_coord, hk, delta_coord, Ne.symm hj]
  · by_cases hj : j = k
    · subst j
      simp [mask_coord, hk]
    · simp [mask_coord, hk, delta_coord, Ne.symm hj]

private theorem mask_le (S : Set ι) (v : L2 ι) : ‖mask S v‖ ≤ ‖v‖ := by
  classical
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro k
  rw [mask_coord]
  split <;> simp

private theorem mask_add_compl (S : Set ι) (v : L2 ι) :
    mask S v + mask Sᶜ v = v := by
  classical
  apply lp.ext
  funext k
  by_cases h : k ∈ S <;> simp [mask_coord, h]

private theorem norm_sq_sum_disjoint {n : ℕ} (v : Fin n → L2 ι) (S : Fin n → Set ι)
    (hv : ∀ i k, k ∉ S i → v i k = 0) (hd : Pairwise (fun i j => Disjoint (S i) (S j))) :
    ‖∑ i, v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  classical
  have hz (i j : Fin n) (hij : i ≠ j) : ⟪v i, v j⟫_ℂ = 0 := by
    rw [lp.inner_eq_tsum]
    have hzero (k : ι) : ⟪v i k, v j k⟫_ℂ = 0 := by
      by_cases hk : k ∈ S i
      · rw [hv j k (fun h => Set.disjoint_left.mp (hd hij) hk h), inner_zero_right]
      · rw [hv i k hk, inner_zero_left]
    simp only [hzero, tsum_zero]
  have hs (i : Fin n) : (∑ j, ⟪v i, v j⟫_ℂ) = ⟪v i, v i⟫_ℂ :=
    Finset.sum_eq_single i (fun j _ hji => hz i j (Ne.symm hji)) (by simp)
  have hsum : ⟪(∑ i, v i), (∑ i, v i)⟫_ℂ = ∑ i, ⟪v i, v i⟫_ℂ := by
    rw [sum_inner]
    simp_rw [inner_sum, hs]
  have hre := congrArg (RCLike.reCLM : ℂ →L[ℝ] ℝ) hsum
  simpa only [map_sum, RCLike.reCLM_apply, ← @norm_sq_eq_re_inner ℂ] using hre

private theorem mask_sum_le {n : ℕ} (S : Fin n → Set ι)
    (hd : Pairwise (fun i j => Disjoint (S i) (S j))) (v : L2 ι) :
    ‖∑ i, mask (S i) v‖ ≤ ‖v‖ := by
  classical
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro k
  rw [lp.coeFn_sum, Finset.sum_apply]
  by_cases h : ∃ i, k ∈ S i
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i]
    · simp [mask_coord, hi]
    · intro j _ hji
      have hj : k ∉ S j := fun hj => Set.disjoint_left.mp (hd hji) hj hi
      rw [mask_coord, ite_eq_right hj]
    · simp
  · push Not at h
    simp [mask_coord, h]

private def firstLetter (ι : Type*) (b : Bool) (i : ℕ) : Set ((G × G) × ι) :=
  {x | x.1.1.toWord.head? = some (i, b)}

private theorem first_disjoint {m : ℕ} (b : Bool) :
    Pairwise (fun (i j : Fin m) => Disjoint (firstLetter ι b i.val) (firstLetter ι b j.val)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro k hi hj
  exact hij (Fin.ext (congrArg Prod.fst (Option.some.inj (hi.symm.trans hj))))

private theorem generator_head (i : ℕ) (g : G)
    (h : g.toWord.head? ≠ some (i, false)) :
    (s i * g).toWord.head? = some (i, true) := by
  change (FreeGroup.mk [(i, true)] * g).toWord.head? = _
  rw [FreeGroup.toWord_mk_mul_eq]
  simp [h]

private theorem upper_support (t : ℝ) (i : ℕ) (M : Type*) :
    let U := generator t (s i) ⊗ₒ zGen M i
    let F := firstLetter ((G × G) × M) false i
    let T := firstLetter ((G × G) × M) true i
    mask T * U * mask Fᶜ = U * mask Fᶜ := by
  classical
  dsimp only
  apply coeff_ext
  intro x y
  simp only [mul_apply_eq_comp, mask_delta]
  by_cases hx : x ∈ (firstLetter ((G × G) × M) false i)ᶜ
  · rw [Set.indicator_of_mem hx]
    rw [mask_coord]
    split_ifs with hy
    · rfl
    · obtain ⟨⟨a, b⟩, k⟩ := x
      obtain ⟨⟨a', b'⟩, k'⟩ := y
      have hne : s i * a ≠ a' := by
        intro h
        subst a'
        exact hy (generator_head i a hx)
      rw [tensor_coeff, generator, tensor_coeff, left_regular_delta, delta_coord,
        ite_eq_right hne, zero_mul, zero_mul]
  · simp [Set.indicator_of_notMem hx]

private theorem deformed_upper (t : ℝ) (m : ℕ) (M : Type*) [Nonempty M] :
    ‖∑ i : Fin m, generator t (s i.val) ⊗ₒ zGen M i.val‖ ≤ 2 * Real.sqrt m := by
  classical
  let U (i : Fin m) := generator t (s i.val) ⊗ₒ zGen M i.val
  let F (i : Fin m) := firstLetter ((G × G) × M) false i.val
  let T (i : Fin m) := firstLetter ((G × G) × M) true i.val
  have hu (i : Fin m) (v : L2 ((G × G) × ((G × G) × M))) : ‖U i v‖ ≤ ‖v‖ := by
    have hUnitary (u : unitary (B G)) : ‖u.val‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        (fun x => by simpa only [one_mul] using (Unitary.norm_map u x).le)
    have hnorm : ‖U i‖ ≤ 1 := by
      simp only [U, generator, zGen, tensor_norm, left_norm]
      calc
        _ ≤ 1 * 1 * 1 :=
          mul_le_mul (mul_le_mul (hUnitary (leftReg G (s i.val)))
            (hUnitary (piDef t (s i.val))) (norm_nonneg _) zero_le_one)
            (hUnitary (rightReg G (s i.val))) (norm_nonneg _) (by positivity)
        _ = 1 := by norm_num
    simpa only [one_mul] using (U i).le_of_opNorm_le hnorm v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let v₁ (i : Fin m) := U i (mask (F i)ᶜ v)
  let v₂ (i : Fin m) := U i (mask (F i) v)
  have h₁ : ‖∑ i, v₁ i‖ ≤ Real.sqrt m * ‖v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [norm_sq_sum_disjoint v₁ T _ (first_disjoint true)]
    · calc
        _ ≤ ∑ _i : Fin m, ‖v‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            gcongr
            exact (hu i _).trans (mask_le _ _)
        _ = _ := by simp
    · intro i k hk
      have h := congrArg (fun L : B ((G × G) × ((G × G) × M)) => L v k)
        (upper_support t i.val M)
      change mask (T i) (v₁ i) k = v₁ i k at h
      simpa only [mask_coord, ite_eq_right hk] using h.symm
  have h₂ : ‖∑ i, v₂ i‖ ≤ Real.sqrt m * ‖v‖ := by
    have hsq : (∑ i, ‖mask (F i) v‖ ^ 2) ≤ ‖v‖ ^ 2 := by
      rw [← norm_sq_sum_disjoint (fun i => mask (F i) v) F _ (first_disjoint false)]
      · gcongr
        exact mask_sum_le F (first_disjoint false) v
      · intro i k hk
        simp [mask_coord, hk]
    calc
      _ ≤ ∑ i, ‖v₂ i‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖mask (F i) v‖ := Finset.sum_le_sum fun i _ => hu i _
      _ ≤ Real.sqrt m * Real.sqrt (∑ i, ‖mask (F i) v‖ ^ 2) := by
        simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] using
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (f := fun _ : Fin m => 1)
            (g := fun i => ‖mask (F i) v‖)
      _ ≤ _ := by gcongr; simpa only [Real.sqrt_sq (norm_nonneg v)] using Real.sqrt_le_sqrt hsq
  have hd (i : Fin m) : U i v = v₁ i + v₂ i := by
    change U i v = U i (mask (F i)ᶜ v) + U i (mask (F i) v)
    rw [← map_add, add_comm (mask (F i)ᶜ v), mask_add_compl]
  change ‖(∑ i, U i) v‖ ≤ _
  simp_rw [sum_apply, hd, Finset.sum_add_distrib]
  calc
    _ ≤ ‖∑ i, v₁ i‖ + ‖∑ i, v₂ i‖ := norm_add_le _ _
    _ ≤ Real.sqrt m * ‖v‖ + Real.sqrt m * ‖v‖ := add_le_add h₁ h₂
    _ = _ := by ring

/-- Lemma 2.2. -/
theorem deformed_norm (M : Type*) [Nonempty M] {t : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (m : ℕ) (hm : 4/t^2 < m) :
    let q := fun i : Fin m => generator t (s i.val)
    let z := fun i : Fin m => zGen M i.val
    (∀ i, q i ∈ (P t).set ∧ z i ∈ CM M) ∧
    (m:ℝ)*t ≤ ‖∑ i, leftLeg M (q i) * z i‖ ∧
    2*Real.sqrt m < (m:ℝ)*t ∧ ‖∑ i, q i ⊗ₒ z i‖ ≤ 2*Real.sqrt m := by
  exact ⟨fun i => ⟨generator_mem t _, zGen_mem M _⟩, deformed_lower M ht m,
    sqrt_gap ht.1 m hm, deformed_upper t m M⟩

private def permOp (e : Equiv.Perm ι) : B ι :=
  (reindex e).toContinuousLinearEquiv.toContinuousLinearMap

private theorem perm_delta (e : Equiv.Perm ι) (i : ι) :
    permOp e (delta i) = delta (e i) :=
  reindex_delta_eq e i

private theorem comm_coeff (e : Equiv.Perm ι) {T : B ι} (h : Commute (permOp e) T)
    (x y : ι) : T (delta (e x)) (e y) = T (delta x) y := by
  rw [← perm_delta e x]
  change (T * permOp e) (delta x) (e y) = _
  rw [← h.eq]
  exact (exists_reindex e).choose_spec (T (delta x)) y

private theorem right_delta_shift (T : B κ) {i j : κ} (h : T (delta i) = delta j)
    (k : ι) : rightLeg ι T (delta (k, i)) = delta (k, j) := by
  classical
  apply lp.ext
  funext p
  obtain ⟨x, y⟩ := p
  by_cases hk : k = x <;> simp [right_coeff, h, delta_coord, Prod.mk.injEq, hk]

private theorem cm_left_coeff (M : Type*) {z : B ((G × G) × M)} (hz : z ∈ CM M)
    (g a b a' b' : G) (k k' : M) :
    z (delta ((g * a, b), k)) ((g * a', b'), k') =
      z (delta ((a, b), k)) ((a', b'), k') := by
  let e := ((Equiv.mulLeft g).prodCongr (Equiv.refl G)).prodCongr (Equiv.refl M)
  have hOp : permOp e = leftLeg M (leftLeg G (leftReg G g).val) := by
    apply delta_ext
    rintro ⟨⟨x, y⟩, l⟩
    rw [perm_delta, left_delta_shift _ (left_delta_shift _ (left_regular_delta g x) y) l]
    rfl
  have hc : Commute (permOp e) z := by
    rw [hOp]
    exact hz _ (Or.inl ⟨g, rfl⟩)
  exact comm_coeff e hc ((a, b), k) ((a', b'), k')

private theorem cm_second_coeff (M : Type*) {z : B ((G × G) × M)} (hz : z ∈ CM M)
    (a b a' b' : G) (k k' : M) :
    z (delta ((a, b), k)) ((a', b), k') =
      z (delta ((a, b'), k)) ((a', b'), k') := by
  classical
  let e₀ := Equiv.swap b' b
  let e := ((Equiv.refl G).prodCongr e₀).prodCongr (Equiv.refl M)
  have hOp : permOp e = leftLeg M (rightLeg G (permOp e₀)) := by
    apply delta_ext
    rintro ⟨⟨x, y⟩, l⟩
    rw [perm_delta, left_delta_shift _ (right_delta_shift _ (perm_delta e₀ y) x) l]
    rfl
  have hc : Commute (permOp e) z := by
    rw [hOp]
    exact hz _ (Or.inr ⟨permOp e₀, rfl⟩)
  have h := comm_coeff e hc ((a, b'), k) ((a', b'), k')
  simpa [e, e₀] using h

private theorem cm_offDiag (M : Type*) {z : B ((G × G) × M)} (hz : z ∈ CM M)
    (a b a' b' : G) (k k' : M) (hb : b ≠ b') :
    z (delta ((a, b), k)) ((a', b'), k') = 0 := by
  classical
  let S : Set ((G × G) × M) := {x | x.1.2 = b}
  have hOp : leftLeg M (rightLeg G (mask ({b} : Set G))) = mask S := by
    apply coeff_ext
    rintro ⟨⟨x, y⟩, l⟩ ⟨⟨x', y'⟩, l'⟩
    by_cases h₁ : x = x' <;> by_cases h₂ : y = y' <;> by_cases h₃ : l = l' <;>
      simp [left_coeff, right_coeff, mask_coord, S, delta_coord, Prod.mk.injEq, *]
  have hc : Commute (mask S) z := hOp ▸ hz _ (Or.inr ⟨mask {b}, rfl⟩)
  have h := congrArg (fun T : B ((G × G) × M) => T (delta ((a, b), k)) ((a', b'), k')) hc.eq
  simp only [mul_apply_eq_comp, mask_coord, mask_delta,
    Set.indicator_of_mem (show ((a, b), k) ∈ S from rfl),
    ite_eq_right (show ((a', b'), k') ∉ S from Ne.symm hb)] at h
  exact h.symm

private def absorptionPerm : Equiv.Perm (G × G) where
  toFun p := (p.2⁻¹ * p.1, p.2)
  invFun p := (p.2 * p.1, p.2)
  left_inv := by rintro ⟨a, b⟩; simp
  right_inv := by rintro ⟨a, b⟩; simp

private theorem absorptionPerm_op : permOp absorptionPerm = absorptionUnitary := by
  classical
  have hInv (b : G) :
      star (leftReg G b).val = (leftReg G b⁻¹).val := by
    rw [map_inv, ← Unitary.star_eq_inv, Unitary.coe_star]
  apply coeff_ext
  rintro ⟨a, b⟩ ⟨a', b'⟩
  rw [perm_delta]
  change delta (b⁻¹ * a, b) (a', b') =
    conjEquiv (Equiv.prodComm G G) (blockDiag _ inverseRegular_bounded)
      (delta ((Equiv.prodComm G G) (b, a))) ((Equiv.prodComm G G) (b', a'))
  rw [conj_coeff]
  change _ = (exists_blockDiag _ inverseRegular_bounded).choose (delta (b, a)) (b', a')
  have h := (exists_blockDiag _ inverseRegular_bounded).choose_spec b a b' a'
  rw [h, hInv, left_regular_delta]
  by_cases hb : b = b' <;> simp [delta_coord, Prod.mk.injEq, hb]

private theorem absorption_conj (p : (P 0).Elem) :
    conjEquiv absorptionPerm p.val = rightLeg G (sigmaP p).val := by
  let u := Unitary.linearIsometryEquiv.symm (reindex absorptionPerm)
  have h := congrArg (fun T : B (G × G) => T * p.val * star T) absorptionPerm_op
  calc
    _ = Unitary.conjStarAlgAut ℂ (B (G × G)) u p.val := by
      rw [Unitary.conjStarAlgAut_symm_unitaryLinearIsometryEquiv]
      rfl
    _ = absorptionUnitary * p.val * star absorptionUnitary := h
    _ = rightLeg G (sigmaP p).val := absorption_iso.choose_spec p

private def reorder (M : Type*) : ((G × G) × M) ≃ G × (G × M) where
  toFun p := (p.1.2, (p.1.1, p.2))
  invFun p := ((p.2.1, p.1), p.2.2)
  left_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl
  right_inv := by rintro ⟨_, ⟨_, _⟩⟩; rfl

private def absorbed (M : Type*) : ((G × G) × M) ≃ G × (G × M) :=
  (absorptionPerm.prodCongr (Equiv.refl M)).trans (reorder M)

private theorem absorbed_left (M : Type*) (p : (P 0).Elem) :
    conjEquiv (absorbed M) (leftLeg M p.val) = leftLeg (G × M) (sigmaP p).val := by
  classical
  apply coeff_ext
  intro x y
  obtain ⟨⟨⟨a, b⟩, k⟩, rfl⟩ := (absorbed M).surjective x
  obtain ⟨⟨⟨a', b'⟩, k'⟩, rfl⟩ := (absorbed M).surjective y
  rw [conj_coeff, left_coeff]
  have hp := conj_coeff absorptionPerm p.val (a, b) (a', b')
  rw [absorption_conj] at hp
  change rightLeg G (sigmaP p).val (delta (b⁻¹ * a, b)) ((b')⁻¹ * a', b') =
    p.val (delta (a, b)) (a', b') at hp
  rw [right_coeff] at hp
  rw [← hp]
  conv_rhs =>
    change leftLeg (G × M) (sigmaP p).val (delta (b, (b⁻¹ * a, k))) (b', ((b')⁻¹ * a', k'))
  rw [left_coeff]
  by_cases h : k = k' <;> simp [Prod.mk.injEq, h]

open Classical in
private theorem absorbed_z_coeff (M : Type*) (z : CM M) (b b' a a' : G) (k k' : M) :
    conjEquiv (absorbed M) z.val (delta (b, (a, k))) (b', (a', k')) =
      if b = b' then z.val (delta ((a, 1), k)) ((a', 1), k') else 0 := by
  have h := conj_coeff (absorbed M) z.val ((b * a, b), k) ((b' * a', b'), k')
  have he (u v : G) (l : M) : absorbed M ((u * v, u), l) = (u, (v, l)) := by
    change (u, (u⁻¹ * (u * v), l)) = _
    simp
  rw [he, he] at h
  rw [h]
  by_cases hb : b = b'
  · subst b'
    rw [ite_eq_left rfl, cm_left_coeff M z.prop, cm_second_coeff M z.prop]
  · rw [ite_eq_right hb, cm_offDiag M z.prop _ _ _ _ _ _ hb]

private def swapFirst (ι : Type*) : Equiv.Perm (G × (G × ι)) where
  toFun x := (x.2.1, (x.1, x.2.2))
  invFun x := (x.2.1, (x.1, x.2.2))
  left_inv := by rintro ⟨_, ⟨_, _⟩⟩; rfl
  right_inv := by rintro ⟨_, ⟨_, _⟩⟩; rfl

private theorem swap_left (a : B G) :
    conjEquiv (swapFirst ι) (leftLeg (G × ι) a) = rightLeg G (leftLeg ι a) := by
  classical
  apply coeff_ext
  intro x y
  obtain ⟨⟨i, j, k⟩, rfl⟩ := (swapFirst ι).surjective x
  obtain ⟨⟨i', j', k'⟩, rfl⟩ := (swapFirst ι).surjective y
  rw [conj_coeff, left_coeff]
  conv_rhs =>
    change rightLeg G (leftLeg ι a) (delta (j, (i, k))) (j', (i', k'))
  rw [right_coeff, left_coeff]
  by_cases h : j = j' <;> simp [h, Prod.mk.injEq]

private theorem swap_right (M : Type*) (z : CM M) :
    let Z := conjEquiv (absorbed M) z.val
    conjEquiv (swapFirst (G × M)) (rightLeg G Z) = rightLeg G Z := by
  classical
  dsimp only
  apply coeff_ext
  intro x y
  obtain ⟨⟨i, j, a, k⟩, rfl⟩ := (swapFirst (G × M)).surjective x
  obtain ⟨⟨i', j', a', k'⟩, rfl⟩ := (swapFirst (G × M)).surjective y
  rw [conj_coeff, right_coeff]
  conv_rhs =>
    change rightLeg G (conjEquiv (absorbed M) z.val) (delta (j, (i, (a, k)))) (j', (i', (a', k')))
  rw [right_coeff, absorbed_z_coeff, absorbed_z_coeff]
  by_cases h : i = i' <;> by_cases h' : j = j' <;> simp [h, h']

private theorem swap_tensor (a : B G) (M : Type*) (z : CM M) :
    let Z := conjEquiv (absorbed M) z.val
    conjEquiv (swapFirst (G × M)) (a ⊗ₒ Z) = rightLeg G (leftLeg (G × M) a * Z) := by
  intro Z
  change conjEquiv (swapFirst (G × M)) (leftLeg (G × (G × M)) a * rightLeg G Z) =
    rightHom G (leftLeg (G × M) a * Z)
  rw [map_mul, swap_left, swap_right, map_mul]
  rfl

private theorem reindex_right_tensor (e : κ ≃ μ) (a : B ι) (b : B κ) :
    conjEquiv ((Equiv.refl ι).prodCongr e) (a ⊗ₒ b) = a ⊗ₒ conjEquiv e b := by
  apply coeff_ext
  intro x y
  obtain ⟨⟨i, j⟩, rfl⟩ := ((Equiv.refl ι).prodCongr e).surjective x
  obtain ⟨⟨i', j'⟩, rfl⟩ := ((Equiv.refl ι).prodCongr e).surjective y
  rw [conj_coeff, tensor_coeff]
  change a (delta i) i' * b (delta j) j' =
    (a ⊗ₒ conjEquiv e b) (delta (i, e j)) (i', e j')
  rw [tensor_coeff, conj_coeff]

/-- Section 2, after Lemma 2.2: for `P 0` the two norms agree. -/
theorem undeformed_norm (M : Type*) [Nonempty M] (m : ℕ)
    (p : Fin m → (P 0).Elem) (z : Fin m → CM M) :
    ‖∑ i, leftLeg M (p i).val * (z i).val‖ = ‖∑ i, (p i).val ⊗ₒ (z i).val‖ := by
  let a (i : Fin m) := (sigmaP (p i)).val
  let Z (i : Fin m) := conjEquiv (absorbed M) (z i).val
  have hleft :
      conjEquiv (absorbed M) (∑ i, leftLeg M (p i).val * (z i).val) =
        ∑ i, leftLeg (G × M) (a i) * Z i := by
    simp only [map_sum, map_mul, absorbed_left, a, Z]
  have hswap :
      conjEquiv (swapFirst (G × M)) (∑ i, a i ⊗ₒ Z i) =
        rightLeg G (∑ i, leftLeg (G × M) (a i) * Z i) := by
    rw [map_sum]
    simp_rw [Z, swap_tensor]
    change (∑ i, rightHom G (leftLeg (G × M) (a i) * Z i)) = rightHom G _
    rw [map_sum]
  have hright :
      conjEquiv ((Equiv.refl G).prodCongr (absorbed M)) (∑ i, a i ⊗ₒ (z i).val) =
        ∑ i, a i ⊗ₒ Z i := by
    simp only [map_sum, reindex_right_tensor, Z]
  calc
    _ = ‖∑ i, leftLeg (G × M) (a i) * Z i‖ := by
      rw [← hleft, StarAlgEquiv.norm_map]
    _ = ‖∑ i, a i ⊗ₒ Z i‖ := by
      rw [← right_norm (ι := G), ← hswap, StarAlgEquiv.norm_map]
    _ = ‖∑ i, a i ⊗ₒ (z i).val‖ := by rw [← hright, StarAlgEquiv.norm_map]
    _ = _ := spatial_rep_norm (P 0) (A.alg.subtype.comp sigmaP.toStarAlgHom)
      (Subtype.val_injective.comp sigmaP.injective) p (fun i => (z i).val)

end CloseCStarAlgebras
