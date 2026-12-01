module

public import CloseCStarAlgebras.Encoding.Family

/-! # Vignati's Conjecture 5.10 and Question 5.8

The ε-isomorphisms of Definition 6.1, ε-isomorphisms between algebras at Kadison–Kastler distance
less than `ε/4` (Lemma 6.2), and the negative answers to both parts of Conjecture 5.10 (Section 1)
and to Question 5.8 (Section 6).
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

variable {ι κ : Type}
/-- Definition 6.1 (McKenney–Vignati, Definitions 3.1 and 3.2). A map, not necessarily linear,
that maps contractions to contractions, such that the defects of linearity with complex coefficients
of modulus at most one, of multiplicativity, of the adjoint and of the norm, taken over contractions,
are less than `ε`, and such that every contraction of the target is within `ε` of the image of a
contraction. -/
def EpsilonIso (A : NAlg ι) (C : NAlg κ) (ε : ℝ) (f : A.Elem → C.Elem) :=
  (∀ x : A.Elem, ‖x‖ ≤ 1 → ‖f x‖ ≤ 1) ∧
  (∃ η : ℝ, η < ε ∧ ∀ x : A.Elem, ‖x‖ ≤ 1 → ∀ y : A.Elem, ‖y‖ ≤ 1 →
    ∀ μ ν : ℂ, ‖μ‖ ≤ 1 → ‖ν‖ ≤ 1 →
      ‖f (μ • x + ν • y) - (μ • f x + ν • f y)‖ ≤ η ∧ ‖f (x * y) - f x * f y‖ ≤ η ∧
      ‖f (star x) - star (f x)‖ ≤ η ∧ |‖f x‖ - ‖x‖| ≤ η) ∧
  ∀ z : C.Elem, ‖z‖ ≤ 1 → ∃ x : A.Elem, ‖x‖ ≤ 1 ∧ ‖z - f x‖ < ε

private theorem nearbyContraction {ι : Type} (A C : NAlg ι) {δ : ℝ}
    (hd : dKK A.set C.set < δ) (x : A.Elem) (hx : ‖x‖ ≤ 1) :
    ∃ y : C.Elem, ‖y‖ ≤ 1 ∧ ‖x.val - y.val‖ < δ := by
  have hA : (A.set ∩ Metric.closedBall 0 1).Nonempty :=
    ⟨0, A.alg.zero_mem, by simp⟩
  have hC : (C.set ∩ Metric.closedBall 0 1).Nonempty :=
    ⟨0, C.alg.zero_mem, by simp⟩
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA hC
    (Metric.isBounded_closedBall.subset Set.inter_subset_right)
    (Metric.isBounded_closedBall.subset Set.inter_subset_right)
  obtain ⟨y, hy, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt
    (x := x.val) (show x.val ∈ A.set ∩ Metric.closedBall 0 1 from
      ⟨x.property, Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hx)⟩) hd hfin
  refine ⟨⟨y, hy.1⟩, ?_,
    by simpa only [dist_eq_norm] using hxy⟩
  change ‖y‖ ≤ 1
  exact (dist_zero_right (a := y)) ▸ Metric.mem_closedBall.mp hy.2

/-- Lemma 6.2. -/
theorem kk_epsilon_iso {ι : Type} (A C : NAlg ι) {ε : ℝ} (hε : 0 < ε)
    (hd : dKK A.set C.set < ε / 4) : ∃ f, EpsilonIso A C ε f := by
  classical
  obtain ⟨s, hds, hsε⟩ := exists_between hd
  have hs : 0 ≤ s := Metric.hausdorffDist_nonneg.trans hds.le
  have hnear (x : A.Elem) (hx : ‖x‖ = 1) :
      ∃ y : C.Elem, ‖y‖ ≤ 1 ∧ ‖y.val - x.val‖ < s := by
    obtain ⟨y, hy, hxy⟩ := nearbyContraction A C hds x hx.le
    exact ⟨y, hy, (norm_sub_rev y.val x.val).trans_lt hxy⟩
  choose g hgNorm hgDist using hnear
  let f (x : A.Elem) : C.Elem :=
    if hx : x = 0 then 0
    else ‖x‖ • g (NormedSpace.normalize x) (NormedSpace.norm_normalize hx)
  have hf (x : A.Elem) : ‖f x‖ ≤ ‖x‖ ∧ ‖(f x).val - x.val‖ ≤ s * ‖x‖ := by
    by_cases hx : x = 0
    · simp [f, hx]
    let u := NormedSpace.normalize x
    have hu : ‖u‖ = 1 := NormedSpace.norm_normalize hx
    have hscale : ‖x‖ • u.val = x.val :=
      congrArg Subtype.val (NormedSpace.norm_smul_normalize x)
    have hfx : f x = ‖x‖ • g u hu := dif_neg hx
    rw [hfx]
    constructor
    · change ‖‖x‖ • (g u hu).val‖ ≤ ‖x‖
      rw [norm_smul_of_nonneg (norm_nonneg x)]
      exact mul_le_of_le_one_right (norm_nonneg x) (hgNorm u hu)
    · change ‖‖x‖ • (g u hu).val - x.val‖ ≤ s * ‖x‖
      rw [← hscale, ← smul_sub, norm_smul_of_nonneg (norm_nonneg x), mul_comm s ‖x‖]
      exact mul_le_mul_of_nonneg_left (hgDist u hu).le (norm_nonneg x)
  have close (x : A.Elem) {r : ℝ} (hx : ‖x‖ ≤ r) : ‖(f x).val - x.val‖ ≤ s * r :=
    (hf x).2.trans (mul_le_mul_of_nonneg_left hx hs)
  have triangle (u v w : B ι) : ‖u - w‖ ≤ ‖u - v‖ + ‖v - w‖ := by
    simpa only [dist_eq_norm] using dist_triangle u v w
  have smulBound (μ : ℂ) (hμ : ‖μ‖ ≤ 1) (v : B ι) : ‖μ • v‖ ≤ ‖v‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg v) hμ
  refine ⟨f, fun x hx => (hf x).1.trans hx, ⟨4 * s, by linarith, ?_⟩, ?_⟩
  · intro x hx y hy μ ν hμ hν
    have hxClose : ‖(f x).val - x.val‖ ≤ s := by simpa only [mul_one] using close x hx
    have hyClose : ‖(f y).val - y.val‖ ≤ s := by simpa only [mul_one] using close y hy
    have hxRev : ‖x.val - (f x).val‖ ≤ s := by rwa [norm_sub_rev]
    have hyRev : ‖y.val - (f y).val‖ ≤ s := by rwa [norm_sub_rev]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hsum : ‖μ • x + ν • y‖ ≤ 2 := calc
        _ ≤ ‖μ • x‖ + ‖ν • y‖ := norm_add_le _ _
        _ ≤ 1 + 1 := add_le_add ((smulBound μ hμ x.val).trans hx)
          ((smulBound ν hν y.val).trans hy)
        _ = 2 := by norm_num
      have hlin : ‖(μ • x.val + ν • y.val) - (μ • (f x).val + ν • (f y).val)‖ ≤ s + s :=
        calc
          _ = ‖μ • (x.val - (f x).val) + ν • (y.val - (f y).val)‖ := by
            rw [smul_sub, smul_sub, sub_add_sub_comm]
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add
            ((smulBound μ hμ _).trans hxRev) ((smulBound ν hν _).trans hyRev))
      exact (triangle _ (μ • x.val + ν • y.val) _).trans
        ((add_le_add (close _ hsum) hlin).trans (by linarith))
    · have hmul : ‖x * y‖ ≤ 1 := (norm_mul_le x y).trans (by
        simpa only [mul_one] using mul_le_mul hx hy (norm_nonneg y) zero_le_one)
      have hyNorm : ‖y.val‖ ≤ 1 := hy
      have hfxNorm : ‖(f x).val‖ ≤ 1 := (hf x).1.trans hx
      have hproducts : ‖x.val * y.val - (f x).val * (f y).val‖ ≤ s + s := calc
        _ = ‖(x.val - (f x).val) * y.val + (f x).val * (y.val - (f y).val)‖ := by
          rw [sub_mul, mul_sub, sub_add_sub_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add
          ((norm_mul_le _ _).trans (by
            simpa only [mul_one] using mul_le_mul hxRev hyNorm (norm_nonneg y.val) hs))
          ((norm_mul_le _ _).trans (by
            simpa only [one_mul] using mul_le_mul hfxNorm hyRev (norm_nonneg _) zero_le_one)))
      exact (triangle _ (x.val * y.val) _).trans
        ((add_le_add (close _ hmul) hproducts).trans (by linarith))
    · have hstar : ‖star x‖ ≤ 1 := by simpa only [norm_star] using hx
      have hstarRev : ‖star x.val - star (f x).val‖ ≤ s := by
        rw [← star_sub, norm_star]
        exact hxRev
      exact (triangle _ (star x.val) _).trans
        ((add_le_add (close _ hstar) hstarRev).trans (by linarith))
    · exact (abs_norm_sub_norm_le (f x).val x.val).trans (hxClose.trans (by linarith))
  · intro z hz
    have hcd : dKK C.set A.set < s := by simpa only [dKK, Metric.hausdorffDist_comm] using hds
    obtain ⟨x, hx, hxz⟩ := nearbyContraction C A hcd z hz
    have hxf : ‖x.val - (f x).val‖ ≤ s := by
      rw [norm_sub_rev]
      simpa only [mul_one] using close x hx
    exact ⟨x, hx, (triangle z.val x.val (f x).val).trans_lt (by linarith)⟩

private theorem nonisoNeighbour {ι : Type} {A : Alg ι} (hN : ContinuumNeighbours A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Alg ι, SimpleExact C ∧ dKK A.set C.set < ε ∧ ¬ IsIso A C := by
  classical
  obtain ⟨F, hF, hinj⟩ := hN ε hε
  have step (b : Bool) (h : ¬ IsIso A (F (fun _ => b))) :
      ∃ C : Alg ι, SimpleExact C ∧ dKK A.set C.set < ε ∧ ¬ IsIso A C :=
    ⟨_, (hF _).1, (dKK_le_dKKcb _ _).trans_lt (hF _).2, h⟩
  by_cases h₀ : IsIso A (F (fun _ => false))
  · refine step true (fun h₁ => ?_)
    obtain ⟨e₀⟩ := h₀
    obtain ⟨e₁⟩ := h₁
    have h := congrFun (hinj _ _ ⟨e₀.symm.trans e₁⟩) 0
    exact Bool.false_ne_true h
  · exact step false h₀

private theorem iso_of_forget {ι : Type} {A C : Alg ι} (h : IsNIso A.forget C.forget) :
    IsIso A C := by
  obtain ⟨e⟩ := h
  exact ⟨e⟩

/-- Section 1, negative answer to Vignati's Conjecture 5.10(1). -/
theorem no_uniform_radius : ¬ ∃ ε > (0:ℝ), ∀ (ι : Type) [Countable ι] (A C : NAlg ι),
    TopologicalSpace.SeparableSpace A.Elem → TopologicalSpace.SeparableSpace C.Elem →
    dKK A.set C.set < ε → IsNIso A C := by
  rintro ⟨ε, hε, h⟩
  obtain ⟨A, hA, hN⟩ := continuum_neighbours
  obtain ⟨C, hC, hd, hn⟩ := nonisoNeighbour hN hε
  exact hn (iso_of_forget (h WitnessIndex A.forget C.forget hA.1 hC.1 hd))
/-- Section 1, negative answer to Vignati's Conjecture 5.10(2). -/
theorem no_pointwise_radius : ∃ A : NAlg WitnessIndex, TopologicalSpace.SeparableSpace A.Elem ∧
    ¬ ∃ ε > (0:ℝ), ∀ C : NAlg WitnessIndex, dKK A.set C.set < ε → IsNIso A C := by
  obtain ⟨A, hA, hN⟩ := continuum_neighbours
  refine ⟨A.forget, hA.1, ?_⟩
  rintro ⟨ε, hε, h⟩
  obtain ⟨C, _, hd, hn⟩ := nonisoNeighbour hN hε
  exact hn (iso_of_forget (h C.forget hd))
/-- Section 6, negative answer to Question 5.8 for unital separable simple exact algebras. -/
theorem no_epsilon_rigidity : ¬ ∃ ε > (0:ℝ), ∀ (ι κ : Type) [Countable ι] [Countable κ]
    (A : Alg ι) (C : Alg κ), SimpleExact A → SimpleExact C →
    (∃ f, EpsilonIso A.forget C.forget ε f) → IsIso A C := by
  rintro ⟨ε, hε, h⟩
  obtain ⟨A, hA, hN⟩ := continuum_neighbours
  obtain ⟨C, hC, hd, hn⟩ := nonisoNeighbour hN (by positivity : (0:ℝ) < ε / 4)
  exact hn (h WitnessIndex WitnessIndex A C hA hC (kk_epsilon_iso A.forget C.forget hε hd))

end CloseCStarAlgebras
