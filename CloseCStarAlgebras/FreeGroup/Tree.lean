module

public import CloseCStarAlgebras.FreeGroup.Regular

/-! # The tree of the free group

Common prefixes of reduced words and the geodesics of the Cayley tree.
-/

@[expose] public noncomputable section
namespace CloseCStarAlgebras

private abbrev Letter := ℕ × Bool

private def commonLength (u v : List Letter) : ℕ :=
  ((u.zip v).takeWhile (fun p => p.1 == p.2)).length

private theorem invRev_reduced {u : List Letter} (h : FreeGroup.IsReduced u) :
    FreeGroup.IsReduced (FreeGroup.invRev u) :=
  FreeGroup.IsReduced.of_reduce_eq (by rw [FreeGroup.reduce_invRev, h.reduce_eq])

private theorem reduced_at_mismatch {a b : Letter} {u v : List Letter}
    (hu : FreeGroup.IsReduced (a :: u)) (hv : FreeGroup.IsReduced (b :: v))
    (hab : a ≠ b) : FreeGroup.IsReduced (FreeGroup.invRev (a :: u) ++ b :: v) := by
  apply List.IsChain.append (invRev_reduced hu) hv
  rw [FreeGroup.invRev_cons, List.getLast?_append_of_ne_nil _ (by simp [FreeGroup.invRev])]
  simp only [FreeGroup.invRev, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.map_cons, List.map_nil, List.getLast?_singleton, List.head?_cons, Option.mem_def,
    Option.some.injEq]
  intro x hx y hy
  subst x
  subst y
  intro h
  rcases a with ⟨a, aSign⟩
  rcases b with ⟨b, bSign⟩
  dsimp at h ⊢
  subst b
  cases aSign <;> cases bSign <;> simp_all

private theorem common_split (u v : List Letter) (hu : FreeGroup.IsReduced u)
    (hv : FreeGroup.IsReduced v) :
    let k := commonLength u v
    u.take k = v.take k ∧ k ≤ u.length ∧ k ≤ v.length ∧
      FreeGroup.IsReduced (FreeGroup.invRev (u.drop k) ++ v.drop k) := by
  induction u generalizing v with
  | nil => simp [commonLength, FreeGroup.invRev_empty, hv]
  | cons a u ih =>
    cases v with
    | nil => simp [commonLength, invRev_reduced hu]
    | cons b v =>
      by_cases hab : a = b
      · subst b
        have hk : commonLength (a :: u) (a :: v) = commonLength u v + 1 := by
          simp [commonLength]
        dsimp only
        rw [hk]
        obtain ⟨he, h₁, h₂, hr⟩ := ih v (List.IsChain.tail hu) (List.IsChain.tail hv)
        exact ⟨by simp [he], Nat.succ_le_succ h₁, Nat.succ_le_succ h₂, hr⟩
      · have hk : commonLength (a :: u) (b :: v) = 0 := by simp [commonLength, hab]
        dsimp only
        rw [hk]
        simpa using reduced_at_mismatch hu hv hab

private theorem word_split (x : G) (k : ℕ) :
    FreeGroup.mk (x.toWord.take k) * FreeGroup.mk (x.toWord.drop k) = x := by
  rw [FreeGroup.mul_mk, List.take_append_drop, FreeGroup.mk_toWord]

private theorem relative_word (x y : G) :
    let k := commonLength x.toWord y.toWord
    (x⁻¹ * y).toWord = FreeGroup.invRev (x.toWord.drop k) ++ y.toWord.drop k := by
  dsimp only
  let k := commonLength x.toWord y.toWord
  obtain ⟨he, _, _, hr⟩ := common_split x.toWord y.toWord
    FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
  have hx := word_split x k
  have hy := word_split y k
  change x.toWord.take k = y.toWord.take k at he
  rw [← he] at hy
  have hp : x⁻¹ * y = (FreeGroup.mk (x.toWord.drop k))⁻¹ * FreeGroup.mk (y.toWord.drop k) := by
    calc
      x⁻¹ * y = (FreeGroup.mk (x.toWord.take k) * FreeGroup.mk (x.toWord.drop k))⁻¹ *
          (FreeGroup.mk (x.toWord.take k) * FreeGroup.mk (y.toWord.drop k)) := by rw [hx, hy]
      _ = _ := by group
  rw [hp, FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.toWord_mk, hr.reduce_eq]

def sharedPrefix (x y : G) : G :=
  prefixVertex x ((x.toWord.zip y.toWord).takeWhile (fun p => p.1 == p.2)).length
theorem prefix_distance (x y : G) :
    treeDist x y = wordLength x + wordLength y - 2*wordLength (sharedPrefix x y) := by
  let k := commonLength x.toWord y.toWord
  obtain ⟨_, hx, hy, _⟩ := common_split x.toWord y.toWord
    FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
  have hr : FreeGroup.IsReduced (x.toWord.take k) :=
    FreeGroup.isReduced_toWord.infix (List.take_prefix _ _).isInfix
  change (x⁻¹ * y).toWord.length =
    x.toWord.length + y.toWord.length - 2 * (FreeGroup.mk (x.toWord.take k)).toWord.length
  rw [relative_word, List.length_append, FreeGroup.invRev_length, List.length_drop,
    List.length_drop, FreeGroup.toWord_mk, hr.reduce_eq, List.length_take, min_eq_left hx]
  omega

theorem translated_parent (g y : G) (hy : y ≠ 1)
    (h : treeDist 1 (g*y) + treeDist (g*y) g ≠ treeDist 1 g) :
    g * parent y = parent (g*y) := by
  clear hy
  let x := g * y
  change treeDist 1 x + treeDist x g ≠ treeDist 1 g at h
  let k := commonLength g.toWord x.toWord
  obtain ⟨he, _, hx, _⟩ := common_split g.toWord x.toWord
    FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
  change g.toWord.take k = x.toWord.take k at he
  have hrel : g⁻¹ * x = y := by simp [x]
  have hyword : y.toWord = FreeGroup.invRev (g.toWord.drop k) ++ x.toWord.drop k := by
    simpa only [hrel] using relative_word g x
  have hb : x.toWord.drop k ≠ [] := by
    intro hb
    have hl : k = x.toWord.length := by
      have hh := congrArg List.length hb
      simp only [List.length_drop, List.length_nil] at hh
      omega
    have hdist : treeDist x g = treeDist g x := by
      simpa only [treeDist, wordLength, mul_inv_rev, inv_inv, FreeGroup.norm] using
        (FreeGroup.norm_inv_eq (x := g⁻¹ * x))
    apply h
    rw [hdist]
    simp only [treeDist, wordLength, inv_one, one_mul, hrel, hyword,
      hb, List.append_nil, FreeGroup.invRev_length, List.length_drop]
    omega
  change g * FreeGroup.mk y.toWord.dropLast = FreeGroup.mk x.toWord.dropLast
  rw [hyword, List.dropLast_append_of_ne_nil hb, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
  calc
    _ = FreeGroup.mk (g.toWord.take k) * FreeGroup.mk (x.toWord.drop k).dropLast := by
      have hs := word_split g k
      nth_rw 1 [← hs]
      group
    _ = _ := by
      rw [he, FreeGroup.mul_mk, ← List.dropLast_append_of_ne_nil hb, List.take_append_drop]

end CloseCStarAlgebras
