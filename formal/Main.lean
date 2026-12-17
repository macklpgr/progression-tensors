/-
Main results.

* `hasCertificate_of_five_le`: Construction for Theorem 1. Every finite abelian group carries a certificate of
  every length `k ≥ 5`.
* `hasCertificate_of_four_le_of_card_eq_two_pow`: Two-group construction for Theorem 1. Every finite abelian group of
  order a power of two carries a certificate of every length `k ≥ 4`.
* `sliceRank_eq_card_of_hasCertificate`: Corollary 4. A certificate of length `k` forces every
  progression tensor of length `k` with nonzero diagonal to have slice rank `|G|`.
* `sliceRank_progression_tensor`: Theorem 1 (extending Tao–Sawin, Proposition 11).
* `card_diagonal_le_sliceRank`: for `k ≥ 5` the slice rank is at least the number of nonzero
  diagonal entries.
* `sliceRank_progression_indicator`: the indicator of the progressions as an instance.
* `sliceRank_progression_tensor_of_card_eq_two_pow`: the same for `k ≥ 4` on 2-groups.

Imports `SliceRank`, `Certificate` and `Cyclic`.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import SliceRank
import Certificate
import Cyclic

universe u

namespace FiveOrders

/-! ### Certificates on all finite abelian groups -/

/-- **Construction for Theorem 1.** Every finite abelian group carries a certificate of every length `k ≥ 5`. -/
theorem hasCertificate_of_five_le (G : Type u) [AddCommGroup G] [Finite G] {k : ℕ}
    (hk : 5 ≤ k) : HasCertificate G k := by
  have h5 : HasCertificate G 5 := by
    refine hasCertificate_of_forall_prime 5 (Nat.card G) G rfl fun p hp _ => ?_
    rcases hp.eq_two_or_odd' with rfl | hodd
    · exact hasCertificate_zmod_two.mono (by norm_num)
    · exact hasCertificate_zmod_odd hodd
  exact h5.mono hk

/-- **Two-group construction for Theorem 1.** Every finite abelian group whose order is a power of two carries a
certificate of every length `k ≥ 4`. -/
theorem hasCertificate_of_four_le_of_card_eq_two_pow (G : Type u) [AddCommGroup G] [Finite G]
    {m : ℕ} (hG : Nat.card G = 2 ^ m) {k : ℕ} (hk : 4 ≤ k) : HasCertificate G k := by
  have h4 : HasCertificate G 4 := by
    refine hasCertificate_of_forall_prime 4 (Nat.card G) G rfl fun p hp hdvd => ?_
    rw [hG] at hdvd
    have h2 : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hdvd)
    subst h2
    exact hasCertificate_zmod_two
  exact h4.mono hk

/-! ### Progression tensors -/

section Tensors

variable {G : Type*} [AddCommGroup G] {k : ℕ}

/-- `x` is a `k`-term arithmetic progression `(a, a + d, …, a + (k-1)d)`. The step `d` is
arbitrary. It may be zero, and the terms may repeat. -/
def IsProgression (x : Fin k → G) : Prop :=
  ∃ a d : G, ∀ i : Fin k, x i = a + (i : ℕ) • d

variable [Finite G] {F : Type*} [Field F]

omit [AddCommGroup G] in
/-- Slicing along one position writes any `T` on `G^k`, `k ≥ 1`, as a sum of `|G|` slices. -/
theorem hasSliceRankLE_natCard (hk : 0 < k) (T : (Fin k → G) → F) :
    HasSliceRankLE (X := fun _ : Fin k => G) T (Nat.card G) := by
  classical
  haveI := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  exact hasSliceRankLE_card (X := fun _ : Fin k => G) ⟨0, hk⟩ T

/-- **Corollary 4, counting nonzero diagonal entries.** If `G` carries a certificate of length
`k`, and `T` on `G^k` vanishes off the `k`-term progressions and is nonzero at the constant
tuple `(a, …, a)` for every `a ∈ B`, then `T` is not a sum of fewer than `|B|` slices. -/
theorem card_le_of_hasCertificate_of_diagonal (hk : 0 < k) (hc : HasCertificate G k)
    (T : (Fin k → G) → F) (hsupp : ∀ x, ¬ IsProgression x → T x = 0)
    (B : Finset G) (hdiag : ∀ a ∈ B, T (fun _ => a) ≠ 0) {r : ℕ}
    (hr : HasSliceRankLE (X := fun _ : Fin k => G) T r) : B.card ≤ r := by
  classical
  haveI := Fintype.ofFinite G
  obtain ⟨lt, hc⟩ := hc
  let D : Finset (Fin k → G) := B.image fun a => fun _ => a
  have hD : D.card = B.card :=
    Finset.card_image_of_injective _ (fun a b h => congrFun h ⟨0, hk⟩)
  rw [← hD]
  refine card_le_of_hasSliceRankLE (X := fun _ : Fin k => G) lt (fun i => ?_) T D ?_ ?_ ?_ hr
  · haveI := hc.order i
    exact Finite.wellFounded_of_trans_of_irrefl _
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact hdiag a ha
  · intro b hb b' hb' i h
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨a', -, rfl⟩ := Finset.mem_image.1 hb'
    have haa' : a = a' := h
    rw [haa']
  · intro b hb x hx hdom
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨y, d, hy⟩ : IsProgression x := by
      by_contra hnot
      exact hx (hsupp x hnot)
    obtain ⟨h1, h2⟩ := hc.unique a y d fun i hi => hdom i (by rw [hy i]; exact hi)
    funext i
    rw [hy i, h1, h2, nsmul_zero, add_zero]

/-- **Corollary 4, for decompositions.** If `G` carries a certificate of length `k`, then a
function on `G^k` that vanishes off the `k`-term progressions and is nonzero on the diagonal
is not a sum of fewer than `|G|` slices. -/
theorem card_le_of_hasCertificate (hk : 0 < k) (hc : HasCertificate G k)
    (T : (Fin k → G) → F) (hsupp : ∀ x, ¬ IsProgression x → T x = 0)
    (hdiag : ∀ a, T (fun _ => a) ≠ 0) {r : ℕ}
    (hr : HasSliceRankLE (X := fun _ : Fin k => G) T r) : Nat.card G ≤ r := by
  classical
  haveI := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact card_le_of_hasCertificate_of_diagonal hk hc T hsupp Finset.univ (fun a _ => hdiag a) hr

/-- **Corollary 4.** If `G` carries a certificate of length `k ≥ 1`, every function on `G^k`
that vanishes off the `k`-term progressions and is nonzero on the diagonal has slice rank
`|G|`, over every field. -/
theorem sliceRank_eq_card_of_hasCertificate (hk : 0 < k) (hc : HasCertificate G k)
    (T : (Fin k → G) → F) (hsupp : ∀ x, ¬ IsProgression x → T x = 0)
    (hdiag : ∀ a, T (fun _ => a) ≠ 0) :
    sliceRank (X := fun _ : Fin k => G) T = Nat.card G :=
  le_antisymm (Nat.sInf_le (hasSliceRankLE_natCard hk T))
    (le_sliceRank (hasSliceRankLE_natCard hk T) fun _ hr =>
      card_le_of_hasCertificate hk hc T hsupp hdiag hr)

end Tensors

/-! ### Slice rank of progression tensors -/

section Final

variable {G : Type u} [AddCommGroup G] [Finite G] {F : Type*} [Field F] {k : ℕ}

/-- **Theorem 1 (extending Tao–Sawin, Proposition 11).** Let `G` be a finite abelian
group, `F` a field and `k ≥ 5`. Every function `T` on `G^k` that vanishes off the `k`-term
progressions and is nonzero at every constant tuple has slice rank `|G|`. No condition is put
on the values of `T` at nonconstant progressions. They may be zero. -/
theorem sliceRank_progression_tensor (hk : 5 ≤ k) (T : (Fin k → G) → F)
    (hsupp : ∀ x, ¬ IsProgression x → T x = 0) (hdiag : ∀ a, T (fun _ => a) ≠ 0) :
    sliceRank (X := fun _ : Fin k => G) T = Nat.card G :=
  sliceRank_eq_card_of_hasCertificate (by omega) (hasCertificate_of_five_le G hk) T hsupp hdiag

/-- **Partial diagonals.** For `k ≥ 5`, a function on `G^k` that vanishes off the `k`-term
progressions has slice rank at least the number of its nonzero diagonal entries. -/
theorem card_diagonal_le_sliceRank (hk : 5 ≤ k) (T : (Fin k → G) → F)
    (hsupp : ∀ x, ¬ IsProgression x → T x = 0) (B : Finset G)
    (hdiag : ∀ a ∈ B, T (fun _ => a) ≠ 0) :
    B.card ≤ sliceRank (X := fun _ : Fin k => G) T :=
  le_sliceRank (hasSliceRankLE_natCard (by omega) T) fun _ hr =>
    card_le_of_hasCertificate_of_diagonal (by omega) (hasCertificate_of_five_le G hk) T hsupp B
      hdiag hr

/-- Theorem 1 without the infimum: such a `T` is a sum of `|G|` slices and of no fewer. -/
theorem progression_tensor_decompositions (hk : 5 ≤ k) (T : (Fin k → G) → F)
    (hsupp : ∀ x, ¬ IsProgression x → T x = 0) (hdiag : ∀ a, T (fun _ => a) ≠ 0) :
    HasSliceRankLE (X := fun _ : Fin k => G) T (Nat.card G) ∧
      ∀ r, HasSliceRankLE (X := fun _ : Fin k => G) T r → Nat.card G ≤ r :=
  ⟨hasSliceRankLE_natCard (by omega) T, fun _ hr =>
    card_le_of_hasCertificate (by omega) (hasCertificate_of_five_le G hk) T hsupp hdiag hr⟩

open Classical in
/-- **The indicator of the progressions.** For `k ≥ 5` the indicator function of the `k`-term
progressions of a finite abelian group has slice rank `|G|` over every field. This instance
shows that the hypotheses of `sliceRank_progression_tensor` can be met. -/
theorem sliceRank_progression_indicator (hk : 5 ≤ k) :
    sliceRank (X := fun _ : Fin k => G)
      (fun x : Fin k → G => if IsProgression x then (1 : F) else 0) = Nat.card G :=
  sliceRank_progression_tensor hk _ (fun _ hx => if_neg hx) fun a => by
    rw [if_pos ⟨a, 0, fun i => by rw [nsmul_zero, add_zero]⟩]
    exact one_ne_zero

/-- **Length four on 2-groups.** Let `G` be a finite abelian group of order `2^m`, `F` a field
and `k ≥ 4`. Every function `T` on `G^k` that vanishes off the `k`-term progressions and is
nonzero at every constant tuple has slice rank `|G|`. -/
theorem sliceRank_progression_tensor_of_card_eq_two_pow {m : ℕ} (hG : Nat.card G = 2 ^ m)
    (hk : 4 ≤ k) (T : (Fin k → G) → F)
    (hsupp : ∀ x, ¬ IsProgression x → T x = 0) (hdiag : ∀ a, T (fun _ => a) ≠ 0) :
    sliceRank (X := fun _ : Fin k => G) T = Nat.card G :=
  sliceRank_eq_card_of_hasCertificate (by omega)
    (hasCertificate_of_four_le_of_card_eq_two_pow G hG hk) T hsupp hdiag

/-- The same without the infimum. -/
theorem progression_tensor_decompositions_two_pow {m : ℕ}
    (hG : Nat.card G = 2 ^ m) (hk : 4 ≤ k) (T : (Fin k → G) → F)
    (hsupp : ∀ x, ¬ IsProgression x → T x = 0) (hdiag : ∀ a, T (fun _ => a) ≠ 0) :
    HasSliceRankLE (X := fun _ : Fin k => G) T (Nat.card G) ∧
      ∀ r, HasSliceRankLE (X := fun _ : Fin k => G) T r → Nat.card G ≤ r :=
  ⟨hasSliceRankLE_natCard (by omega) T, fun _ hr =>
    card_le_of_hasCertificate (by omega)
      (hasCertificate_of_four_le_of_card_eq_two_pow G hG hk) T hsupp hdiag hr⟩

end Final

/-- **Four-term progressions in `Z_4^n`.** Every function on `(Z_4^n)^4` that vanishes off the
four-term progressions and is nonzero at every constant tuple has slice rank `4^n`. -/
theorem sliceRank_four_term_zmod_four {n : ℕ} {F : Type*} [Field F]
    (T : (Fin 4 → (Fin n → ZMod 4)) → F)
    (hsupp : ∀ x, ¬ IsProgression x → T x = 0) (hdiag : ∀ a, T (fun _ => a) ≠ 0) :
    sliceRank (X := fun _ : Fin 4 => (Fin n → ZMod 4)) T = 4 ^ n := by
  have hcard : Nat.card (Fin n → ZMod 4) = 2 ^ (2 * n) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_mul]
    norm_num
  rw [sliceRank_progression_tensor_of_card_eq_two_pow hcard le_rfl T hsupp hdiag, hcard, pow_mul]
  norm_num

end FiveOrders

#print axioms FiveOrders.hasCertificate_of_five_le
#print axioms FiveOrders.hasCertificate_of_four_le_of_card_eq_two_pow
#print axioms FiveOrders.hasSliceRankLE_natCard
#print axioms FiveOrders.card_le_of_hasCertificate_of_diagonal
#print axioms FiveOrders.card_le_of_hasCertificate
#print axioms FiveOrders.sliceRank_eq_card_of_hasCertificate
#print axioms FiveOrders.sliceRank_progression_tensor
#print axioms FiveOrders.card_diagonal_le_sliceRank
#print axioms FiveOrders.progression_tensor_decompositions
#print axioms FiveOrders.sliceRank_progression_indicator
#print axioms FiveOrders.sliceRank_progression_tensor_of_card_eq_two_pow
#print axioms FiveOrders.progression_tensor_decompositions_two_pow
#print axioms FiveOrders.sliceRank_four_term_zmod_four
