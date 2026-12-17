/-
Slice rank and the pivot lemma (Lemma 3, after Tao and Sawin, Proposition 4).

* `IsSlice`, `HasSliceRankLE`, `sliceRank`: slices, sums of `r` slices, slice rank.
* `isSlice_iff`: the definition of a slice agrees with the usual one.
* `hasSliceRankLE_card`: unit slices in one direction give `sliceRank T ≤ |X i|`.
* `card_le_of_hasSliceRankLE`: the pivot lemma. If the positions carry well-founded relations
  and `D` is a set of support points that pairwise differ in every coordinate, each maximal in
  the support, then every decomposition of `T` into slices has at least `|D|` slices.

This file imports only Mathlib.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Module

namespace FiveOrders

/-! ### Slices and slice rank -/

section Defs

variable {ι : Type*} {X : ι → Type*} {F : Type*} [Field F]

/-- `S` is a slice in direction `i`: a function of the `i`-th variable times a function that
does not depend on the `i`-th variable. -/
def IsSlice (i : ι) (S : (∀ j, X j) → F) : Prop :=
  ∃ (f : X i → F) (g : (∀ j, X j) → F),
    (∀ x y : ∀ j, X j, (∀ j, j ≠ i → x j = y j) → g x = g y) ∧ ∀ x, S x = f (x i) * g x

/-- The usual form of a slice: the second factor is a function of the remaining variables. -/
theorem isSlice_iff [DecidableEq ι] (i : ι) (S : (∀ j, X j) → F) :
    IsSlice i S ↔ ∃ (f : X i → F) (g : (∀ j : {j // j ≠ i}, X j) → F),
      ∀ x, S x = f (x i) * g (fun j => x j) := by
  constructor
  · rintro ⟨f, g, hg, hS⟩
    rcases isEmpty_or_nonempty (X i) with hE | ⟨⟨y0⟩⟩
    · exact ⟨f, fun _ => 0, fun x => (hE.false (x i)).elim⟩
    · refine ⟨f, fun z => g ((Equiv.piSplitAt i X).symm (y0, z)), fun x => ?_⟩
      rw [hS x]
      congr 1
      apply hg
      intro j hj
      simp [hj]
  · rintro ⟨f, g, hS⟩
    refine ⟨f, fun x => g (fun j => x j), fun x y hxy => ?_, hS⟩
    have h : (fun j : {j // j ≠ i} => x j) = fun j : {j // j ≠ i} => y j :=
      funext fun j => hxy j.1 j.2
    show g (fun j : {j // j ≠ i} => x j) = g (fun j : {j // j ≠ i} => y j)
    rw [h]

/-- `T` is a sum of `r` slices, in any directions. -/
def HasSliceRankLE (T : (∀ j, X j) → F) (r : ℕ) : Prop :=
  ∃ (dir : Fin r → ι) (S : Fin r → (∀ j, X j) → F),
    (∀ s, IsSlice (dir s) (S s)) ∧ ∀ x, T x = ∑ s, S s x

/-- The slice rank of `T`: the least number of slices with sum `T`. When no decomposition
exists the value is `0` by convention. By `hasSliceRankLE_card` a decomposition exists as soon
as one of the index sets `X i` is finite. -/
noncomputable def sliceRank (T : (∀ j, X j) → F) : ℕ :=
  sInf {r | HasSliceRankLE T r}

/-- A decomposition indexed by any finite type counts with the size of that type. -/
theorem HasSliceRankLE.of_fintype {σ : Type*} [Fintype σ] (T : (∀ j, X j) → F)
    (dir : σ → ι) (S : σ → (∀ j, X j) → F) (hS : ∀ s, IsSlice (dir s) (S s))
    (hT : ∀ x, T x = ∑ s, S s x) : HasSliceRankLE T (Fintype.card σ) := by
  classical
  let e := Fintype.equivFin σ
  refine ⟨fun s => dir (e.symm s), fun s => S (e.symm s), fun s => hS _, fun x => ?_⟩
  rw [hT x]
  exact (Fintype.sum_equiv e.symm _ _ (fun s => rfl)).symm

/-- **Unit slices.** Slicing along direction `i` writes any `T` as a sum of `|X i|` slices. -/
theorem hasSliceRankLE_card [DecidableEq ι] (i : ι) [Fintype (X i)] (T : (∀ j, X j) → F) :
    HasSliceRankLE T (Fintype.card (X i)) := by
  classical
  refine HasSliceRankLE.of_fintype T (fun _ : X i => i)
    (fun a x => (if x i = a then 1 else 0) * T (Function.update x i a)) (fun a => ?_)
    (fun x => ?_)
  · refine ⟨fun y => if y = a then 1 else 0, fun x => T (Function.update x i a), ?_,
      fun x => rfl⟩
    intro x y hxy
    have hupd : Function.update x i a = Function.update y i a := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · rw [Function.update_of_ne hj, Function.update_of_ne hj, hxy j hj]
    show T (Function.update x i a) = T (Function.update y i a)
    rw [hupd]
  · rw [Finset.sum_eq_single (x i)]
    · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- The slice rank is at most the size of any one of the index sets. -/
theorem sliceRank_le_card [DecidableEq ι] (i : ι) [Fintype (X i)] (T : (∀ j, X j) → F) :
    sliceRank T ≤ Fintype.card (X i) :=
  Nat.sInf_le (hasSliceRankLE_card i T)

/-- A lower bound for all decompositions is a lower bound for the slice rank, provided some
decomposition exists. -/
theorem le_sliceRank {T : (∀ j, X j) → F} {m r₀ : ℕ} (h₀ : HasSliceRankLE T r₀)
    (h : ∀ r, HasSliceRankLE T r → m ≤ r) : m ≤ sliceRank T :=
  le_csInf ⟨r₀, h₀⟩ fun r hr => h r hr

end Defs

/-! ### Pivots -/

section Pivots

variable {K : Type*} [Field K] {S : Type*} [Fintype S]

/-- Pivot count for a relation `r` in which every nonempty finite set has an `r`-minimal
element. If `P` contains every index `t` at which some member of `U` takes the value one while
vanishing at all `r`-smaller indices, then `dim U ≤ |P|`. The proof restricts `U` to `P` and
shows that the restriction is injective. -/
theorem finrank_le_card_pivots (r : S → S → Prop)
    (hmin : ∀ s : Finset S, s.Nonempty → ∃ t ∈ s, ∀ u ∈ s, ¬ r u t)
    (U : Submodule K (S → K)) (P : Finset S)
    (hP : ∀ t, (∃ f ∈ U, f t = 1 ∧ ∀ u, r u t → f u = 0) → t ∈ P) :
    finrank K U ≤ P.card := by
  classical
  let φ : U →ₗ[K] (P → K) :=
    { toFun := fun f t => f.1 t.1
      map_add' := fun f g => by funext t; simp
      map_smul' := fun c f => by funext t; simp }
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    by_contra hne
    have hex : ∃ s, f.1 s ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hne (Subtype.ext (funext hall))
    obtain ⟨s, hs⟩ := hex
    obtain ⟨t, ht, htmin⟩ := hmin (Finset.univ.filter fun s => f.1 s ≠ 0)
      ⟨s, by simp [hs]⟩
    have ht0 : f.1 t ≠ 0 := by simpa using ht
    have htP : t ∈ P := by
      refine hP t ⟨(f.1 t)⁻¹ • f.1, U.smul_mem _ f.2, ?_, ?_⟩
      · simp [ht0]
      · intro u hu
        have : f.1 u = 0 := by
          by_contra hu0
          exact htmin u (by simp [hu0]) hu
        simp [this]
    have : φ f ⟨t, htP⟩ = 0 := by rw [hf]; rfl
    exact ht0 this
  calc finrank K U ≤ finrank K (P → K) := LinearMap.finrank_le_finrank_of_injective hφ
    _ = P.card := by simp

end Pivots

/-! ### The pivot lemma -/

section PivotLemma

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
  {F : Type*} [Field F]

/-- Contracting a slice in direction `i` against a product of one-variable weights gives zero
as soon as the weight in position `i` is orthogonal to the one-variable factor of the slice. -/
theorem sum_slice_mul_prod_eq_zero (i : ι) (f : X i → F) (g : (∀ j, X j) → F)
    (hg : ∀ x y : ∀ j, X j, (∀ j, j ≠ i → x j = y j) → g x = g y)
    (w : ∀ j, X j → F) (hw : ∑ y, w i y * f y = 0) :
    ∑ x : ∀ j, X j, (f (x i) * g x) * ∏ j, w j (x j) = 0 := by
  classical
  let e := Equiv.piSplitAt i X
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun z _ => ?_
  rcases isEmpty_or_nonempty (X i) with hE | ⟨⟨y0⟩⟩
  · simp
  · have hi : ∀ y, (e.symm (y, z)) i = y := fun y => by simp [e]
    have hne : ∀ y j, j ≠ i → (e.symm (y, z)) j = (e.symm (y0, z)) j := by
      intro y j hj
      simp [e, hj]
    have hterm : ∀ y, (f ((e.symm (y, z)) i) * g (e.symm (y, z))) *
          ∏ j, w j ((e.symm (y, z)) j) =
        (w i y * f y) *
          (g (e.symm (y0, z)) * ∏ j ∈ ({i}ᶜ : Finset ι), w j ((e.symm (y0, z)) j)) := by
      intro y
      have hprod : ∏ j ∈ ({i}ᶜ : Finset ι), w j ((e.symm (y, z)) j) =
          ∏ j ∈ ({i}ᶜ : Finset ι), w j ((e.symm (y0, z)) j) :=
        Finset.prod_congr rfl fun j hj => by rw [hne y j (by simpa using hj)]
      rw [Fintype.prod_eq_mul_prod_compl i, hi y, hg _ _ (hne y), hprod]
      ring
    rw [Finset.sum_congr rfl fun y _ => hterm y, ← Finset.sum_mul, hw, zero_mul]

/-- **Pivot lemma.** Give each position `i` a well-founded relation `lt i`, for instance a
strict total order of a finite set. Let `D` be a set of points of the support of `T` such that
two distinct points of `D` differ in every coordinate, and such that every `b ∈ D` is maximal in
the support, meaning that a support point `x` with no coordinate `x i` below `b i` equals `b`.
Then every decomposition of `T` into slices has at least `|D|` slices. -/
theorem card_le_of_hasSliceRankLE (lt : ∀ i, X i → X i → Prop) (hwf : ∀ i, WellFounded (lt i))
    (T : (∀ j, X j) → F) (D : Finset (∀ j, X j))
    (hsupp : ∀ b ∈ D, T b ≠ 0)
    (hdiff : ∀ b ∈ D, ∀ b' ∈ D, ∀ i, b i = b' i → b = b')
    (hmax : ∀ b ∈ D, ∀ x, T x ≠ 0 → (∀ i, ¬ lt i (x i) (b i)) → x = b)
    {r : ℕ} (hr : HasSliceRankLE T r) : D.card ≤ r := by
  classical
  obtain ⟨dir, S, hS, hT⟩ := hr
  choose f g hg hfg using hS
  -- the one-variable factors of the slices in direction `i`
  let ψ : ∀ i, {s // dir s = i} → X i → F := fun i s => s.2 ▸ f s.1
  -- pairing of a weight on `X i` with these factors
  let φ : ∀ i, (X i → F) →ₗ[F] ({s // dir s = i} → F) := fun i =>
    { toFun := fun w s => ∑ y, w y * ψ i s y
      map_add' := fun w w' => by funext s; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w => by funext s; simp [Finset.mul_sum, mul_assoc] }
  -- the weights orthogonal to all factors in direction `i`
  let W : ∀ i, Submodule F (X i → F) := fun i => LinearMap.ker (φ i)
  have hW : ∀ s, ∀ w ∈ W (dir s), ∑ y, w y * f s y = 0 := by
    intro s w hw
    have h0 : φ (dir s) w = 0 := hw
    exact congrFun h0 ⟨s, rfl⟩
  have hdim : ∀ i, Fintype.card (X i) ≤
      finrank F (W i) + (Finset.univ.filter fun s => dir s = i).card := by
    intro i
    have hrn := LinearMap.finrank_range_add_finrank_ker (φ i)
    have hr : finrank F (LinearMap.range (φ i)) ≤ (Finset.univ.filter fun s => dir s = i).card := by
      calc finrank F (LinearMap.range (φ i)) ≤ finrank F ({s // dir s = i} → F) :=
            Submodule.finrank_le _
        _ = (Finset.univ.filter fun s => dir s = i).card := by
            rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]
    rw [Module.finrank_fintype_fun_eq_card] at hrn
    have hWdef : finrank F (W i) = finrank F (LinearMap.ker (φ i)) := rfl
    omega
  -- pivots of `W i`
  let P : ∀ i, Finset (X i) := fun i =>
    Finset.univ.filter fun t => ∃ w ∈ W i, w t = 1 ∧ ∀ u, lt i u t → w u = 0
  have hP : ∀ i, finrank F (W i) ≤ (P i).card := by
    intro i
    refine finrank_le_card_pivots (lt i) ?_ (W i) (P i) (fun t ht => by simpa [P] using ht)
    intro s hs
    obtain ⟨t, ht, hmin⟩ := (hwf i).has_min (s : Set (X i)) (Finset.coe_nonempty.2 hs)
    exact ⟨t, ht, fun u hu => hmin u hu⟩
  -- every point of `D` has a coordinate that is not a pivot
  have hkey : ∀ b ∈ D, ∃ i, b i ∉ P i := by
    intro b hb
    by_contra hall
    push_neg at hall
    have hall' : ∀ i, ∃ w ∈ W i, w (b i) = 1 ∧ ∀ u, lt i u (b i) → w u = 0 := fun i => by
      simpa [P] using hall i
    choose w hwW hw1 hw0 using hall'
    have hzero : ∑ x, T x * ∏ j, w j (x j) = 0 := by
      have h1 : ∀ x, T x * ∏ j, w j (x j) = ∑ s, (f s (x (dir s)) * g s x) * ∏ j, w j (x j) := by
        intro x
        rw [hT x, Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => by rw [hfg s x]
      rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
      exact Finset.sum_eq_zero fun s _ =>
        sum_slice_mul_prod_eq_zero (dir s) (f s) (g s) (hg s) w (hW s _ (hwW (dir s)))
    have hsingle : ∑ x, T x * ∏ j, w j (x j) = T b * ∏ j, w j (b j) := by
      refine Finset.sum_eq_single b (fun x _ hx => ?_) (fun h => absurd (Finset.mem_univ b) h)
      by_cases hTx : T x = 0
      · rw [hTx, zero_mul]
      · have hex : ∃ i, lt i (x i) (b i) := by
          by_contra hno
          push_neg at hno
          exact hx (hmax b hb x hTx hno)
        obtain ⟨i, hi⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (hw0 i _ hi), mul_zero]
    rw [hsingle, Finset.prod_eq_one fun j _ => hw1 j, mul_one] at hzero
    exact hsupp b hb hzero
  -- count: `b ↦ (i, b i)` embeds `D` into the non-pivots
  choose idx hidx using hkey
  have aux : ∀ (b b' : ∀ j, X j) (i i' : ι),
      (⟨i, b i⟩ : Σ i, X i) = ⟨i', b' i'⟩ → b i = b' i := by
    intro b b' i i' h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
    exact eq_of_heq h2
  have hinj : D.attach.card ≤ (Finset.univ.sigma fun i => (P i)ᶜ).card := by
    refine Finset.card_le_card_of_injOn
      (fun b => (⟨idx b.1 b.2, b.1 (idx b.1 b.2)⟩ : Σ i, X i)) ?_ ?_
    · intro b _
      exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_compl.2 (hidx b.1 b.2)⟩
    · intro b _ b' _ h
      exact Subtype.ext (hdiff b.1 b.2 b'.1 b'.2 _ (aux b.1 b'.1 _ _ h))
  rw [Finset.card_attach, Finset.card_sigma] at hinj
  have hfib : (Finset.univ : Finset (Fin r)).card =
      ∑ i : ι, (Finset.univ.filter fun s => dir s = i).card :=
    Finset.card_eq_sum_card_fiberwise (f := dir) (t := Finset.univ)
      (fun s _ => Finset.mem_coe.2 (Finset.mem_univ _))
  rw [Finset.card_univ, Fintype.card_fin] at hfib
  have hle : ∀ i : ι, ((P i)ᶜ).card ≤ (Finset.univ.filter fun s => dir s = i).card := by
    intro i
    have h1 := hdim i
    have h2 := hP i
    have h3 := Finset.card_compl (P i)
    omega
  calc D.card ≤ ∑ i : ι, ((P i)ᶜ).card := hinj
    _ ≤ ∑ i : ι, (Finset.univ.filter fun s => dir s = i).card :=
        Finset.sum_le_sum fun i _ => hle i
    _ = r := hfib.symm

/-- The pivot lemma as a lower bound for the slice rank. The extra hypothesis `h₀` says that
`T` has some decomposition, which holds for instance when `ι` is nonempty. -/
theorem card_le_sliceRank (lt : ∀ i, X i → X i → Prop) (hwf : ∀ i, WellFounded (lt i))
    (T : (∀ j, X j) → F) (D : Finset (∀ j, X j))
    (hsupp : ∀ b ∈ D, T b ≠ 0)
    (hdiff : ∀ b ∈ D, ∀ b' ∈ D, ∀ i, b i = b' i → b = b')
    (hmax : ∀ b ∈ D, ∀ x, T x ≠ 0 → (∀ i, ¬ lt i (x i) (b i)) → x = b)
    {r₀ : ℕ} (h₀ : HasSliceRankLE T r₀) : D.card ≤ sliceRank T :=
  le_sliceRank h₀ fun _ hr => card_le_of_hasSliceRankLE lt hwf T D hsupp hdiff hmax hr

end PivotLemma

end FiveOrders

#print axioms FiveOrders.isSlice_iff
#print axioms FiveOrders.HasSliceRankLE.of_fintype
#print axioms FiveOrders.hasSliceRankLE_card
#print axioms FiveOrders.sliceRank_le_card
#print axioms FiveOrders.le_sliceRank
#print axioms FiveOrders.finrank_le_card_pivots
#print axioms FiveOrders.sum_slice_mul_prod_eq_zero
#print axioms FiveOrders.card_le_of_hasSliceRankLE
#print axioms FiveOrders.card_le_sliceRank
