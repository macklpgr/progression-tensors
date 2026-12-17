# Lean proof that five orders give full slice rank

Six Lean 4 files. Together they prove, as one statement with no hypothesis left open, that for every finite abelian group `G`, every field `F` and every `k ≥ 5`, a function on `G^k` that vanishes off the `k`-term arithmetic progressions and is nonzero at every constant tuple has slice rank `|G|`. The values at nonconstant progressions are unrestricted and may be zero. This is Proposition 11 of Tao and Sawin with length five in place of eight. The files also prove the same for `k ≥ 4` on groups of order `2^m`, and that five is the least length at which the method covers every finite abelian group.

The Lean proof was generated using Claude Fable. See the [project overview](../README.md) for authorship, AI use and verification scope.

## Versions

- Lean 4.24.0
- Mathlib revision `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`

The numbering below follows the [paper](../paper/main.pdf).

## Definitions

All names live in the namespace `FiveOrders`.

| Lean name | File | Meaning |
|---|---|---|
| `IsSlice i S` | `SliceRank.lean` | `S x = f (x i) * g x` for some `f` on the `i`-th index set and some `g` that does not depend on the `i`-th variable. |
| `HasSliceRankLE T r` | `SliceRank.lean` | `T` is a sum of `r` slices, each in a direction of its own. |
| `sliceRank T` | `SliceRank.lean` | The least `r` with `HasSliceRankLE T r`, as an infimum in `ℕ`. |
| `IsProgression x` | `Main.lean` | `x i = a + i • d` for some `a, d ∈ G` and all `i < k`. The step `d` may be zero and terms may repeat. |
| `IsCertificate k lt` | `Certificate.lean` | Each `lt i` is a strict total order on `G`, and for all `a, x, d`, if no term `x + i • d` is below `a` in `lt i`, then `x = a` and `d = 0`. |
| `HasCertificate G k` | `Certificate.lean` | Some `lt` is a certificate of length `k` on `G`. |

Tensors are functions on a product `∀ j, X j` of index types, here `Fin k → G`, with values in a field. `isSlice_iff` shows that `IsSlice` agrees with the usual form `f (x i) * g (the other variables)`. The infimum defining `sliceRank` is over a nonempty set whenever one index set is finite (`hasSliceRankLE_card`). The main theorems are also stated without the infimum.

## Headline results

`G` is any finite abelian group (`[AddCommGroup G] [Finite G]`), `F` any field, and `T : (Fin k → G) → F`.

| Lean name | File | Statement |
|---|---|---|
| `sliceRank_progression_tensor` | `Main.lean` | If `5 ≤ k`, `T x = 0` whenever `x` is not a progression, and `T (fun _ => a) ≠ 0` for all `a`, then `sliceRank T = Nat.card G`. Theorem 1. |
| `progression_tensor_decompositions` | `Main.lean` | Under the same hypotheses `T` is a sum of `Nat.card G` slices, and every decomposition of `T` into `r` slices has `Nat.card G ≤ r`. |
| `sliceRank_progression_tensor_of_card_eq_two_pow` | `Main.lean` | The same conclusion for `4 ≤ k` when `Nat.card G = 2 ^ m`. |
| `sliceRank_four_term_zmod_four` | `Main.lean` | For `G = Z_4^n` and `k = 4` the slice rank is `4 ^ n`. |
| `card_diagonal_le_sliceRank` | `Main.lean` | For `5 ≤ k`, if `T` vanishes off the progressions and is nonzero at the constant tuples of a set `B`, then `B.card ≤ sliceRank T`. |
| `sliceRank_progression_indicator` | `Main.lean` | For `5 ≤ k` the indicator of the progressions has slice rank `Nat.card G`. This instance shows that the hypotheses can be met. |
| `hasCertificate_of_five_le` | `Main.lean` | Construction for Theorem 1. `HasCertificate G k` for every `k ≥ 5`. |
| `hasCertificate_of_four_le_of_card_eq_two_pow` | `Main.lean` | Two-group case of Theorem 1. `HasCertificate G k` for every `k ≥ 4` when `Nat.card G = 2 ^ m`. |
| `isCertificate_oddLT` | `Cyclic.lean` | Theorem 2. On `ZMod (2h+1)` the orders by `⟨y⟩` in positions 0 and 4, by `⟨y + h⟩` in positions 1 and 3, and by `⟨2y⟩` decreasing in position 2 form a certificate of length five. Here `⟨y⟩` is `y.val`. |
| `isCertificate_twoLT` | `Cyclic.lean` | Lemma 5(b). On `ZMod 2` the orders `1 < 0` in positions 0, 1 and `0 < 1` in positions 2, 3 form a certificate of length four. |
| `isCertificate_twoPowLT` | `TwoPower.lean` | Theorem 6. On `ZMod (2^m)` the order of the bit-reversed representative, decreasing in positions 0, 1 and increasing in positions 2, 3, is a certificate of length four. |
| `card_le_of_hasSliceRankLE` | `SliceRank.lean` | The pivot lemma (Lemma 3, after Tao and Sawin, Proposition 4). Stated for arbitrary finite index types with a well-founded relation in each position. |
| `HasCertificate.of_ker` | `Certificate.lean` | The extension lemma (Lemma 5(a)), for a homomorphism `φ : G →+ Q` with certificates on `Q` and on the kernel of `φ`. |
| `hasCertificate_of_forall_prime` | `Certificate.lean` | A finite abelian group carries a certificate of length `k` if `ZMod p` does for every prime `p` dividing its order. |
| `sliceRank_eq_card_of_hasCertificate` | `Main.lean` | Corollary 4. A certificate of length `k ≥ 1` on `G` forces slice rank `Nat.card G`. |

Limits of the method, in `Sharp.lean`. These concern certificates only. They say nothing about the slice rank of any tensor.

| Lean name | Statement |
|---|---|
| `subsingleton_of_hasCertificate_three` | A finite abelian group with a certificate of length three is trivial. The first part of Corollary 9, by a direct argument independent of Lemma 8. |
| `not_hasCertificate_four_of_three_dvd_card` | If `3 ∣ Nat.card G` there is no certificate of length four on `G`. |
| `forall_hasCertificate_iff` | Every finite abelian group (in `Type`) has a certificate of length `k` if and only if `5 ≤ k`. |

## How to check

Use Lean 4.24.0 and a built checkout of Mathlib at the revision above. The six local modules are self-contained apart from those dependencies. The replay program uses Python 3.10 or later and its standard library.

From the Mathlib checkout, obtain the environment with `lake env printenv LEAN_PATH` and the compiler location with `lake env which lean`. Set `LEAN_PATH` to the dependency directories using absolute paths and `LEAN` to the compiler executable. From this directory run

```sh
python3 -B replay.py
```

The program uses an empty temporary directory, builds the six supplied modules in dependency order with one worker and checks all 47 `#print axioms` reports. Each must name only a subset of `propext`, `Classical.choice` and `Quot.sound`. The script prints hashes of the Lean inputs for comparison with the table below.

The files contain no `sorry`, no `native_decide`, no `unsafe`, no `axiom` and no `set_option`. One proof (`isCertificate_twoLT`) uses `decide`, which the kernel checks by evaluation.

## Dependency order

```
SliceRank, Certificate          (Mathlib only)
Cyclic     ← Certificate
TwoPower   ← Certificate
Main       ← SliceRank, Certificate, Cyclic
Sharp      ← Main
```

`TwoPower` is not used by `Main`. The two-group case of Theorem 1 follows in `Main` from Lemma 5(b) and the extension lemma, and `TwoPower` proves the explicit orders for cyclic 2-groups separately.

The proof of the main theorem runs as follows.

1. `SliceRank.lean`. Given a decomposition into slices, the weights orthogonal to the one-variable factors in direction `i` form a space `W i` of codimension at most the number of slices in that direction. `finrank_le_card_pivots` bounds `dim W i` by the number of pivots. `sum_slice_mul_prod_eq_zero` shows that a product of such weights kills every slice. A point of `D` whose coordinates are all pivots would then give a single nonzero term, so every point of `D` has a non-pivot coordinate, and counting gives `|D| ≤ r`.
2. `Cyclic.lean`. Theorem 2 is the two-case argument on representatives in `ℕ`, with `2x₂ = x₁ + x₃ = x₀ + x₄`. Lemma 5(b) is a finite check.
3. `Certificate.lean`. Certificates pull back along injective homomorphisms, extend to longer lengths, and pass from a kernel and a target to the source. Induction on the order of the group, with an element of prime order from Cauchy's theorem, reduces every finite abelian group to the groups `ZMod p`.
4. `Main.lean`. The diagonal is the set `D` of the pivot lemma, and unit slices in position 0 give the upper bound.

## Scope and gaps

- Slice rank is defined for functions on a finite product of index sets, as in Karingula and Lovett. Tao and Sawin define it for elements of a tensor product of vector spaces. The identification of the two is standard and is not formalised here.
- The 2-group theorems assume `Nat.card G = 2 ^ m`. The equivalent condition that every element has order a power of two is not stated.
- `forall_hasCertificate_iff` quantifies over groups in the lowest universe `Type`. The positive results hold in every universe.
- Certificates of length four are settled here for groups of order `2^m` (they exist) and for groups of order divisible by 3 (they do not). The computer result for 5, 7 and 11 (Proposition 10), the equality in Corollary 9 and Lemma 8 are not formalised. No claim for ordinary four-term certificates at larger primes is made here.
- The window, random order, submodularity and weighted flag arguments of Sections 4–6 (Theorems 11 and 13–15, Corollaries 12 and 16) are outside the Lean proofs.
- The orders used for Theorem 1 on a general group are built by induction with choices of coset representatives. Explicit orders are proved only for `ZMod (2h+1)`, `ZMod 2` and `ZMod (2^m)`.
- Nothing here concerns partition rank, or tensors supported on other orderings of the points of a progression.
- The replay checks Lean’s own axiom reports. It does not use a second proof kernel.

## Files

| File | Lines | Results printed | SHA-256 |
|---|---|---|---|
| `SliceRank.lean` | 328 | 9 | `d1564a67ee7ea1fd705240067fb2f6d835ac4898e9061c5396d37900f41c27a1` |
| `Certificate.lean` | 221 | 8 | `775ade163d4c8cba3900e3b1d6f9e13c8027424cac789dff0dadb4acc58e4511` |
| `Cyclic.lean` | 189 | 7 | `c4e6dc37301c8078560168b536eb5af98cb78cfb86766f0b03e32a5fd79325d9` |
| `TwoPower.lean` | 158 | 6 | `74d83d259c69d239ac5a7083f315ee87867e202f18aca13399d603eb8b00d77a` |
| `Main.lean` | 226 | 13 | `a9850db25aa0421cd0900515ac4f590e31293c78c747a1985c9561ca8cf931b5` |
| `Sharp.lean` | 214 | 4 | `f2fc583517fd88a4e6dc4c08d1ed9663bda83fb9b6192ffeb2fcfac262fed62e` |

## Sources

- T. Tao and W. Sawin, [*Notes on the “slice rank” of tensors*](https://terrytao.wordpress.com/2016/08/24/notes-on-the-slice-rank-of-tensors/), blog post, 24 August 2016. Proposition 4 is the pivot lemma and Proposition 11 is the statement for `k ≥ 8`.
- S. R. Karingula and S. Lovett, [*Limitations of the slice rank method in additive combinatorics*](https://arxiv.org/abs/2609.27044v1), for the coordinate definition of slice rank and the case of tensors that are nonzero on every progression, from length four.
