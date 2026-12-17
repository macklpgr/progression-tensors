/-
Explicit certificates on cyclic groups.

* `isCertificate_oddLT`: Theorem 2. Five explicit orders form a certificate of length five on
  `ZMod (2h+1)`, that is, on every cyclic group of odd order.
* `isCertificate_twoLT`: Lemma 5(b). Four explicit orders form a certificate of length four on
  `ZMod 2`.

Imports `Certificate`.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Certificate

namespace FiveOrders

/-! ### Odd cyclic groups -/

/-- **The five orders of Theorem 2** on `ZMod n`, `n = 2h+1`. Write `⟨y⟩` for the
representative of `y` in `{0, …, n-1}`, which is `y.val`. Positions 0 and 4 order by `⟨y⟩`,
positions 1 and 3 by `⟨y + h⟩`, and position 2 by `⟨2y⟩` decreasing. -/
def oddLT (h : ℕ) : Fin 5 → ZMod (2 * h + 1) → ZMod (2 * h + 1) → Prop
  | 0 => fun x y => x.val < y.val
  | 1 => fun x y => (x + h).val < (y + h).val
  | 2 => fun x y => (2 * y).val < (2 * x).val
  | 3 => fun x y => (x + h).val < (y + h).val
  | 4 => fun x y => x.val < y.val

/-- A residue equal to the class of `m < n` has representative `m`. -/
theorem val_of_eq_natCast {n : ℕ} {z : ZMod n} {m : ℕ} (hz : z = (m : ZMod n)) (hm : m < n) :
    z.val = m := by
  rw [hz, ZMod.val_natCast, Nat.mod_eq_of_lt hm]

/-- A residue equal to the class of `m` with `n ≤ m < 2n` has representative `m - n`. -/
theorem val_of_eq_natCast_sub {n : ℕ} {z : ZMod n} {m : ℕ} (hz : z = (m : ZMod n))
    (h1 : n ≤ m) (h2 : m < 2 * n) : z.val = m - n := by
  rw [hz, ZMod.val_natCast, Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

/-- Two is cancellable modulo an odd number. -/
theorem eq_zero_of_two_mul {h : ℕ} (z : ZMod (2 * h + 1)) (hz : 2 * z = 0) : z = 0 := by
  have key : ((h : ZMod (2 * h + 1)) + 1) * 2 = 1 := by
    have h0 : ((2 * h + 1 : ℕ) : ZMod (2 * h + 1)) = 0 := ZMod.natCast_self _
    push_cast at h0
    linear_combination h0
  calc z = ((h : ZMod (2 * h + 1)) + 1) * 2 * z := by rw [key, one_mul]
    _ = ((h : ZMod (2 * h + 1)) + 1) * (2 * z) := by ring
    _ = 0 := by rw [hz, mul_zero]

/-- **Theorem 2.** The five orders `oddLT h` form a certificate of length five on
`ZMod (2h+1)`. -/
theorem isCertificate_oddLT (h : ℕ) : IsCertificate 5 (oddLT h) where
  order := by
    have hdbl : Function.Injective fun x : ZMod (2 * h + 1) => (2 * x).val := by
      intro x y hxy
      have h2 : 2 * x = 2 * y := ZMod.val_injective _ hxy
      exact sub_eq_zero.1 (eq_zero_of_two_mul _ (by rw [mul_sub, h2, sub_self]))
    have hshift : Function.Injective fun x : ZMod (2 * h + 1) =>
        (x + (h : ZMod (2 * h + 1))).val :=
      fun x y hxy => add_right_cancel (ZMod.val_injective _ hxy)
    intro i
    fin_cases i
    · exact isStrictTotalOrder_of_key _ (ZMod.val_injective _)
    · exact isStrictTotalOrder_of_key _ hshift
    · exact isStrictTotalOrder_of_key_rev _ hdbl
    · exact isStrictTotalOrder_of_key _ hshift
    · exact isStrictTotalOrder_of_key _ (ZMod.val_injective _)
  unique := by
    intro a x d hdom
    -- the five hypotheses, one for each position
    have h0 : a.val ≤ (x + 0 • d).val := not_lt.1 (hdom 0)
    have h1 : (a + h).val ≤ (x + 1 • d + h).val := not_lt.1 (hdom 1)
    have h2 : (2 * (x + 2 • d)).val ≤ (2 * a).val := not_lt.1 (hdom 2)
    have h3 : (a + h).val ≤ (x + 3 • d + h).val := not_lt.1 (hdom 3)
    have h4 : a.val ≤ (x + 4 • d).val := not_lt.1 (hdom 4)
    rw [zero_nsmul, add_zero] at h0
    rw [one_nsmul] at h1
    have hA : a.val < 2 * h + 1 := ZMod.val_lt a
    have hdouble : (2 * a) = ((2 * a.val : ℕ) : ZMod (2 * h + 1)) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_ofNat]
    rcases Nat.lt_or_ge h a.val with hcase | hcase
    · -- `⟨a⟩ ≥ h + 1`: positions 0, 2, 4
      have hX0 : x.val < 2 * h + 1 := ZMod.val_lt x
      have hX4 : (x + 4 • d).val < 2 * h + 1 := ZMod.val_lt _
      have hsum : 2 * (x + 2 • d) =
          ((x.val + (x + 4 • d).val : ℕ) : ZMod (2 * h + 1)) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        simp only [nsmul_eq_mul]
        push_cast
        ring
      have hv2 := val_of_eq_natCast_sub hsum (by omega) (by omega)
      have ha2 := val_of_eq_natCast_sub hdouble (by omega) (by omega)
      rw [hv2, ha2] at h2
      have e0 : x.val = a.val := by omega
      have e4 : (x + 4 • d).val = a.val := by omega
      have hx : x = a := ZMod.val_injective _ e0
      have hx4 : x + 4 • d = a := ZMod.val_injective _ e4
      have hd4 : 2 * (2 * d) = 0 := by
        simp only [nsmul_eq_mul] at hx4
        push_cast at hx4
        linear_combination hx4 - hx
      exact ⟨hx, eq_zero_of_two_mul d (eq_zero_of_two_mul _ hd4)⟩
    · -- `⟨a⟩ ≤ h`: positions 1, 2, 3
      have ha1 : (a + h).val = a.val + h :=
        val_of_eq_natCast (by rw [Nat.cast_add, ZMod.natCast_zmod_val]) (by omega)
      rw [ha1] at h1 h3
      have hV1 : (x + d + h).val < 2 * h + 1 := ZMod.val_lt _
      have hV3 : (x + 3 • d + h).val < 2 * h + 1 := ZMod.val_lt _
      obtain ⟨u1, hu1⟩ := Nat.exists_eq_add_of_le (show h ≤ (x + d + h).val by omega)
      obtain ⟨u3, hu3⟩ := Nat.exists_eq_add_of_le (show h ≤ (x + 3 • d + h).val by omega)
      have hx1 : x + d = (u1 : ZMod (2 * h + 1)) := by
        have e : x + d + h = ((h + u1 : ℕ) : ZMod (2 * h + 1)) := by
          rw [← hu1, ZMod.natCast_zmod_val]
        rw [Nat.cast_add] at e
        linear_combination e
      have hx3 : x + 3 • d = (u3 : ZMod (2 * h + 1)) := by
        have e : x + 3 • d + h = ((h + u3 : ℕ) : ZMod (2 * h + 1)) := by
          rw [← hu3, ZMod.natCast_zmod_val]
        rw [Nat.cast_add] at e
        linear_combination e
      have hsum : 2 * (x + 2 • d) = ((u1 + u3 : ℕ) : ZMod (2 * h + 1)) := by
        rw [Nat.cast_add, ← hx1, ← hx3]
        simp only [nsmul_eq_mul]
        push_cast
        ring
      have hv2 := val_of_eq_natCast hsum (by omega)
      have ha2 := val_of_eq_natCast hdouble (by omega)
      rw [hv2, ha2] at h2
      have e1 : u1 = a.val := by omega
      have e3 : u3 = a.val := by omega
      rw [e1, ZMod.natCast_zmod_val] at hx1
      rw [e3, ZMod.natCast_zmod_val] at hx3
      have hd : d = 0 := by
        refine eq_zero_of_two_mul d ?_
        simp only [nsmul_eq_mul] at hx3
        push_cast at hx3
        linear_combination hx3 - hx1
      rw [hd, add_zero] at hx1
      exact ⟨hx1, hd⟩

/-- Theorem 2 as an existence statement for every odd modulus. -/
theorem hasCertificate_zmod_odd {n : ℕ} (hn : Odd n) : HasCertificate (ZMod n) 5 := by
  obtain ⟨h, rfl⟩ := hn
  exact ⟨oddLT h, isCertificate_oddLT h⟩

/-! ### The group of order two -/

/-- **The four orders of Lemma 5(b)** on `ZMod 2`: `1 < 0` in positions 0 and 1, and `0 < 1` in
positions 2 and 3. -/
def twoLT : Fin 4 → ZMod 2 → ZMod 2 → Prop
  | 0 => fun x y => y.val < x.val
  | 1 => fun x y => y.val < x.val
  | 2 => fun x y => x.val < y.val
  | 3 => fun x y => x.val < y.val

instance : ∀ i x y, Decidable (twoLT i x y)
  | 0, x, y => inferInstanceAs (Decidable (y.val < x.val))
  | 1, x, y => inferInstanceAs (Decidable (y.val < x.val))
  | 2, x, y => inferInstanceAs (Decidable (x.val < y.val))
  | 3, x, y => inferInstanceAs (Decidable (x.val < y.val))

/-- **Lemma 5(b).** The four orders `twoLT` form a certificate of length four on `ZMod 2`. -/
theorem isCertificate_twoLT : IsCertificate 4 twoLT where
  order := by
    intro i
    fin_cases i
    · exact isStrictTotalOrder_of_key_rev _ (ZMod.val_injective 2)
    · exact isStrictTotalOrder_of_key_rev _ (ZMod.val_injective 2)
    · exact isStrictTotalOrder_of_key _ (ZMod.val_injective 2)
    · exact isStrictTotalOrder_of_key _ (ZMod.val_injective 2)
  unique := by decide

/-- Lemma 5(b) as an existence statement. -/
theorem hasCertificate_zmod_two : HasCertificate (ZMod 2) 4 :=
  ⟨twoLT, isCertificate_twoLT⟩

end FiveOrders

#print axioms FiveOrders.val_of_eq_natCast
#print axioms FiveOrders.val_of_eq_natCast_sub
#print axioms FiveOrders.eq_zero_of_two_mul
#print axioms FiveOrders.isCertificate_oddLT
#print axioms FiveOrders.hasCertificate_zmod_odd
#print axioms FiveOrders.isCertificate_twoLT
#print axioms FiveOrders.hasCertificate_zmod_two
