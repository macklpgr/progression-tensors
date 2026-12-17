/-
Explicit certificate of length four on cyclic 2-groups (Theorem 6).

* `bitRev m v`: the integer whose `m` binary digits are those of `v` in reverse order.
* `isCertificate_twoPowLT`: on `ZMod (2^m)`, the order of the bit-reversed representative,
  decreasing in positions 0 and 1 and increasing in positions 2 and 3, is a certificate of
  length four.

Imports `Certificate`.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Certificate

namespace FiveOrders

/-- Reverse the lowest `m` binary digits of `v`. The lowest digit of `v` becomes the digit of
weight `2^(m-1)`. Comparing `bitRev m v` and `bitRev m v'` compares the binary digits of `v`
and `v'` starting from the least significant one. -/
def bitRev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, v => 2 ^ m * (v % 2) + bitRev m (v / 2)

theorem bitRev_lt (m v : ℕ) : bitRev m v < 2 ^ m := by
  induction m generalizing v with
  | zero => simp [bitRev]
  | succ m ih =>
    have h1 := ih (v / 2)
    have h2 : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
    rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp only [bitRev, h] <;> omega

/-- `bitRev m` only sees the residue modulo `2^m`. -/
theorem bitRev_mod (m v : ℕ) : bitRev m (v % 2 ^ m) = bitRev m v := by
  induction m generalizing v with
  | zero => simp [bitRev]
  | succ m ih =>
    have h1 : v % 2 ^ (m + 1) = v % 2 + 2 * (v / 2 % 2 ^ m) := by
      rw [pow_succ', Nat.mod_mul]
    have h2 : v % 2 ^ (m + 1) % 2 = v % 2 := by omega
    have h3 : v % 2 ^ (m + 1) / 2 = v / 2 % 2 ^ m := by omega
    simp only [bitRev]
    rw [h2, h3, ih]

/-- **Key step for the bit-reversal order.** If the four terms `X, X+E, X+2E, X+3E` dominate
`A`, the first two in the decreasing order and the last two in the increasing order of
`bitRev m`, then `X ≡ A` and `E ≡ 0` modulo `2^m`. The proof compares the lowest binary digit
and passes to the halves. -/
theorem bitRev_dominate (m : ℕ) : ∀ A X E : ℕ,
    bitRev m X ≤ bitRev m A → bitRev m (X + E) ≤ bitRev m A →
    bitRev m A ≤ bitRev m (X + 2 * E) → bitRev m A ≤ bitRev m (X + 3 * E) →
    X % 2 ^ m = A % 2 ^ m ∧ E % 2 ^ m = 0 := by
  induction m with
  | zero =>
    intro A X E _ _ _ _
    simp [Nat.mod_one]
  | succ m ih =>
    intro A X E h1 h2 h3 h4
    simp only [bitRev] at h1 h2 h3 h4
    have e3 : (X + 2 * E) % 2 = X % 2 := by omega
    have e4 : (X + 3 * E) % 2 = (X + E) % 2 := by omega
    rw [e3] at h3
    rw [e4] at h4
    have bA := bitRev_lt m (A / 2)
    have b1 := bitRev_lt m (X / 2)
    have b2 := bitRev_lt m ((X + E) / 2)
    have b3 := bitRev_lt m ((X + 2 * E) / 2)
    have b4 := bitRev_lt m ((X + 3 * E) / 2)
    -- the lowest digits of `X` and of `X + E` agree with that of `A`
    have hX : X % 2 = A % 2 := by
      rcases Nat.mod_two_eq_zero_or_one X with hx | hx <;>
        rcases Nat.mod_two_eq_zero_or_one A with ha | ha <;>
        simp only [hx, ha, mul_zero, mul_one, zero_add] at h1 h3 ⊢ <;> omega
    have hXE : (X + E) % 2 = A % 2 := by
      rcases Nat.mod_two_eq_zero_or_one (X + E) with hx | hx <;>
        rcases Nat.mod_two_eq_zero_or_one A with ha | ha <;>
        simp only [hx, ha, mul_zero, mul_one, zero_add] at h2 h4 ⊢ <;> omega
    have hE : E % 2 = 0 := by omega
    rw [hX] at h1 h3
    rw [hXE] at h2 h4
    have g1 : bitRev m (X / 2) ≤ bitRev m (A / 2) := Nat.le_of_add_le_add_left h1
    have g2 : bitRev m (X / 2 + E / 2) ≤ bitRev m (A / 2) := by
      have e : (X + E) / 2 = X / 2 + E / 2 := by omega
      rw [← e]
      exact Nat.le_of_add_le_add_left h2
    have g3 : bitRev m (A / 2) ≤ bitRev m (X / 2 + 2 * (E / 2)) := by
      have e : (X + 2 * E) / 2 = X / 2 + 2 * (E / 2) := by omega
      rw [← e]
      exact Nat.le_of_add_le_add_left h3
    have g4 : bitRev m (A / 2) ≤ bitRev m (X / 2 + 3 * (E / 2)) := by
      have e : (X + 3 * E) / 2 = X / 2 + 3 * (E / 2) := by omega
      rw [← e]
      exact Nat.le_of_add_le_add_left h4
    obtain ⟨k1, k2⟩ := ih (A / 2) (X / 2) (E / 2) g1 g2 g3 g4
    rw [pow_succ', Nat.mod_mul, Nat.mod_mul, Nat.mod_mul, k1, k2, hX, hE]
    exact ⟨rfl, rfl⟩

/-- `bitRev m` is injective on residues modulo `2^m`. -/
theorem bitRev_injective (m : ℕ) {X A : ℕ} (h : bitRev m X = bitRev m A) :
    X % 2 ^ m = A % 2 ^ m :=
  (bitRev_dominate m A X 0 h.le (by simpa using h.le) (by simpa using h.ge)
    (by simpa using h.ge)).1

/-- **The bit-reversal orders** on `ZMod (2^m)`: decreasing order of the bit-reversed
representative in positions 0 and 1, increasing in positions 2 and 3. -/
def twoPowLT (m : ℕ) : Fin 4 → ZMod (2 ^ m) → ZMod (2 ^ m) → Prop
  | 0 => fun x y => bitRev m y.val < bitRev m x.val
  | 1 => fun x y => bitRev m y.val < bitRev m x.val
  | 2 => fun x y => bitRev m x.val < bitRev m y.val
  | 3 => fun x y => bitRev m x.val < bitRev m y.val

/-- The key of a term of a progression, computed on representatives. -/
theorem bitRev_val_add_nsmul (m : ℕ) (x d : ZMod (2 ^ m)) (i : ℕ) :
    bitRev m (x + i • d).val = bitRev m (x.val + i * d.val) := by
  have h : x + i • d = ((x.val + i * d.val : ℕ) : ZMod (2 ^ m)) := by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, nsmul_eq_mul]
  rw [h, ZMod.val_natCast, bitRev_mod]

/-- **Theorem 6.** The bit-reversal orders form a certificate of length four on
`ZMod (2^m)`. -/
theorem isCertificate_twoPowLT (m : ℕ) : IsCertificate 4 (twoPowLT m) where
  order := by
    have hinj : Function.Injective fun x : ZMod (2 ^ m) => bitRev m x.val := by
      intro x y hxy
      have h := bitRev_injective m hxy
      rw [Nat.mod_eq_of_lt (ZMod.val_lt x), Nat.mod_eq_of_lt (ZMod.val_lt y)] at h
      exact ZMod.val_injective _ h
    intro i
    fin_cases i
    · exact isStrictTotalOrder_of_key_rev _ hinj
    · exact isStrictTotalOrder_of_key_rev _ hinj
    · exact isStrictTotalOrder_of_key _ hinj
    · exact isStrictTotalOrder_of_key _ hinj
  unique := by
    intro a x d hdom
    have h0 : bitRev m (x + 0 • d).val ≤ bitRev m a.val := not_lt.1 (hdom 0)
    have h1 : bitRev m (x + 1 • d).val ≤ bitRev m a.val := not_lt.1 (hdom 1)
    have h2 : bitRev m a.val ≤ bitRev m (x + 2 • d).val := not_lt.1 (hdom 2)
    have h3 : bitRev m a.val ≤ bitRev m (x + 3 • d).val := not_lt.1 (hdom 3)
    rw [bitRev_val_add_nsmul] at h0 h1 h2 h3
    rw [zero_mul, add_zero] at h0
    rw [one_mul] at h1
    obtain ⟨k1, k2⟩ := bitRev_dominate m a.val x.val d.val h0 h1 h2 h3
    rw [Nat.mod_eq_of_lt (ZMod.val_lt x), Nat.mod_eq_of_lt (ZMod.val_lt a)] at k1
    rw [Nat.mod_eq_of_lt (ZMod.val_lt d)] at k2
    exact ⟨ZMod.val_injective _ k1, ZMod.val_injective _ (k2.trans ZMod.val_zero.symm)⟩

end FiveOrders

#print axioms FiveOrders.bitRev_lt
#print axioms FiveOrders.bitRev_mod
#print axioms FiveOrders.bitRev_dominate
#print axioms FiveOrders.bitRev_injective
#print axioms FiveOrders.bitRev_val_add_nsmul
#print axioms FiveOrders.isCertificate_twoPowLT
