/-
Sharpness of the lengths: where certificates cannot exist.

* `subsingleton_of_hasCertificate_three`: only the trivial group has a certificate of length
  three (first part of Corollary 9, by a direct argument).
* `subsingleton_of_hasCertificate_four_exp_three`: a group of exponent three with a
  certificate of length four is trivial.
* `not_hasCertificate_four_of_three_dvd_card`: a finite abelian group whose order is divisible
  by three has no certificate of length four.
* `forall_hasCertificate_iff`: every finite abelian group carries a certificate of length `k`
  exactly when `k ≥ 5`.

These results limit the order method. They do not bound the slice rank of any tensor.

Imports `Main`.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import Mathlib.Tactic.FinCases
import Main

namespace FiveOrders

variable {G : Type*} [AddCommGroup G]

/-- **Length three never suffices.** A finite abelian group with a certificate of length three
is trivial. Let `a` be least in the order of position 0. Every pair `(y, w)` is the pair of
terms in positions 1 and 2 of a progression, so `a` must be greatest in the orders of
positions 1 and 2. In the same way the least element of position 2 is greatest in positions 0
and 1. The two coincide, so one element is both least and greatest in position 2. -/
theorem subsingleton_of_hasCertificate_three [Finite G] (h : HasCertificate G 3) :
    Subsingleton G := by
  obtain ⟨lt, ho, hu⟩ := h
  haveI := ho 0
  haveI := ho 2
  obtain ⟨a, -, ha⟩ := (Finite.wellFounded_of_trans_of_irrefl (lt 0)).has_min Set.univ
    ⟨0, trivial⟩
  obtain ⟨c, -, hc⟩ := (Finite.wellFounded_of_trans_of_irrefl (lt 2)).has_min Set.univ
    ⟨0, trivial⟩
  -- `a` is greatest in position 1
  have ha1 : ∀ y, ¬ lt 1 y a → y = a := by
    intro y hy
    have key := hu a (y - (a - y)) (a - y) (fun i => by
      fin_cases i
      · exact ha _ trivial
      · show ¬ lt 1 (y - (a - y) + 1 • (a - y)) a
        rw [one_nsmul, sub_add_cancel]
        exact hy
      · show ¬ lt 2 (y - (a - y) + 2 • (a - y)) a
        rw [two_nsmul, ← add_assoc, sub_add_cancel, add_sub_cancel]
        exact (ho 2).irrefl a)
    have h2 := key.2
    rw [sub_eq_zero] at h2
    exact h2.symm
  -- `c` is greatest in positions 1 and 2
  have hc1 : ∀ y, ¬ lt 1 y c → y = c := by
    intro y hy
    have key := hu c c (y - c) (fun i => by
      fin_cases i
      · show ¬ lt 0 (c + 0 • (y - c)) c
        rw [zero_nsmul, add_zero]
        exact (ho 0).irrefl c
      · show ¬ lt 1 (c + 1 • (y - c)) c
        rw [one_nsmul, add_sub_cancel]
        exact hy
      · exact hc _ trivial)
    exact sub_eq_zero.1 key.2
  have ha2 : ∀ w, ¬ lt 2 w a → w = a := by
    intro w hw
    have key := hu a (a - (w - a)) (w - a) (fun i => by
      fin_cases i
      · exact ha _ trivial
      · show ¬ lt 1 (a - (w - a) + 1 • (w - a)) a
        rw [one_nsmul, sub_add_cancel]
        exact (ho 1).irrefl a
      · show ¬ lt 2 (a - (w - a) + 2 • (w - a)) a
        rw [two_nsmul, ← add_assoc, sub_add_cancel, add_sub_cancel]
        exact hw)
    exact sub_eq_zero.1 key.2
  -- the greatest element of position 1 is unique
  have hac : a = c := by
    by_contra hne
    have h1 : lt 1 c a := by
      by_contra hno
      exact hne (ha1 c hno).symm
    have h2 : lt 1 a c := by
      by_contra hno
      exact hne (hc1 a hno)
    exact (ho 1).irrefl a ((ho 1).trans a c a h2 h1)
  subst hac
  exact ⟨fun x y => (ha2 x (hc x trivial)).trans (ha2 y (hc y trivial)).symm⟩

/-- **Exponent three.** A finite abelian group in which `3g = 0` for all `g`, with a certificate
of length four, is trivial. A progression of length four is then `(x, x+d, x+2d, x)`. Let `q`
be least in position 1 and `p` least in position 2. The progressions `(q, ·, z, q)` show that
`q` is greatest in position 2, and the progressions `(p, y, ·, p)` show that `p` is greatest in
position 1. If `p ≠ q`, put `e = q - p`. Then `(p - e, p, p + e, p - e)` is a nonconstant
progression that dominates `p - e`. -/
theorem subsingleton_of_hasCertificate_four_exp_three [Finite G]
    (h3 : ∀ g : G, 3 • g = 0) (h : HasCertificate G 4) : Subsingleton G := by
  obtain ⟨lt, ho, hu⟩ := h
  haveI := ho 1
  haveI := ho 2
  have two : ∀ w : G, 2 • w = -w := fun w =>
    eq_neg_of_add_eq_zero_left (by rw [← succ_nsmul]; exact h3 w)
  obtain ⟨q, -, hq⟩ := (Finite.wellFounded_of_trans_of_irrefl (lt 1)).has_min Set.univ
    ⟨0, trivial⟩
  obtain ⟨p, -, hp⟩ := (Finite.wellFounded_of_trans_of_irrefl (lt 2)).has_min Set.univ
    ⟨0, trivial⟩
  -- `q` is greatest in position 2
  have hq2 : ∀ z, z ≠ q → lt 2 z q := by
    intro z hz
    by_contra hno
    have key := hu q q (q - z) (fun i => by
      fin_cases i
      · show ¬ lt 0 (q + 0 • (q - z)) q
        rw [zero_nsmul, add_zero]
        exact (ho 0).irrefl q
      · exact hq _ trivial
      · show ¬ lt 2 (q + 2 • (q - z)) q
        rw [two, neg_sub, add_sub_cancel]
        exact hno
      · show ¬ lt 3 (q + 3 • (q - z)) q
        rw [h3, add_zero]
        exact (ho 3).irrefl q)
    exact hz (sub_eq_zero.1 key.2).symm
  -- `p` is greatest in position 1
  have hp1 : ∀ y, y ≠ p → lt 1 y p := by
    intro y hy
    by_contra hno
    have key := hu p p (y - p) (fun i => by
      fin_cases i
      · show ¬ lt 0 (p + 0 • (y - p)) p
        rw [zero_nsmul, add_zero]
        exact (ho 0).irrefl p
      · show ¬ lt 1 (p + 1 • (y - p)) p
        rw [one_nsmul, add_sub_cancel]
        exact hno
      · exact hp _ trivial
      · show ¬ lt 3 (p + 3 • (y - p)) p
        rw [h3, add_zero]
        exact (ho 3).irrefl p)
    exact hy (sub_eq_zero.1 key.2)
  by_cases hpq : p = q
  · -- one element is least and greatest in position 2
    subst hpq
    have hall : ∀ x, x = p := fun x => by
      by_contra hx
      exact hp x trivial (hq2 x hx)
    exact ⟨fun x y => (hall x).trans (hall y).symm⟩
  · exfalso
    obtain ⟨e, rfl⟩ : ∃ e, q = p + e := ⟨q - p, (add_sub_cancel p q).symm⟩
    have he : e ≠ 0 := fun h => hpq (by rw [h, add_zero])
    have hrp : p - e ≠ p := fun h => he (sub_eq_self.1 h)
    have hrq : p - e ≠ p + e := by
      intro h
      have h1 : -e = e := add_left_cancel (by rw [← sub_eq_add_neg]; exact h)
      have h2 : 2 • e = 0 := by
        rw [two_nsmul]
        nth_rewrite 1 [← h1]
        exact neg_add_cancel e
      rw [two] at h2
      exact he (neg_eq_zero.1 h2)
    have key := hu (p - e) (p - e) e (fun i => by
      fin_cases i
      · show ¬ lt 0 (p - e + 0 • e) (p - e)
        rw [zero_nsmul, add_zero]
        exact (ho 0).irrefl _
      · show ¬ lt 1 (p - e + 1 • e) (p - e)
        rw [one_nsmul, sub_add_cancel]
        exact fun h => (ho 1).irrefl _ ((ho 1).trans _ _ _ h (hp1 (p - e) hrp))
      · show ¬ lt 2 (p - e + 2 • e) (p - e)
        rw [two_nsmul, ← add_assoc, sub_add_cancel]
        exact fun h => (ho 2).irrefl _ ((ho 2).trans _ _ _ h (hq2 (p - e) hrq))
      · show ¬ lt 3 (p - e + 3 • e) (p - e)
        rw [h3, add_zero]
        exact (ho 3).irrefl _)
    exact he key.2

/-- **Length four fails when three divides the order.** A finite abelian group whose order is
divisible by three carries no certificate of length four. -/
theorem not_hasCertificate_four_of_three_dvd_card [Finite G] (h3 : 3 ∣ Nat.card G) :
    ¬ HasCertificate G 4 := by
  intro h
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card' (G := G) 3 h3
  let H : AddSubgroup G := AddSubgroup.zmultiples g
  have hH : Nat.card H = 3 := (Nat.card_zmultiples g).trans hg
  have hexp : ∀ x : H, 3 • x = 0 := fun x => by
    rw [← hH]
    exact card_nsmul_eq_zero'
  haveI := subsingleton_of_hasCertificate_four_exp_three hexp (h.subgroup H)
  have hle : Nat.card H ≤ 1 := Finite.card_le_one_iff_subsingleton.2 inferInstance
  omega

/-- **Five is the least length that serves every group.** Every finite abelian group carries a
certificate of length `k` if and only if `k ≥ 5`. -/
theorem forall_hasCertificate_iff (k : ℕ) :
    (∀ (G : Type) [AddCommGroup G] [Finite G], HasCertificate G k) ↔ 5 ≤ k := by
  constructor
  · intro h
    by_contra hk
    have h4 : HasCertificate (ZMod 3) 4 := (h (ZMod 3)).mono (by omega)
    exact not_hasCertificate_four_of_three_dvd_card
      (by rw [Nat.card_eq_fintype_card, ZMod.card]) h4
  · intro hk G _ _
    exact hasCertificate_of_five_le G hk

end FiveOrders

#print axioms FiveOrders.subsingleton_of_hasCertificate_three
#print axioms FiveOrders.subsingleton_of_hasCertificate_four_exp_three
#print axioms FiveOrders.not_hasCertificate_four_of_three_dvd_card
#print axioms FiveOrders.forall_hasCertificate_iff
