/-
Certificates: lists of total orders that single out the constant progressions.

* `IsCertificate`, `HasCertificate`: the definition (introduction).
* `HasCertificate.mono`: a certificate of length `k` gives one of every length `k' ≥ k`.
* `HasCertificate.of_injective`: certificates pull back along injective homomorphisms.
* `HasCertificate.of_ker`: the extension lemma (Lemma 5(a)). A certificate on the kernel and one
  on the target of a homomorphism give one on the source.
* `hasCertificate_of_forall_prime`: a finite abelian group carries a certificate of length `k`
  as soon as `ZMod p` does for every prime `p` dividing its order.

This file imports only Mathlib.

Lean 4.24.0, Mathlib revision f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Linarith

universe u

namespace FiveOrders

/-- A **certificate of length `k`** on an abelian group `G`: strict total orders
`lt 0, …, lt (k-1)` on `G` such that for every `a`, the only pair `(x, d)` for which no term
`x + i d` of the progression is below `a` in the `i`-th order is `(a, 0)`. Equivalently,
`(a, …, a)` is the only `k`-term progression whose `i`-th term is at least `a` in the `i`-th
order for every `i`. -/
structure IsCertificate {G : Type*} [AddCommGroup G] (k : ℕ) (lt : Fin k → G → G → Prop) :
    Prop where
  /-- Every `lt i` is a strict total order. -/
  order : ∀ i, IsStrictTotalOrder G (lt i)
  /-- Only the constant progression at `a` dominates `a`. -/
  unique : ∀ a x d : G, (∀ i : Fin k, ¬ lt i (x + (i : ℕ) • d) a) → x = a ∧ d = 0

/-- `G` carries a certificate of length `k`. -/
def HasCertificate (G : Type*) [AddCommGroup G] (k : ℕ) : Prop :=
  ∃ lt : Fin k → G → G → Prop, IsCertificate k lt

/-- The order of an injective key with values in `ℕ`. -/
theorem isStrictTotalOrder_of_key {α : Type*} (κ : α → ℕ) (hκ : Function.Injective κ) :
    IsStrictTotalOrder α (fun x y => κ x < κ y) :=
  { trichotomous := fun a b => by
      rcases lt_trichotomy (κ a) (κ b) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (hκ h))
      · exact Or.inr (Or.inr h)
    irrefl := fun a => lt_irrefl (κ a)
    trans := fun _ _ _ h h' => lt_trans h h' }

/-- The reversed order of an injective key with values in `ℕ`. -/
theorem isStrictTotalOrder_of_key_rev {α : Type*} (κ : α → ℕ) (hκ : Function.Injective κ) :
    IsStrictTotalOrder α (fun x y => κ y < κ x) :=
  { trichotomous := fun a b => by
      rcases lt_trichotomy (κ a) (κ b) with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl (hκ h))
      · exact Or.inl h
    irrefl := fun a => lt_irrefl (κ a)
    trans := fun _ _ _ h h' => lt_trans h' h }

variable {G : Type*} [AddCommGroup G] {k : ℕ}

/-- The trivial group carries a certificate of every length. -/
theorem hasCertificate_of_subsingleton [Subsingleton G] (k : ℕ) : HasCertificate G k :=
  ⟨fun _ _ _ => False,
    { order := fun _ =>
        { trichotomous := fun a b => Or.inr (Or.inl (Subsingleton.elim a b))
          irrefl := fun _ h => h
          trans := fun _ _ _ h _ => h }
      unique := fun a x d _ => ⟨Subsingleton.elim x a, Subsingleton.elim d 0⟩ }⟩

/-- A certificate of length `k` extends to every length `k' ≥ k`. The first `k` terms of a
progression of length `k'` form a progression with the same first term and step. -/
theorem HasCertificate.mono {k' : ℕ} (h : HasCertificate G k) (hkk' : k ≤ k') :
    HasCertificate G k' := by
  obtain ⟨lt, ho, hu⟩ := h
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    haveI : Subsingleton G := ⟨fun a b => (hu b a 0 (fun i => i.elim0)).1⟩
    exact hasCertificate_of_subsingleton k'
  · refine ⟨fun i => if h : (i : ℕ) < k then lt ⟨i, h⟩ else lt ⟨0, hk⟩, fun i => ?_, ?_⟩
    · by_cases h : (i : ℕ) < k
      · simp only [dif_pos h]
        exact ho _
      · simp only [dif_neg h]
        exact ho _
    · intro a x d hdom
      refine hu a x d fun i => ?_
      have h1 := hdom ⟨i, lt_of_lt_of_le i.2 hkk'⟩
      simpa [i.2] using h1

/-- Certificates pull back along injective homomorphisms. In particular they pass to
subgroups and across isomorphisms. -/
theorem HasCertificate.of_injective {G' : Type*} [AddCommGroup G'] (h : HasCertificate G' k)
    (e : G →+ G') (he : Function.Injective e) : HasCertificate G k := by
  obtain ⟨lt, ho, hu⟩ := h
  refine ⟨fun i x y => lt i (e x) (e y), fun i => ?_, ?_⟩
  · exact
      { trichotomous := fun a b => by
          rcases (ho i).trichotomous (e a) (e b) with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl (he h))
          · exact Or.inr (Or.inr h)
        irrefl := fun a => (ho i).irrefl (e a)
        trans := fun a b c => (ho i).trans (e a) (e b) (e c) }
  · intro a x d hdom
    obtain ⟨h1, h2⟩ := hu (e a) (e x) (e d) fun i hi =>
      hdom i (by rw [map_add, map_nsmul]; exact hi)
    exact ⟨he h1, he (by rw [h2, map_zero])⟩

/-- Certificates restrict to subgroups. -/
theorem HasCertificate.subgroup (h : HasCertificate G k) (H : AddSubgroup G) :
    HasCertificate H k :=
  h.of_injective H.subtype Subtype.val_injective

/-- **Extension lemma.** Let `φ : G → Q` be a homomorphism of abelian groups. If `Q` and the
kernel of `φ` carry certificates of length `k`, so does `G`. Compare first the images in `Q`,
and inside a fibre compare the differences from a chosen point of that fibre. -/
theorem HasCertificate.of_ker {Q : Type*} [AddCommGroup Q] (φ : G →+ Q)
    (hQ : HasCertificate Q k) (hK : HasCertificate φ.ker k) : HasCertificate G k := by
  obtain ⟨ltQ, hoQ, huQ⟩ := hQ
  obtain ⟨ltK, hoK, huK⟩ := hK
  -- a chosen point in each nonempty fibre
  let s : Q → G := Function.invFun φ
  have hs : ∀ g, φ (s (φ g)) = φ g := fun g => Function.invFun_eq ⟨g, rfl⟩
  let η : G → φ.ker := fun g =>
    ⟨g - s (φ g), by rw [AddMonoidHom.mem_ker, map_sub, hs, sub_self]⟩
  have hη : ∀ g g', φ g = φ g' → η g = η g' → g = g' := by
    intro g g' h1 h2
    have h3 : g - s (φ g) = g' - s (φ g') := congrArg Subtype.val h2
    rw [h1] at h3
    exact sub_left_inj.1 h3
  refine ⟨fun i g g' => ltQ i (φ g) (φ g') ∨ (φ g = φ g' ∧ ltK i (η g) (η g')),
    fun i => ?_, ?_⟩
  · exact
      { trichotomous := fun g g' => by
          rcases (hoQ i).trichotomous (φ g) (φ g') with h | h | h
          · exact Or.inl (Or.inl h)
          · rcases (hoK i).trichotomous (η g) (η g') with h' | h' | h'
            · exact Or.inl (Or.inr ⟨h, h'⟩)
            · exact Or.inr (Or.inl (hη g g' h h'))
            · exact Or.inr (Or.inr (Or.inr ⟨h.symm, h'⟩))
          · exact Or.inr (Or.inr (Or.inl h))
        irrefl := fun g h => by
          rcases h with h | ⟨-, h⟩
          · exact (hoQ i).irrefl _ h
          · exact (hoK i).irrefl _ h
        trans := fun a b c hab hbc => by
          rcases hab with h1 | ⟨e1, h1⟩ <;> rcases hbc with h2 | ⟨e2, h2⟩
          · exact Or.inl ((hoQ i).trans _ _ _ h1 h2)
          · exact Or.inl (by rw [← e2]; exact h1)
          · exact Or.inl (by rw [e1]; exact h2)
          · exact Or.inr ⟨e1.trans e2, (hoK i).trans _ _ _ h1 h2⟩ }
  · intro a x d hdom
    obtain ⟨hx, hd⟩ := huQ (φ a) (φ x) (φ d) fun i hi =>
      hdom i (Or.inl (by rw [map_add, map_nsmul]; exact hi))
    have hφ : ∀ i : Fin k, φ (x + (i : ℕ) • d) = φ a := by
      intro i
      rw [map_add, map_nsmul, hd, nsmul_zero, add_zero, hx]
    let d' : φ.ker := ⟨d, hd⟩
    have hηi : ∀ i : Fin k, η (x + (i : ℕ) • d) = η x + (i : ℕ) • d' := by
      intro i
      apply Subtype.ext
      show x + (i : ℕ) • d - s (φ (x + (i : ℕ) • d)) = x - s (φ x) + (i : ℕ) • d
      rw [hφ i, hx]
      exact add_sub_right_comm _ _ _
    obtain ⟨h1, h2⟩ := huK (η a) (η x) d' fun i hi =>
      hdom i (Or.inr ⟨hφ i, by rw [hηi i]; exact hi⟩)
    exact ⟨hη x a hx h1, congrArg Subtype.val h2⟩

/-- **Reduction to prime cyclic groups.** A finite abelian group of order `n` carries a
certificate of length `k` if `ZMod p` does for every prime `p` dividing `n`. The proof is an
induction on `n`: an element `g` of prime order `p` gives the subgroup `⟨g⟩ ≅ ZMod p` and the
smaller quotient by it, and the extension lemma applies. -/
theorem hasCertificate_of_forall_prime (k : ℕ) :
    ∀ (n : ℕ) (G : Type u) [AddCommGroup G] [Finite G], Nat.card G = n →
      (∀ p : ℕ, p.Prime → p ∣ n → HasCertificate (ZMod p) k) → HasCertificate G k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ hcard hp
    by_cases h1 : n = 1
    · haveI : Subsingleton G :=
        Finite.card_le_one_iff_subsingleton.1 (by rw [hcard, h1])
      exact hasCertificate_of_subsingleton k
    · obtain ⟨p, hpp, hpn⟩ := Nat.exists_prime_and_dvd h1
      haveI : Fact p.Prime := ⟨hpp⟩
      obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card' (G := G) p (by rw [hcard]; exact hpn)
      let H : AddSubgroup G := AddSubgroup.zmultiples g
      have hH : Nat.card H = p := (Nat.card_zmultiples g).trans hg
      have hmul : Nat.card G = Nat.card (G ⧸ H) * Nat.card H :=
        AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
      rw [hH, hcard] at hmul
      have hpos : 0 < Nat.card (G ⧸ H) := Nat.card_pos
      have hlt : Nat.card (G ⧸ H) < n := by
        have h2 := hpp.two_le
        nlinarith
      have hQ : HasCertificate (G ⧸ H) k :=
        ih _ hlt (G ⧸ H) rfl fun q hq hqd => hp q hq (hqd.trans ⟨p, hmul⟩)
      have hK : HasCertificate (QuotientAddGroup.mk' H).ker k := by
        rw [QuotientAddGroup.ker_mk']
        haveI : IsAddCyclic H := isAddCyclic_of_prime_card hH
        have hZ : HasCertificate (ZMod (Nat.card H)) k :=
          hp _ (by rw [hH]; exact hpp) (by rw [hH]; exact hpn)
        let e : ZMod (Nat.card H) ≃+ H := zmodAddCyclicAddEquiv inferInstance
        exact hZ.of_injective e.symm.toAddMonoidHom e.symm.injective
      exact HasCertificate.of_ker (QuotientAddGroup.mk' H) hQ hK

end FiveOrders

#print axioms FiveOrders.isStrictTotalOrder_of_key
#print axioms FiveOrders.isStrictTotalOrder_of_key_rev
#print axioms FiveOrders.hasCertificate_of_subsingleton
#print axioms FiveOrders.HasCertificate.mono
#print axioms FiveOrders.HasCertificate.of_injective
#print axioms FiveOrders.HasCertificate.subgroup
#print axioms FiveOrders.HasCertificate.of_ker
#print axioms FiveOrders.hasCertificate_of_forall_prime
