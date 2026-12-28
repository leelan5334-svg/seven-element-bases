module

public import Compression
public import TwoLevels

@[expose] public section

/-!
# A diameter criterion for unrestricted integer bases

The use of the three heights is justified by extremality, not by the
interiority of an arbitrary slice. In particular, this bound is not asserted
for two-height slices without the hypothesis on an extremal pattern.
-/

namespace Nathanson19

open Finset

variable {k h L M : ℕ}

/-- An upper bound on twice the size of a flat extremal pattern. -/
def pairCap (k h : ℕ) : ℕ :=
  (k - 1 + h - 1).choose h + (k - 2 + h - 1).choose h

theorem FlatPattern.packing_bound (P : FlatPattern k h L) (hh : 0 < h) (hl : h ≤ L) :
    2 * L ≤ pairCap k h := by
  obtain ⟨i, j, r, hij, hjr⟩ := P.three_levels hh hl
  have hinj : Function.Injective P.x := by
    intro m n e
    have hm := P.value m
    rw [e, P.value] at hm
    exact Fin.ext (Int.ofNat_inj.mp hm.symm)
  exact Packing.three_height_bound P.x P.u hinj P.weight P.flat hij hjr

/-- A single long interval suffices, even on a set with fewer than `k` elements. -/
theorem bounded_of_packing (hh : 0 < h) {A : Finset ℤ} (ha : A.card ≤ k)
    (hc : Covers A h M) (hm : h ≤ M) (hl : pairCap k h < 2 * M) :
    BoundedDiametersOf k h := by
  by_contra hu
  obtain ⟨L, ⟨P⟩⟩ := exists_flatPattern_of_unbounded hu
  have he := P.lower_bound ha hc
  have hp := P.packing_bound hh (hm.trans he)
  omega

/-- The integer polynomial for the seven-element comparison. -/
def capacityPolynomial (h : ℕ) : ℕ :=
  (h + 1) * (h + 2) * (h + 3) * (h + 4) * (h + 10)

theorem pairCap_seven (h : ℕ) : 120 * pairCap 7 h = capacityPolynomial h := by
  have h₅ : (h + 5).choose h = (h + 5).choose 5 := by
    simpa using (Nat.choose_symm (n := h + 5) (k := h) (by omega)).symm
  have h₄ : (h + 4).choose h = (h + 4).choose 4 := by
    simpa using (Nat.choose_symm (n := h + 4) (k := h) (by omega)).symm
  have p₅ : 120 * (h + 5).choose 5 = (h + 5).descFactorial 5 :=
    (Nat.descFactorial_eq_factorial_mul_choose (h + 5) 5).symm
  have p₄ : 24 * (h + 4).choose 4 = (h + 4).descFactorial 4 :=
    (Nat.descFactorial_eq_factorial_mul_choose (h + 4) 4).symm
  unfold pairCap capacityPolynomial
  rw [show 7 - 1 + h - 1 = h + 5 by omega, show 7 - 2 + h - 1 = h + 4 by omega,
    h₅, h₄, mul_add, p₅, show 120 * (h + 4).choose 4 = 5 * (24 * (h + 4).choose 4) by ring,
    p₄]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero,
    Nat.sub_zero, show h + 5 - 4 = h + 1 by omega, show h + 5 - 3 = h + 2 by omega,
    show h + 5 - 2 = h + 3 by omega, show h + 5 - 1 = h + 4 by omega,
    show h + 4 - 3 = h + 1 by omega, show h + 4 - 2 = h + 2 by omega,
    show h + 4 - 1 = h + 3 by omega]
  ring

theorem bounded_seven_of_polynomial (hh : 0 < h) {A : Finset ℤ} (ha : A.card ≤ 7)
    (hc : Covers A h M) (hm : h ≤ M) (hl : capacityPolynomial h < 240 * M) :
    BoundedDiameters h := by
  apply bounded_of_packing (k := 7) hh ha hc hm
  rw [← pairCap_seven] at hl
  omega

end Nathanson19
