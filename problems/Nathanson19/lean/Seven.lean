module

public import Seeds
public import Order26
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# All orders for seven-element integer bases

The size comparison below uses the general packing estimate; no evaluation
of the optimum and no enumeration of signed integer bases is needed.
-/

namespace Nathanson19

def enoughSeven (h M : ℕ) : Bool :=
  decide (h ≤ M) && decide (capacityPolynomial h < 240 * M)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sevenSeeds_valid : sevenRows.all Row.valid = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sevenRows_cover : Row.rangeCheck sevenRows 6 2 204 enoughSeven = true := by
  decide +kernel

theorem seven_finite {h : ℕ} (hh : 2 ≤ h) (hu : h < 204) :
    ∃ M, HasInterval 6 h M ∧ h ≤ M ∧ capacityPolynomial h < 240 * M := by
  obtain ⟨M, hm, he⟩ := Row.certify sevenSeeds_valid sevenRows_cover hh hu
  exact ⟨M, hm, by simpa only [enoughSeven, Bool.and_eq_true, decide_eq_true_eq] using he⟩

/-- Shift the variable to make positivity coefficientwise. -/
theorem tail_comparison {r : ℕ} (hr : 35 ≤ r) :
    6*r * (6*r+1) * (6*r+2) * (6*r+3) * (6*r+9) < 240 * r^6 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  let z := 35 + s
  let b := 6*z * (6*z+1) * (6*z+2) * (6*z+3) * (6*z+9)
  have eq : 240 * z^6 = b + 2994893160 + 13901378076*s + 1923928020*s^2 +
      107808360*s^3 + 3029760*s^4 + 42624*s^5 + 240*s^6 := by
    dsimp [b, z]
    ring
  change b < 240 * z^6
  rw [eq]
  omega

theorem seven_tail {h : ℕ} (hh : 204 ≤ h) :
    ∃ M, HasInterval 6 h M ∧ h ≤ M ∧ capacityPolynomial h < 240 * M := by
  let r := h / 6 + 1
  have hr : 35 ≤ r := by dsimp [r]; omega
  have hi : h + 1 ≤ 6 * r := by dsimp [r]; omega
  have hm := (HasInterval.radix 6 (h / 6)).pad (h := h) (by omega)
  refine ⟨r^6, hm, ?_, ?_⟩
  · have hp : r^2 ≤ r^6 := Nat.pow_le_pow_right (by omega) (by decide)
    have hq : 6*r ≤ r^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  · apply lt_of_le_of_lt _ (tail_comparison hr)
    unfold capacityPolynomial
    gcongr ?_ * ?_ * ?_ * ?_ * ?_ <;> omega

/-- An explicit lower bound beating the packing obstruction at every order. -/
theorem seven_interval (h : ℕ) (hh : 2 ≤ h) :
    ∃ M, HasInterval 6 h M ∧ h ≤ M ∧ capacityPolynomial h < 240 * M := by
  rcases lt_or_ge h 204 with hu | hu
  · exact seven_finite hh hu
  · exact seven_tail hu

/-- No seven-element integer extremum has a flat representation pattern. -/
theorem seven_rigid {h L : ℕ} (hh : 2 ≤ h) : IsEmpty (FlatPattern 7 h L) := by
  constructor
  intro P
  obtain ⟨M, ⟨A, _, ha, hc⟩, hm, he⟩ := seven_interval h hh
  have hml := P.lower_bound ha hc
  have hu := P.packing_bound (by omega) (hm.trans hml)
  rw [← pairCap_seven] at he
  omega

/-- Nathanson, Problem 19, boundedness for all extremal seven-element
sets of integers, with no sign restriction and no zero-membership assumption. -/
theorem seven_bounded (h : ℕ) (hh : 2 ≤ h) : BoundedDiameters h := by
  by_contra hu
  obtain ⟨L, ⟨P⟩⟩ := exists_flatPattern (by omega) hu
  exact (seven_rigid hh).false P

end Nathanson19
