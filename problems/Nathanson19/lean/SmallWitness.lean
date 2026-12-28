module

public import SharpPacking
public import Construction

@[expose] public section

/-!
# A second proof at order 26

A four-element factor is sufficient for the stronger quotient bound.
No six-denomination table is used in this example.
-/

namespace Nathanson19

theorem small_factor : HasInterval 3 13 260 := by
  let s : Seed := ⟨[0, 1, 13, 34], 13, 260, 34, 3⟩
  have h : s.valid = true := by decide +kernel
  exact Seed.interval h (le_refl 13)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem small_capacity : sliceCap 3 7 26 = 66627 := by
  unfold sliceCap
  decide +kernel

theorem bounded_26_small : BoundedDiameters 26 := by
  have hi : HasInterval 6 26 67600 := small_factor.mul small_factor
  obtain ⟨A, _, ha, hc⟩ := hi
  exact bounded_of_sharp (k := 7) (by decide) (by decide) ha hc
    (by decide) (by rw [small_capacity]; decide)

end Nathanson19
