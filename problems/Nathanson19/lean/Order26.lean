module

public import Criterion
public import BitCover

@[expose] public section

/-!
# The first target

This direct argument is recorded separately from the interval proof for
all orders. It uses the order-25 denominations of Challis and Robinson.
-/

namespace Nathanson19

attribute [local irreducible] Covers sums Bits.values

theorem bounded_26 : BoundedDiameters 26 := by
  have hs : (Bits.values [0, 1, 19, 157, 896, 5656, 19313]).card ≤ 7 := by
    unfold Bits.values
    exact Finset.card_image_le.trans ((List.toFinset_card_le _).trans (by decide))
  exact bounded_seven_of_polynomial (by decide) hs witness26.1 (by decide) (by decide +kernel)

theorem nextTarget_proved : NextTarget := bounded_26

end Nathanson19
