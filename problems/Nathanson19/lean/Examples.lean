module

public import Thresholds

@[expose] public section

/-!
Numerical cross-checks of the text and Table 1. These checks make no
optimality claim about the displayed sets. The full theorem was already
proved without using any of the following extra numerical assertions.
-/
namespace Nathanson19.Original

def firstGap (ds : List ℕ) (h L : ℕ) : Prop :=
  Covers (Bits.values ds) h L ∧ (L : ℤ) ∉ sums (Bits.values ds) h

private theorem gap_of_bits {ds : List ℕ} {h L : ℕ}
    (p : Bits.check ds h L = true) (q : (Bits.reach ds h).testBit L = false) :
    firstGap ds h L := ⟨Bits.sound p, Bits.missing q⟩

attribute [local irreducible] Covers sums Bits.values firstGap

theorem gaps_25_to_27 :
    firstGap [0, 1, 19, 157, 896, 5656, 19313] 25 129784 ∧
    firstGap [0, 1, 19, 157, 896, 5656, 19313] 26 149097 ∧
    firstGap [0, 1, 19, 157, 896, 5656, 19313] 27 168410 := by
  refine ⟨gap_of_bits ?_ ?_, ?_, gap_of_bits ?_ ?_⟩
  · decide +kernel
  · decide +kernel
  · unfold firstGap
    exact witness26
  · decide +kernel
  · decide +kernel

/-- The product lemma guarantees 67600. The actual first missing number is larger. -/
theorem gap_small_product :
    firstGap [0, 1, 13, 34, 260, 3380, 8840] 26 67826 := by
  apply gap_of_bits <;> decide +kernel

/-- The row for the whole range 24 to 30 makes a third, separate choice. -/
theorem gap_table_26 :
    firstGap [0, 1, 19, 138, 782, 5346, 13991] 26 134871 := by
  apply gap_of_bits <;> decide +kernel

theorem numbers_26_27 :
    capacityPolynomial 26 / 240 = 98658 ∧ threshold 26 7 = 146160 ∧
    threshold 27 7 = 173971 ∧ sliceCap 3 7 26 = 66627 ∧ 260 * 260 = (67600 : ℕ) := by
  exact ⟨by decide +kernel, threshold_26, by decide +kernel, small_capacity, by decide⟩

def statedMinima : List (ℕ × ℕ) :=
  [(3,2), (7,3), (5,4), (14,5), (8,6), (25,7), (155,8), (260,9),
   (56,11), (591,13), (1370,16), (512,19), (4454,23), (5331,30),
   (7024,31), (19474,42), (33086,59), (3784,60), (43214,72),
   (30615,90), (889967,130), (98029878,131)]

def rowMinimum (r : Row) (e : ℕ × ℕ) : Bool :=
  decide (r.lo ≤ e.2) && decide (e.2 ≤ r.hi) &&
  decide (r.lengthAt e.2 = capacityPolynomial e.2 / 240 + e.1) &&
  (List.range (r.hi + 1 - r.lo)).all (fun i =>
    let h := r.lo + i
    decide (capacityPolynomial h / 240 + e.1 ≤ r.lengthAt h) &&
    decide (capacityPolynomial h / 240 + 3 ≤ r.lengthAt h) &&
    (decide (h < 26) || decide (172 < h) ||
       decide (capacityPolynomial h / 240 + 3784 ≤ r.lengthAt h)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem table_minima :
    sevenRows.length = 22 ∧ statedMinima.length = 22 ∧
    (sevenRows.zip statedMinima).all (fun t => rowMinimum t.1 t.2) = true ∧
    (3,2) ∈ statedMinima ∧ (3784,60) ∈ statedMinima := by
  decide +kernel

theorem example_60 :
    31348 * (25 + 9 * 13) = (4451416 : ℕ) ∧
    capacityPolynomial 60 / 240 = 4447632 ∧
    4451416 = capacityPolynomial 60 / 240 + 3784 := by decide +kernel

end Nathanson19.Original

#print axioms Nathanson19.Original.gaps_25_to_27
#print axioms Nathanson19.Original.gap_small_product
#print axioms Nathanson19.Original.gap_table_26
#print axioms Nathanson19.Original.numbers_26_27
#print axioms Nathanson19.Original.table_minima
#print axioms Nathanson19.Original.example_60
#check Nathanson19.Original.gap_small_product
