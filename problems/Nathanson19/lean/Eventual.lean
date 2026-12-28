module

public import Quantitative

@[expose] public section

/-!
# An explicit sufficient range in every cardinality

For s = k - 1 and h ≥ s^(s+1), the elementary radix construction gives
an interval longer than s*h^(s-1). This entails both rigidity and a
positive answer to Schubr's second question in that range.
-/

namespace Nathanson19

variable {s h : ℕ} {A : Finset ℤ}

/-- A coarse bound whose factors telescope, valid even at h = 1. -/
theorem simplex_estimate (hh : 0 < h) (n : ℕ) :
    (h + n).choose h ≤ (n + 1) * h^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos n)
    have step := Nat.choose_mul_succ_eq (h + n) h
    rw [show h + n + 1 - h = n + 1 by omega] at step
    rw [← Nat.add_assoc, ← step]
    have hlin : h + n + 1 ≤ (n + 2) * h := by
      have he := Nat.mul_le_mul_left (n + 1) hh
      rw [Nat.mul_one] at he
      rw [show n + 2 = n + 1 + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
    calc
      _ ≤ ((n + 1) * h^n) * ((n + 2) * h) := Nat.mul_le_mul ih hlin
      _ = _ := by simp only [Nat.succ_eq_add_one, pow_succ]; ring

theorem pairCap_coarse (hs : 0 < s) (hh : 0 < h) :
    pairCap (s + 1) h ≤ 2 * (s * h^(s - 1)) := by
  have hi : (s + 1 - 1 + h - 1).choose h ≤ s * h^(s - 1) := by
    rw [show s + 1 - 1 + h - 1 = h + (s - 1) by omega]
    simpa [Nat.sub_add_cancel hs] using simplex_estimate hh (s - 1)
  unfold pairCap
  have hj := (Nat.choose_le_choose h
    (show s + 1 - 2 + h - 1 ≤ s + 1 - 1 + h - 1 by omega)).trans hi
  omega

theorem radix_beats_diameter (hs : 0 < s) (ht : s^(s + 1) ≤ h) :
    s * h^(s - 1) < (h / s + 1)^s := by
  apply Nat.lt_of_mul_lt_mul_left (a := s^s)
  calc
    _ = s^(s + 1) * h^(s - 1) := by rw [pow_succ, mul_assoc]
    _ ≤ h * h^(s - 1) := Nat.mul_le_mul_right _ ht
    _ = h^s := by rw [← pow_succ', Nat.sub_add_cancel hs]
    _ < (s * (h / s + 1))^s :=
      Nat.pow_lt_pow_left (Nat.lt_mul_div_succ h hs) hs.ne'
    _ = _ := by rw [mul_pow]

/-- A self-contained eventual boundedness theorem for all cardinalities. -/
theorem eventual_bounded (hs : 0 < s) (ht : s^(s + 1) ≤ h) :
    BoundedDiametersOf (s + 1) h := by
  have hh := lt_of_lt_of_le (Nat.pow_pos hs : 0 < s^(s + 1)) ht
  obtain ⟨B, _, hb, hc⟩ := (HasInterval.radix s (h / s)).pad (Nat.mul_div_le h s)
  have he := radix_beats_diameter hs ht
  have hm : h ≤ (h / s + 1)^s := by
    by_cases ho : s = 1
    · simp [ho]
    have hi := Nat.le_self_pow (show s - 1 ≠ 0 by omega) h
    exact (hi.trans (Nat.le_mul_of_pos_left _ hs)).trans he.le
  exact bounded_of_packing hh hb hc hm
    (lt_of_le_of_lt (pairCap_coarse hs hh) (Nat.mul_lt_mul_of_pos_left he (by decide)))

/-- The endpoint is at least the diameter. This formulation does not
need a separately defined function for the optimal endpoint. -/
theorem eventual_endpoint (hs : 0 < s) (ht : s^(s + 1) ≤ h) (ha : ExtremalOf (s + 1) h A) :
    diameter A ≤ s * h^(s - 1) ∧ Covers A h (diameter A + 1) := by
  have hh := lt_of_lt_of_le (Nat.pow_pos hs : 0 < s^(s + 1)) ht
  have hu := diameter_upper hh (eventual_bounded hs ht) ha
  have hb := ha.at_least ((HasInterval.radix s (h / s)).pad (Nat.mul_div_le h s))
  exact ⟨hu, hb.restrict (lt_of_le_of_lt hu (radix_beats_diameter hs ht))⟩

end Nathanson19
