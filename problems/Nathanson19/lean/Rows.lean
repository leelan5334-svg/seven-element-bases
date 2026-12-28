module

public import Construction
public import Criterion

@[expose] public section

/-!
# Verification of a finite list of product constructions

Every list is part of the proof term. A data file, an external solver, and a
table of purported lower bounds are not inputs to the logical argument.
-/

namespace Nathanson19

/-- The first factor uses `split h` summands. The second gets the remainder. -/
structure Row where
  lo : ℕ
  hi : ℕ
  split : ℕ → ℕ
  left : Seed
  right : Seed

namespace Row

def valid (r : Row) : Bool := r.left.valid && r.right.valid

def lengthAt (r : Row) (h : ℕ) : ℕ :=
  r.left.lenAt (r.split h) * r.right.lenAt (h - r.split h)

def supports (r : Row) (d h : ℕ) (ok : ℕ → ℕ → Bool) : Bool :=
  decide (r.lo ≤ h) && decide (h ≤ r.hi) && decide (r.split h ≤ h) &&
  decide (r.left.t ≤ r.split h) && decide (r.right.t ≤ h - r.split h) &&
  decide (r.left.dim + r.right.dim = d) && ok h (r.lengthAt h)

theorem realize {r : Row} {d h : ℕ} {ok : ℕ → ℕ → Bool}
    (hv : r.valid = true) (hs : r.supports d h ok = true) :
    HasInterval d h (r.lengthAt h) ∧ ok h (r.lengthAt h) = true := by
  simp only [valid, Bool.and_eq_true] at hv
  simp only [supports, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, le⟩, p⟩, q⟩, dims⟩, good⟩ := hs
  have hm := (Seed.interval hv.1 p).mul (Seed.interval hv.2 q)
  rw [Nat.add_sub_of_le le, dims] at hm
  exact ⟨hm, good⟩

def rangeCheck (rs : List Row) (d lo hi : ℕ) (ok : ℕ → ℕ → Bool) : Bool :=
  (List.range hi).all fun h => decide (h < lo) || rs.any fun r => r.supports d h ok

theorem certify {rs : List Row} {d lo hi h : ℕ} {ok : ℕ → ℕ → Bool}
    (hv : rs.all valid = true) (hr : rangeCheck rs d lo hi ok = true)
    (hl : lo ≤ h) (hu : h < hi) : ∃ M, HasInterval d h M ∧ ok h M = true := by
  have he := List.all_eq_true.mp hr h (List.mem_range.mpr hu)
  rw [Bool.or_eq_true, decide_eq_true_eq] at he
  obtain ⟨r, hmem, hs⟩ := List.any_eq_true.mp (he.resolve_left (not_lt.mpr hl))
  exact ⟨_, realize (List.all_eq_true.mp hv r hmem) hs⟩

end Row

end Nathanson19
