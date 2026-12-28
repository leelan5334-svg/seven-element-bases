module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Int.Basic

@[expose] public section

/-!
# Nathanson, Problem 19 (v3), integer version with seven elements

Lengths include 0. The implication using Corollary 3.2 of Schubr (edition 1)
takes its mathematical input explicitly. The corollary is not postulated.
-/

namespace Nathanson19

/-- All sums of exactly h terms, with repetition. -/
def sums (A : Finset ℤ) : ℕ → Finset ℤ
  | 0 => {0}
  | h + 1 => (sums A h).biUnion fun t => A.image fun a => t + a

theorem mem_sums_succ {A : Finset ℤ} {h : ℕ} {x : ℤ} :
    x ∈ sums A (h + 1) ↔ ∃ t ∈ sums A h, ∃ a ∈ A, t + a = x := by
  simp only [sums, Finset.mem_biUnion, Finset.mem_image]

/-- Adding 0 as a denomination turns "at most h" into "exactly h". -/
theorem zero_padding (A : Finset ℤ) (h : ℕ) (x : ℤ) :
    x ∈ sums (insert 0 A) h ↔ ∃ t ≤ h, x ∈ sums A t := by
  induction h generalizing x with
  | zero => simp [sums]
  | succ h ih =>
    constructor
    · intro hx
      obtain ⟨y, hy, a, ha, rfl⟩ := mem_sums_succ.mp hx
      obtain ⟨t, ht, hy'⟩ := (ih y).mp hy
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact ⟨t, Nat.le_succ_of_le ht, by simpa using hy'⟩
      · exact ⟨t + 1, Nat.succ_le_succ ht,
          mem_sums_succ.mpr ⟨y, hy', a, ha', rfl⟩⟩
    · rintro ⟨t, ht, hx⟩
      rcases Nat.eq_or_lt_of_le ht with rfl | ht'
      · obtain ⟨y, hy, a, ha, he⟩ := mem_sums_succ.mp hx
        exact mem_sums_succ.mpr ⟨y, (ih y).mpr ⟨h, le_rfl, hy⟩, a,
          Finset.mem_insert_of_mem ha, he⟩
      · exact mem_sums_succ.mpr ⟨x, (ih x).mpr ⟨t, Nat.le_of_lt_succ ht', hx⟩,
          0, Finset.mem_insert_self _ _, by simp⟩

/-- Coverage of the half-open interval [0,L). -/
def Covers (A : Finset ℤ) (h L : ℕ) : Prop :=
  ∀ n : ℕ, n < L → (n : ℤ) ∈ sums A h

/-- Compare to all seven-element sets of integers, including those without zero. -/
def Extremal7 (h : ℕ) (A : Finset ℤ) : Prop :=
  A.card = 7 ∧ ∃ L : ℕ, 0 < L ∧ Covers A h L ∧
    ∀ B : Finset ℤ, B.card = 7 → ¬ Covers B h (L + 1)

/-- A bound may depend on h. Bounding all ordered differences bounds the diameter. -/
def BoundedDiameters (h : ℕ) : Prop :=
  ∃ D : ℕ, ∀ A : Finset ℤ, Extremal7 h A →
    ∀ x ∈ A, ∀ y ∈ A, x - y ≤ (D : ℤ)

/-- One row of the recurrence in Schubr, §3. Only indices k ≥ 2 are used. -/
def nextRow (previous : ℕ → ℕ) : ℕ → ℕ
  | 0 | 1 => 0
  | 2 => 1
  | k + 3 => nextRow previous (k + 2) + previous (k + 3)

/-- R(h,k) for h ≥ 1 and k ≥ 2. -/
def threshold : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | 1 => fun k => if k = 2 then 1 else k - 2
  | 2 => fun k => (k - 1) * (k - 2) / 2 + 1
  | h + 3 => nextRow (threshold (h + 2))

theorem threshold_step (h k : ℕ) :
    threshold (h + 3) (k + 3) =
      threshold (h + 3) (k + 2) + threshold (h + 2) (k + 3) := by
  rw [threshold, nextRow]

theorem threshold_26 : threshold 26 7 = 146160 := by decide +kernel

/-- Corollary 3.2 in a form needed by the certificate route, as a proof obligation. -/
def SliceCriterion (h : ℕ) : Prop :=
  ¬ BoundedDiameters h → ∀ A : Finset ℤ, A.card = 7 →
    ∀ L : ℕ, Covers A h L → L ≤ threshold h 7

/-- Consume a separately proved criterion and a verified coverage certificate. -/
theorem bounded_of_certificate {h L : ℕ} {A : Finset ℤ}
    (criterion : SliceCriterion h) (size : A.card = 7)
    (cover : Covers A h L) (large : threshold h 7 < L) :
    BoundedDiameters h := by
  by_contra unbounded
  exact (Nat.not_le_of_gt large) (criterion unbounded A size L cover)

/-- The original order-26 milestone, proved in Order26 and generalized in Seven. -/
def NextTarget : Prop := BoundedDiameters 26

end Nathanson19
