module

public import Adjacent
public import DifferenceDet
public import Seven
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-!
# An explicit diameter bound, of the correct order for fixed cardinality

The diameter of a rigid extremum with k+1 elements is at most k h^(k-1).
There is no unknown optimum on the right hand side. The same order of
magnitude is forced from below by a positional basis and the length of hA.
-/

namespace Nathanson19

open Finset

variable {k h L : ℕ} {A : Finset ℤ}

/-- The elementary word count suffices for existence of an optimum. -/
theorem sums_card_le (A : Finset ℤ) (h : ℕ) : (sums A h).card ≤ A.card ^ h := by
  induction h with
  | zero => simp [sums]
  | succ h ih =>
    rw [sums, pow_succ]
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _t ∈ sums A h, A.card := sum_le_sum fun _ _ => card_image_le
      _ = (sums A h).card * A.card := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ih

theorem Covers.length_le_card_pow (hc : Covers A h L) : L ≤ A.card ^ h := by
  have he : (range L).card ≤ (sums A h).card :=
    card_le_card_of_injOn Int.ofNat (fun m hm => hc m (mem_range.mp hm))
      Int.ofNat_injective.injOn
  rw [card_range] at he
  exact he.trans (sums_card_le _ _)

/-- The extremal class is nonempty, independently of diameter estimates. -/
theorem exists_extremal (h : ℕ) (hk : 0 < k) : ∃ A, ExtremalOf k h A := by
  classical
  let P := fun n => ∃ B : Finset ℤ, B.card = k ∧ Covers B h n
  have hb {n} (hn : P n) : n ≤ k ^ h := by
    obtain ⟨B, he, hc⟩ := hn
    rw [← he]
    exact hc.length_le_card_pow
  have h₁ : P 1 := by
    obtain ⟨B, hs, he⟩ := Infinite.exists_superset_card_eq ({0} : Finset ℤ) k (by simpa)
    refine ⟨B, he, ?_⟩
    intro m hm
    have hz : (0 : ℤ) ∈ B := hs (mem_singleton_self _)
    simpa [show m = 0 by omega] using mem_sums_repeat hz h
  obtain ⟨B, he, hc⟩ := Nat.findGreatest_spec (hb h₁) h₁
  refine ⟨B, he, _, Nat.le_findGreatest (hb h₁) h₁, hc, ?_⟩
  intro C hC hc'
  have hf : P (Nat.findGreatest P (k ^ h) + 1) := ⟨C, hC, hc'⟩
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hb hf) hf

/-- A bound for each ordered pair of elements, conditional only on qualitative
boundedness. This form is useful for every cardinality. -/
theorem effective_bound (hh : 0 < h) (hb : BoundedDiametersOf (k+1) h)
    (ha : ExtremalOf (k+1) h A) {x y : ℤ} (hx : x ∈ A) (hy : y ∈ A) :
    |x - y| ≤ (k : ℤ) * (h : ℤ) ^ (k - 1) := by
  by_cases he : x = y
  · rw [he, sub_self, abs_zero]
    exact mul_nonneg (Int.natCast_nonneg _) (pow_nonneg (Int.natCast_nonneg _) _)
  obtain ⟨hk, L, hp, hc, hmax⟩ := ha
  obtain ⟨B, z, hd, hz, hrows, hdiff⟩ :=
    adjacent_matrix hh hk hp hc hmax (isEmpty_flatPattern_of_bounded hh hb) hy
  obtain ⟨j, hj⟩ := hdiff x hx he
  rw [← hj]
  exact DifferenceDet.solution_bound B z hd hz hrows j

/-- The ordinary diameter, with value zero also assigned to the empty set. -/
def diameter (A : Finset ℤ) : ℕ :=
  if hA : A.Nonempty then (A.max' hA - A.min' hA).toNat else 0

theorem sub_le_diameter {x y : ℤ} (hx : x ∈ A) (hy : y ∈ A) :
    x - y ≤ (diameter A : ℤ) := by
  have hn : A.Nonempty := ⟨x, hx⟩
  rw [diameter, dite_eq_left hn]
  have := A.le_max' x hx
  have := A.min'_le y hy
  omega

theorem diameter_upper (hh : 0 < h) (hb : BoundedDiametersOf (k+1) h)
    (ha : ExtremalOf (k+1) h A) : diameter A ≤ k * h ^ (k - 1) := by
  have hn : A.Nonempty := card_pos.mp (by rw [ha.1]; omega)
  have he := (abs_le.mp (effective_bound hh hb ha (A.max'_mem hn) (A.min'_mem hn))).2
  rw [diameter, dite_eq_left hn]
  rw [← Nat.cast_pow, ← Nat.cast_mul] at he
  omega

theorem sums_sub_le {x y : ℤ} (hx : x ∈ sums A h) (hy : y ∈ sums A h) :
    x - y ≤ (h : ℤ) * diameter A := by
  induction h generalizing x y with
  | zero =>
    simp only [sums, mem_singleton] at hx hy
    simp [hx, hy]
  | succ h ih =>
    obtain ⟨u, hu, a, ha, rfl⟩ := mem_sums_succ.mp hx
    obtain ⟨v, hv, b, hb, rfl⟩ := mem_sums_succ.mp hy
    have := ih hu hv
    have := sub_le_diameter ha hb
    rw [Nat.cast_succ, add_mul, one_mul]
    omega

theorem Covers.length_le_diameter (hc : Covers A h L) : L ≤ h * diameter A + 1 := by
  by_cases hh : L = 0
  · omega
  have he := sums_sub_le (hc (L - 1) (by omega)) (hc 0 (by omega))
  rw [← Nat.cast_mul] at he
  omega

theorem ExtremalOf.at_least (ha : ExtremalOf (k+1) h A) (hi : HasInterval k h L) :
    Covers A h L := by
  obtain ⟨_, M, _, hc, hmax⟩ := ha
  obtain ⟨B, _, hb, hB⟩ := hi
  obtain ⟨C, hs, he⟩ := Infinite.exists_superset_card_eq B (k+1) hb
  apply hc.restrict
  by_contra hu
  exact hmax C he ((hB.of_subset hs).restrict (by omega))

/-- A matching-order lower bound for every extremal set, signed or not. -/
theorem diameter_lower (ha : ExtremalOf (k+1) h A) :
    (h / k + 1)^k ≤ h * diameter A + 1 :=
  (ha.at_least ((HasInterval.radix k (h / k)).pad (Nat.mul_div_le h k))).length_le_diameter

/-- Both sides of the order-of-magnitude result in the seven-element case. -/
theorem seven_diameter (hh : 2 ≤ h) (ha : Extremal7 h A) :
    (h / 6 + 1)^6 ≤ h * diameter A + 1 ∧ diameter A ≤ 6 * h^5 :=
  ⟨diameter_lower (k := 6) ha, diameter_upper (k := 6) (by omega) (seven_bounded h hh) ha⟩

/-- The extremal sets themselves, not just their diameters, lie in a finite box. -/
theorem seven_box (hh : 2 ≤ h) (ha : Extremal7 h A) :
    A ⊆ Icc (-(6 * (h : ℤ)^5)) (6 * (h : ℤ)^5) := by
  obtain ⟨_, hu⟩ := seven_diameter hh ha
  obtain ⟨_, L, hp, hc, _⟩ := ha
  have hz : (0 : ℤ) ∈ sums A h := by simpa using hc 0 hp
  intro x hx
  have h₁ := sums_sub_le (mem_sums_repeat hx h) hz
  have h₂ := sums_sub_le hz (mem_sums_repeat hx h)
  have hh' : 0 < (h : ℤ) := by omega
  have ht : (diameter A : ℤ) ≤ 6 * (h : ℤ)^5 := by exact_mod_cast hu
  rw [mem_Icc]
  constructor
  · have he : (h : ℤ) * (-x) ≤ (h : ℤ) * diameter A := by rw [mul_neg]; omega
    have := le_of_mul_le_mul_left he hh'
    omega
  · rw [sub_zero] at h₁
    exact (le_of_mul_le_mul_left h₁ hh').trans ht

theorem seven_extremals_finite (h : ℕ) (hh : 2 ≤ h) : {A | Extremal7 h A}.Finite := by
  let S := Icc (-(6 * (h : ℤ)^5)) (6 * (h : ℤ)^5)
  exact S.powerset.finite_toSet.subset fun _ ha => mem_powerset.mpr (seven_box hh ha)

/-- Nonvacuity, finiteness, and explicit two-sided estimates in a single statement. -/
theorem seven_classification (h : ℕ) (hh : 2 ≤ h) :
    {A | Extremal7 h A}.Nonempty ∧ {A | Extremal7 h A}.Finite ∧
    ∀ A, Extremal7 h A → (h / 6 + 1)^6 ≤ h * diameter A + 1 ∧ diameter A ≤ 6 * h^5 :=
  ⟨exists_extremal h (k := 7) (by decide), seven_extremals_finite h hh,
    fun _ ha => seven_diameter hh ha⟩

end Nathanson19
