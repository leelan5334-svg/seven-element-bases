module

public import PaperLemmas

@[expose] public section

/-!
Comparison with the recurrence R of Schubr, edition 1. This file is logically
downstream from the diameter proof. The comparison is not an assumption of it.
-/

namespace Nathanson19.Original

open Finset

/-- R(h,k) in a closed form, with h = n+2, k = j+3. -/
theorem recurrence_closed (n j : ℕ) :
    threshold (n+2) (j+3) =
      (n+j+1).choose (j+1) + (n+j+2).choose j := by
  induction n generalizing j with
  | zero =>
    simp only [Nat.zero_add, Nat.choose_self]
    rw [show (j+2).choose j = (j+2).choose 2 by rw [Nat.choose_symm_add]]
    rw [Nat.choose_two_right, threshold]
    dsimp only
    rw [show j+3-1 = j+2 by omega, show j+3-2 = j+2-1 by omega]
    omega
  | succ n ih =>
    induction j with
    | zero =>
      rw [show n.succ+2 = n+3 by omega, threshold_step, ih]
      have he : threshold (n+3) 2 = 1 := by rw [threshold, nextRow]
      rw [he]
      simp only [Nat.zero_add, Nat.add_zero, Nat.choose_zero_right, Nat.choose_one_right]
      omega
    | succ j hj =>
      have step := threshold_step n (j+1)
      rw [show n+3 = n.succ+2 by omega] at step
      rw [show j+1+2 = j+3 by omega, hj, ih] at step
      rw [step]
      rw [show n.succ+j.succ+1 = (n+j.succ+1)+1 by omega,
          show n.succ+j.succ+2 = (n+j.succ+2)+1 by omega,
          Nat.choose_succ_succ' (n+j.succ+1) (j+1),
          Nat.choose_succ_succ' (n+j.succ+2) j]
      rw [show n.succ+j+1 = n+j.succ+1 by omega, show n.succ+j+2 = n+j.succ+2 by omega]
      exact add_add_add_comm _ _ _ _

/-- The two-tag integer bound improves R exactly when h ≥ k. -/
theorem two_tag_comparison {h k : ℕ} (hh : 2 ≤ h) (hk : 3 ≤ k) :
    pairCap k h / 2 < threshold h k ↔ k ≤ h := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hh
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm] at hn hj
  subst h k
  rw [recurrence_closed]
  let m := n+j+1
  have he : pairCap (j+3) (n+2) =
      (m+2).choose (j+1) + (m+1).choose j := by
    unfold pairCap
    rw [show j+3-1+(n+2)-1 = n+2+(j+1) by omega,
        show j+3-2+(n+2)-1 = n+2+j by omega, Nat.choose_symm_add,
        Nat.choose_symm_add (a := n+2) (b := j)]
    rw [show n+2+(j+1) = m+2 by omega, show n+2+j = m+1 by omega]
  rw [he, Nat.choose_succ_succ' (m+1) j, Nat.choose_succ_succ' m j]
  have aux : m.choose j < m.choose (j+1) ↔ j+3 ≤ n+2 := by
    have hjm : 0 < m.choose j := Nat.choose_pos (by omega)
    constructor
    · intro ht
      have hi := Nat.mul_lt_mul_of_pos_right ht (Nat.succ_pos j)
      rw [Nat.choose_succ_right_eq] at hi
      have := Nat.lt_of_mul_lt_mul_left hi
      omega
    · intro hge
      apply Nat.lt_of_mul_lt_mul_right (a := j+1)
      rw [Nat.choose_succ_right_eq]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hjm
  change (_ / 2 < m.choose (j+1) + (m+1).choose j ↔ _)
  omega

private theorem hockey (j n : ℕ) :
    (∑ i ∈ range n, (j+i).choose j) = (j+n).choose (j+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, ← Nat.add_assoc, Nat.choose_succ_succ']
    omega

/-- The quotient bound is always strictly smaller than R, even at small h. -/
theorem three_tag_comparison {h k : ℕ} (hh : 2 ≤ h) (hk : 3 ≤ k) :
    sliceCap 3 k h + (h+k-5).choose (k-3) ≤ threshold h k ∧
    sliceCap 3 k h < threshold h k := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hh
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm] at hn hj
  subst h k
  let f := fun i : ℕ => n+2 - 3*(i+1)
  let I := range ((n+2)/3)
  have inj : Set.InjOn f ↑I := by
    intro a ha b hb eq
    simp only [I, mem_coe, mem_range] at ha hb
    dsimp [f] at eq
    omega
  have sub : I.image f ⊆ range n := by
    intro i hi
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hi
    have := mem_range.mp ht
    rw [mem_range]
    dsimp [f]
    omega
  have he : ∑ i ∈ I, (j+f i).choose j ≤ (j+n).choose (j+1) := by
    rw [← hockey]
    have H := sum_le_sum_of_subset_of_nonneg (f := fun i => (j+i).choose j) sub
      (fun _ _ _ => Nat.zero_le _)
    rwa [sum_image inj] at H
  have pos : 0 < (j+n).choose j := Nat.choose_pos (by omega)
  rw [recurrence_closed, show n+2+(j+3)-5 = j+n by omega,
    show j+3-3 = j by omega, show n+j+1 = (j+n)+1 by omega,
    Nat.choose_succ_succ' (j+n) j]
  unfold sliceCap
  rw [sum_range_succ', show j+3-3 = j by omega, Nat.mul_zero, Nat.sub_zero,
    show j+(n+2) = n+j+2 by omega]
  change (_ + _ ≤ _ ∧ _ < _)
  dsimp [I,f] at he
  omega

end Nathanson19.Original

#print axioms Nathanson19.Original.recurrence_closed
#print axioms Nathanson19.Original.two_tag_comparison
#print axioms Nathanson19.Original.three_tag_comparison
#check Nathanson19.Original.two_tag_comparison
#check Nathanson19.Original.three_tag_comparison
