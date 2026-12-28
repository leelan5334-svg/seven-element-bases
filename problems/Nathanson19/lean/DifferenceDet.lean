module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A determinant estimate for differences of weak compositions

A row is the difference of two vectors of nonnegative counts, each of
total mass at most `h`. We prove the bound `h^n` for an n-by-n determinant.
The cofactor range, including zero, is bounded by `h^(n-1)`: differences
of cofactors are determinants after merging two columns.
-/

namespace Nathanson19.DifferenceDet

open Matrix Finset

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

variable {n h : ℕ}

def Cost (h : ℕ) (v : Fin n → ℤ) : Prop :=
  ∃ p q : Fin n → ℕ, (∑ j, p j) ≤ h ∧ (∑ j, q j) ≤ h ∧
    ∀ j, v j = (p j : ℤ) - q j

def Budget (h : ℕ) (A : Square n) : Prop := ∀ i, Cost h (A i)

private theorem drop_cost {v : Fin (n+1) → ℤ} (hv : Cost h v) (j : Fin (n+1)) :
    Cost h (fun t => v (j.succAbove t)) := by
  obtain ⟨p, q, hp, hq, he⟩ := hv
  rw [Fin.sum_univ_succAbove _ j] at hp hq
  exact ⟨_, _, (Nat.le_add_left _ _).trans hp, (Nat.le_add_left _ _).trans hq,
    fun t => he (j.succAbove t)⟩

private def combine (p : Fin (n+1) → ℕ) (j l : Fin (n+1)) (t : Fin n) : ℕ :=
  p (j.succAbove t) + if j.succAbove t = l then p j else 0

private theorem combine_sum (p : Fin (n+1) → ℕ) {j l : Fin (n+1)} (hne : l ≠ j) :
    ∑ t, combine p j l t = ∑ t, p t := by
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hne
  rw [Fin.sum_univ_succAbove p j]
  simp only [combine, sum_add_distrib, Fin.succAbove_right_inj, sum_ite_eq',
    mem_univ, ↓reduceIte]
  exact add_comm _ _

private theorem merged_cost {v : Fin (n+1) → ℤ} (hv : Cost h v)
    {j l : Fin (n+1)} (hne : l ≠ j) :
    Cost h (fun t => if j.succAbove t = l then v l + v j else v (j.succAbove t)) := by
  obtain ⟨p, q, hp, hq, he⟩ := hv
  refine ⟨combine p j l, combine q j l, (combine_sum p hne).le.trans hp,
    (combine_sum q hne).le.trans hq, ?_⟩
  intro t
  by_cases hc : j.succAbove t = l
  · simp only [combine, hc, he, ↓reduceIte, Nat.cast_add]
    ring
  · simp [combine, hc, he]

/-- Column deletion preserves the row bounds, with any chosen rows. -/
theorem minor_budget {A : Square (n+1)} (ha : Budget h A)
    (f : Fin n → Fin (n+1)) (j : Fin (n+1)) :
    Budget h (A.submatrix f j.succAbove) :=
  fun i => drop_cost (ha (f i)) j

private def cof (A : Square (n+1)) (j : Fin (n+1)) : ℤ :=
  (-1 : ℤ)^j.val * (A.submatrix Fin.succ j.succAbove).det

private theorem expand (A : Square (n+1)) : A.det = ∑ j, A 0 j * cof A j := by
  rw [det_succ_row_zero]
  apply sum_congr rfl
  intro j _
  unfold cof
  ring

private theorem cof_update (A : Square (n+1)) (w : Fin (n+1) → ℤ) (j : Fin (n+1)) :
    cof (A.updateRow 0 w) j = cof A j := by
  have he : (A.updateRow 0 w).submatrix Fin.succ j.succAbove =
      A.submatrix Fin.succ j.succAbove := by
    ext a b
    simp [Matrix.updateRow_apply]
  rw [cof, cof, he]

private def joined (A : Square (n+1)) (j l : Fin (n+1)) : Square (n+1) :=
  A.updateCol l fun i => A i l + A i j

private theorem merge_cof (A : Square (n+1)) {j l : Fin (n+1)} (hne : l ≠ j) :
    cof A j - cof A l = cof (joined A j l) j := by
  let w : Fin (n+1) → ℤ := fun t => (if t = j then 1 else 0) - (if t = l then 1 else 0)
  let B := A.updateRow 0 w
  have hb : B.det = cof A j - cof A l := by
    rw [expand]
    simp only [B, cof_update, Matrix.updateRow_self, w, sub_mul, ite_mul, zero_mul, one_mul,
      sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  have hc : joined B j l = (joined A j l).updateRow 0 (fun t => if t = j then 1 else 0) := by
    ext i t
    by_cases h0 : i = 0
    · subst i
      by_cases ht : t = l
      · simp [B, joined, w, ht, hne, hne.symm]
      · simp [B, joined, w, ht]
    · simp [B, joined, Matrix.updateCol_apply, Matrix.updateRow_apply, h0]
  calc
    _ = B.det := hb.symm
    _ = (joined B j l).det := (Matrix.det_updateCol_add_self B hne).symm
    _ = _ := by
      rw [hc, expand]
      simp only [cof_update, Matrix.updateRow_self, ite_mul, zero_mul, one_mul,
        sum_ite_eq', mem_univ, ↓reduceIte]

/-- A nonnegative measure of mass at most h evaluates a function in
`[a,b]` inside `[h*a,h*b]`, provided the interval contains zero. -/
private theorem range_sum (p : Fin n → ℕ) (hp : ∑ j, p j ≤ h) (c : Fin n → ℤ)
    {a b : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b) (hlo : ∀ j, a ≤ c j) (hhi : ∀ j, c j ≤ b) :
    (h : ℤ) * a ≤ ∑ j, (p j : ℤ) * c j ∧ ∑ j, (p j : ℤ) * c j ≤ (h : ℤ) * b := by
  have hm : (∑ j, (p j : ℤ)) ≤ (h : ℤ) := by rw [← Nat.cast_sum]; exact Int.ofNat_le.mpr hp
  constructor
  · apply (mul_le_mul_of_nonpos_right hm ha).trans
    rw [sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hlo j) (Int.natCast_nonneg _)
  · apply le_trans _ (mul_le_mul_of_nonneg_right hm hb)
    rw [sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hhi j) (Int.natCast_nonneg _)

private theorem linear_bound {v : Fin n → ℤ} (hv : Cost h v) (c : Fin n → ℤ)
    {b : ℤ} (hb : 0 ≤ b) (hc : ∀ j, |c j| ≤ b) (hd : ∀ j l, |c j - c l| ≤ b) :
    |∑ j, v j * c j| ≤ (h : ℤ) * b := by
  let S := insert (0 : ℤ) (univ.image c)
  have hz : (0 : ℤ) ∈ S := mem_insert_self _ _
  have hne : S.Nonempty := ⟨0, hz⟩
  have hw (x : ℤ) (hx : x ∈ S) (y : ℤ) (hy : y ∈ S) : x - y ≤ b := by
    rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
    · simpa using hb
    · obtain ⟨l, _, rfl⟩ := mem_image.mp hy
      have := abs_le.mp (hc l)
      omega
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      simpa using (abs_le.mp (hc j)).2
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hx
      obtain ⟨l, _, rfl⟩ := mem_image.mp hy
      exact (abs_le.mp (hd j l)).2
  have hwidth := mul_le_mul_of_nonneg_left
    (hw _ (S.max'_mem hne) _ (S.min'_mem hne)) (Int.natCast_nonneg h)
  rw [mul_sub] at hwidth
  have hmem (j : Fin n) : c j ∈ S := mem_insert_of_mem (mem_image_of_mem _ (mem_univ j))
  have est (p : Fin n → ℕ) (hp : ∑ j, p j ≤ h) :=
    range_sum p hp c (S.min'_le _ hz) (S.le_max' _ hz)
      (fun j => S.min'_le _ (hmem j)) (fun j => S.le_max' _ (hmem j))
  obtain ⟨p, q, hp, hq, he⟩ := hv
  have h₁ := est p hp
  have h₂ := est q hq
  simp only [he, sub_mul, sum_sub_distrib]
  rw [abs_le]
  constructor <;> omega

/-- The row-dependent form of Schinzel's determinant inequality. -/
theorem det_bound_rows (A : Square n) (w : Fin n → ℕ) (ha : ∀ i, Cost (w i) (A i)) :
    |A.det| ≤ ∏ i, (w i : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let b := ∏ i : Fin n, (w i.succ : ℤ)
    have hp : 0 ≤ b := Finset.prod_nonneg fun i _ => Int.natCast_nonneg _
    have hc (j : Fin (n+1)) : |cof A j| ≤ b := by
      rw [cof, abs_mul, abs_neg_one_pow, one_mul]
      exact ih _ (fun i => w i.succ) fun i => drop_cost (ha i.succ) j
    have hd (j l : Fin (n+1)) : |cof A j - cof A l| ≤ b := by
      by_cases he : l = j
      · simpa only [he, sub_self, abs_zero] using hp
      rw [merge_cof A he, cof, abs_mul, abs_neg_one_pow, one_mul]
      apply ih _ (fun i => w i.succ)
      intro i
      convert merged_cost (ha i.succ) he using 1
      funext t
      simp only [joined, Matrix.submatrix_apply, Matrix.updateCol_apply]
    rw [expand, Fin.prod_univ_succ]
    exact linear_bound (ha 0) (cof A) hp hc hd

theorem det_bound_minor (A : Square (n+1)) (w : Fin (n+1) → ℕ)
    (ha : ∀ i, Cost (w i) (A i)) (i j : Fin (n+1)) :
    |(A.submatrix i.succAbove j.succAbove).det| ≤
      ∏ l : Fin n, (w (i.succAbove l) : ℤ) :=
  det_bound_rows _ _ fun l => drop_cost (ha (i.succAbove l)) j

/-- Sharp for a diagonal matrix with diagonal h. -/
theorem det_bound (A : Square n) (ha : Budget h A) : |A.det| ≤ (h : ℤ)^n := by
  simpa using det_bound_rows A (fun _ => h) ha

/-- When the right hand side is all ones, expanding in that column costs only
the number of rows. Each complementary minor still has the original budget. -/
theorem unit_column_bound (A : Square (n+1)) (ha : Budget h A) (j : Fin (n+1)) :
    |(A.updateCol j (fun _ => 1)).det| ≤ ((n + 1 : ℕ) : ℤ) * (h : ℤ)^n := by
  rw [Matrix.det_succ_column _ j]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin (n+1), (h : ℤ)^n := by
      apply sum_le_sum
      intro i _
      have he : (A.updateCol j (fun _ => 1)).submatrix i.succAbove j.succAbove =
          A.submatrix i.succAbove j.succAbove := by
        ext a b
        simp only [Matrix.submatrix_apply, Matrix.updateCol_ne (Fin.succAbove_ne j b)]
      rw [he, Matrix.updateCol_self, mul_one, abs_mul, abs_neg_one_pow, one_mul]
      exact det_bound _ (minor_budget ha _ _)
    _ = _ := by simp

/-- Cramer's rule with an integer, nonzero denominator. -/
theorem solution_bound (A : Square n) (z : Fin n → ℤ)
    (hdet : A.det ≠ 0) (he : A.mulVec z = fun _ => 1)
    (ha : Budget h A) (j : Fin n) : |z j| ≤ (n : ℤ) * (h : ℤ)^(n-1) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    have hc : A.cramer (fun _ => 1) = A.det • z := by
      rw [Matrix.cramer_eq_adjugate_mulVec, ← he, Matrix.mulVec_mulVec,
        Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hd := congrFun hc j
    rw [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at hd
    have hb := unit_column_bound A ha j
    rw [hd, abs_mul] at hb
    exact (le_mul_of_one_le_left (abs_nonneg (z j)) (Int.one_le_abs hdet)).trans hb

end Nathanson19.DifferenceDet
