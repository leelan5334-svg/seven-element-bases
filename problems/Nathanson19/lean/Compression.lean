module

public import Rigidity
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A packing inequality for three distinct heights

Project away one of the outside coordinates of a slice. A second copy of
every point with positive middle coordinate fits next to it. The two copies
cannot collide, since one step between the outer heights is larger than
the step from the middle height to an outer height.
-/

namespace Nathanson19

open Finset

namespace Packing

variable {k h L : ℕ} {i j r : Fin k}

/-- Number of weak compositions supported on a prescribed set of indices. -/
theorem count (s : Finset (Fin k)) (n : ℕ) :
    (s.piAntidiag n).card = (s.card + n - 1).choose n := by
  rw [← card_finsuppAntidiag_nat_eq_choose (s := s)]
  simp only [finsuppAntidiag, card_map, card_attach]

/-- Move the whole low coordinate and `t` units of the middle one to the high one. -/
def pack (i j r : Fin k) (x : Fin k → ℕ) (t : ℕ) (l : Fin k) : ℕ :=
  if l = i then 0 else if l = j then x j - t else if l = r then x r + x i + t else x l

variable (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)

include hij hir hjr in
private theorem accounting (x : Fin k → ℕ) {t : ℕ} (ht : t ≤ x j) (l : Fin k) :
    x l + (if l = r then x i + t else 0) =
      pack i j r x t l + (if l = i then x i else 0) + (if l = j then t else 0) := by
  by_cases hi : l = i
  · subst l; simp [pack, hij, hir]
  by_cases hj : l = j
  · subst l; simp [pack, hi, hjr, Nat.sub_add_cancel ht]
  by_cases hr : l = r
  · subst l; simp [pack, hi, hj, add_assoc]
  simp [pack, hi, hj, hr]

include hij hir hjr in
private theorem weight (x : Fin k → ℕ) {t : ℕ} (ht : t ≤ x j) :
    ∑ l, pack i j r x t l = ∑ l, x l := by
  have hh := sum_congr (s₁ := univ) rfl fun l _ => accounting hij hir hjr x ht l
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte] at hh
  omega

include hij hir hjr in
private theorem moment (u : Fin k → ℤ) (x : Fin k → ℕ) {t : ℕ} (ht : t ≤ x j)
    (hx : ∑ l, (x l : ℤ) * u l = 0) :
    ∑ l, (pack i j r x t l : ℤ) * u l =
      (x i : ℤ) * (u r - u i) + t * (u r - u j) := by
  have hh := sum_congr (s₁ := univ) rfl fun l _ =>
    congrArg (fun n : ℕ => (n : ℤ) * u l) (accounting hij hir hjr x ht l)
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_zero, add_mul, ite_mul, zero_mul,
    sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, hx] at hh
  linear_combination -hh

/-- Within a single slice, the two tagged images are jointly injective. -/
theorem separate (u : Fin k → ℤ) (hu : u i < u j) (hv : u j < u r)
    {x y : Fin k → ℕ} {s t : ℕ} (hs : s ≤ x j) (ht : t ≤ y j)
    (hs' : s ≤ 1) (ht' : t ≤ 1)
    (hx : ∑ l, (x l : ℤ) * u l = 0) (hy : ∑ l, (y l : ℤ) * u l = 0)
    (he : pack i j r x s = pack i j r y t) : s = t ∧ x = y := by
  have hij : i ≠ j := fun e => (ne_of_lt hu) (congrArg u e)
  have hir : i ≠ r := fun e => (ne_of_lt (hu.trans hv)) (congrArg u e)
  have hjr : j ≠ r := fun e => (ne_of_lt hv) (congrArg u e)
  have hh := moment hij hir hjr u x hs hx
  rw [he, moment hij hir hjr u y ht hy] at hh
  have small : 0 < u r - u j := by omega
  have nd : ¬ (u r - u i) ∣ (u r - u j) :=
    fun hd => (by have := Int.le_of_dvd small hd; omega)
  have heq : s = t := by
    rcases Nat.lt_trichotomy s t with h | h | h
    · exfalso
      apply nd
      refine ⟨(x i : ℤ) - y i, ?_⟩
      rw [show s = 0 by omega, show t = 1 by omega] at hh
      simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul] at hh
      linear_combination hh
    · exact h
    · exfalso
      apply nd
      refine ⟨(y i : ℤ) - x i, ?_⟩
      rw [show s = 1 by omega, show t = 0 by omega] at hh
      simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul] at hh
      linear_combination -hh
  subst t
  have hix := Int.eq_of_mul_eq_mul_right (show u r - u i ≠ 0 by omega)
    (add_right_cancel hh)
  refine ⟨rfl, ?_⟩
  have hii : x i = y i := by omega
  funext l
  have a := accounting hij hir hjr x hs l
  have b := accounting hij hir hjr y ht l
  rw [he, hii] at a
  omega

private theorem supported (z : Fin k → ℕ) (hz : ∑ l, z l = h)
    {s : Finset (Fin k)} (hs : ∀ l, z l ≠ 0 → l ∈ s) : z ∈ s.piAntidiag h := by
  refine mem_piAntidiag.mpr ⟨?_, hs⟩
  rw [← hz]
  exact sum_subset (subset_univ s) fun l _ hl =>
    Classical.byContradiction fun hn => hl (hs l hn)

/-- A general bound for any injective family of integral points on a zero slice.
The statement uses only the two linear equations and three ordered heights. -/
theorem three_height_bound (x : Fin L → Fin k → ℕ) (u : Fin k → ℤ)
    (hinj : Function.Injective x)
    (hw : ∀ m, ∑ l, x m l = h) (hz : ∀ m, ∑ l, (x m l : ℤ) * u l = 0)
    (hu : u i < u j) (hv : u j < u r) :
    2 * L ≤ (k - 1 + h - 1).choose h + (k - 2 + h - 1).choose h := by
  classical
  have hij : i ≠ j := fun e => (ne_of_lt hu) (congrArg u e)
  have hir : i ≠ r := fun e => (ne_of_lt (hu.trans hv)) (congrArg u e)
  have hjr : j ≠ r := fun e => (ne_of_lt hv) (congrArg u e)
  let s := (univ : Finset (Fin k)).erase i
  let T := (univ : Finset (Fin L)).filter fun m => 0 < x m j
  let U := (univ : Finset (Fin L)).filter fun m => ¬ 0 < x m j
  let f := fun m => pack i j r (x m) 0
  let g := fun m => pack i j r (x m) 1
  have hf : Function.Injective f := by
    intro m n he
    exact hinj (separate u hu hv (Nat.zero_le _) (Nat.zero_le _)
      (by decide) (by decide) (hz m) (hz n) he).2
  have hg : Set.InjOn g ↑T := by
    intro m hm n hn he
    exact hinj (separate u hu hv (mem_filter.mp hm).2 (mem_filter.mp hn).2
      le_rfl le_rfl (hz m) (hz n) he).2
  have hd : Disjoint (univ.image f) (T.image g) := by
    rw [Finset.disjoint_left]
    intro z hfz hgz
    obtain ⟨m, _, rfl⟩ := mem_image.mp hfz
    obtain ⟨n, hn, he⟩ := mem_image.mp hgz
    have hbad := (separate u hu hv (mem_filter.mp hn).2 (Nat.zero_le _)
      le_rfl (by decide) (hz n) (hz m) he).1
    omega
  have hc : univ.image f ∪ T.image g ⊆ s.piAntidiag h := by
    intro z hmem
    rcases mem_union.mp hmem with hmem | hmem
    · obtain ⟨m, _, rfl⟩ := mem_image.mp hmem
      refine supported _ ((weight hij hir hjr _ (Nat.zero_le _)).trans (hw m)) ?_
      intro l hl
      exact mem_erase.mpr ⟨fun e => hl (by simp [e, pack]), mem_univ _⟩
    · obtain ⟨m, hm, rfl⟩ := mem_image.mp hmem
      refine supported _ ((weight hij hir hjr _ (mem_filter.mp hm).2).trans (hw m)) ?_
      intro l hl
      exact mem_erase.mpr ⟨fun e => hl (by simp [e, pack]), mem_univ _⟩
  have hc' : U.image f ⊆ (s.erase j).piAntidiag h := by
    intro z hmem
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hmem
    have hj0 := Nat.eq_zero_of_not_pos (mem_filter.mp hm).2
    refine supported _ ((weight hij hir hjr _ (Nat.zero_le _)).trans (hw m)) ?_
    intro l hl
    exact mem_erase.mpr ⟨fun e => hl (by simp [e, pack, hij.symm, hj0]),
      mem_erase.mpr ⟨fun e => hl (by simp [e, pack]), mem_univ _⟩⟩
  have hs : s.card = k - 1 := by simp [s]
  have hs' : (s.erase j).card = k - 2 := by
    rw [card_erase_of_mem (show j ∈ s from mem_erase.mpr ⟨hij.symm, mem_univ _⟩), hs]
    omega
  have a := card_le_card hc
  have b := card_le_card hc'
  rw [card_union_of_disjoint hd, card_image_of_injective _ hf, card_image_iff.mpr hg,
    card_univ, Fintype.card_fin, count, hs] at a
  rw [card_image_of_injective _ hf, count, hs'] at b
  have c : T.card + U.card = L := by
    rw [show T.card + U.card = (univ : Finset (Fin L)).card from
      card_filter_add_card_filter_not (fun m => 0 < x m j), card_univ, Fintype.card_fin]
  omega

end Packing

end Nathanson19
