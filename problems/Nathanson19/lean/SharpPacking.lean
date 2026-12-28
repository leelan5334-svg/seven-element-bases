module

public import Compression
public import ThreeLevels

@[expose] public section

/-!
# Counting an affine simplex slice by a third-coordinate quotient

Choose three ordered heights. Two points agreeing away from the three
coordinates have congruent middle coordinates modulo the period determined
by the height differences. Grouping by their middle quotient and absorbing
the remainder in the last coordinate gives an injection into weak compositions.
-/

namespace Nathanson19

open Finset

/-- The number of weak compositions counted by the quotient fibers. -/
def sliceCap (d k h : ℕ) : ℕ :=
  ∑ t ∈ range (h / d + 1), (k - 3 + (h - d * t)).choose (k - 3)

namespace Packing

variable {k h L d : ℕ} {i j r : Fin k} {c : ℤ}

/-- `d` is a lower bound on the positive step in the middle coordinate. -/
def Spaced (d : ℕ) (p q s : ℤ) : Prop :=
  ∀ n : ℤ, 0 < n → n < (d : ℤ) → ¬ (s - p) ∣ n * (s - q)

/-- A non-midpoint excludes both one- and two-step differences. -/
theorem spaced_three {p q s : ℤ} (hp : p < q) (hq : q < s) (hne : 2 * q ≠ p + s) :
    Spaced 3 p q s := by
  intro n hn hlt hd
  have hn' : n = 1 ∨ n = 2 := by omega
  rcases hn' with rfl | rfl
  · rw [one_mul] at hd
    have := Int.le_of_dvd (show 0 < s - q by omega) hd
    omega
  · have h₁ := Int.le_of_dvd (show 0 < 2 * (s - q) by omega) hd
    have h₂ : s - p ∣ (s - p) + (s - p) - 2 * (s - q) :=
      Int.dvd_sub (Int.dvd_add (Int.dvd_refl _) (Int.dvd_refl _)) hd
    have h₃ := Int.le_of_dvd (show 0 < (s - p) + (s - p) - 2 * (s - q) by omega) h₂
    omega

/-- The period read off from two height differences. -/
def period (p q s : ℤ) : ℕ := (s - p).natAbs / Int.gcd (s - p) (s - q)

theorem period_pos {p q s : ℤ} (hps : p < s) : 0 < period p q s := by
  have hn : s - p ≠ 0 := by omega
  apply Nat.div_pos _ (Int.gcd_pos_of_ne_zero_left (s - q) hn)
  rw [Int.gcd_def]
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Nat.gcd_dvd_left _ _)

/-- Bézout's identity gives the full period, with no primality hypothesis. -/
theorem spaced_period {p q s : ℤ} (hps : p < s) : Spaced (period p q s) p q s := by
  intro n hn hlt hd
  let a := s - p
  let b := s - q
  let g := Int.gcd a b
  have ha : 0 < a := by dsimp [a]; omega
  have hg : 0 < (g : ℤ) := by
    have hg' : 0 < g := Int.gcd_pos_of_ne_zero_left b (ne_of_gt ha)
    omega
  have hdiv : a ∣ n * (g : ℤ) := by
    dsimp [g]
    rw [Int.gcd_eq_gcd_ab, mul_add, ← mul_assoc n b]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_left (Int.dvd_refl _)))
      (Int.dvd_mul_of_dvd_left hd)
  have hlo := Int.le_of_dvd (Int.mul_pos hn hg) hdiv
  have hhi : ((period p q s : ℕ) : ℤ) * (g : ℤ) ≤ a := by
    rw [← Nat.cast_mul, ← Int.natAbs_of_nonneg ha.le]
    exact Int.ofNat_le.mpr (Nat.div_mul_le_self a.natAbs g)
  exact (not_lt_of_ge (hhi.trans hlo)) (Int.mul_lt_mul_of_pos_right hlt hg)

/-- Remove the two indicated coordinates and retain the middle remainder
along with the low and high coordinates in one slack coordinate. -/
private def foldTriple (d : ℕ) (i j r : Fin k) (x : Fin k → ℕ) (l : Fin k) : ℕ :=
  if l = i then 0 else if l = j then 0 else
    if l = r then x r + (x i + x j % d) else x l

variable (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)

include hij hir hjr in
private theorem fold_accounting (d : ℕ) (x : Fin k → ℕ) (l : Fin k) :
    x l + (if l = r then x i + x j % d else 0) =
      foldTriple d i j r x l + (if l = i then x i else 0) + (if l = j then x j else 0) := by
  by_cases hi : l = i
  · subst l; simp [foldTriple, hij, hir]
  by_cases hj : l = j
  · subst l; simp [foldTriple, hi, hjr]
  by_cases hr : l = r
  · subst l; simp [foldTriple, hi, hj]
  simp [foldTriple, hi, hj, hr]

include hij hir hjr in
private theorem fold_weight (d : ℕ) (x : Fin k → ℕ) (hw : ∑ l, x l = h) :
    ∑ l, foldTriple d i j r x l = h - d * (x j / d) := by
  have hs := sum_congr (s₁ := univ) rfl fun l _ => fold_accounting hij hir hjr d x l
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, hw] at hs
  have := Nat.mod_add_div (x j) d
  omega

include hij hir hjr in
private theorem fold_moment (d : ℕ) (u : Fin k → ℤ) (x : Fin k → ℕ)
    (hx : ∑ l, (x l : ℤ) * u l = c) :
    ∑ l, (foldTriple d i j r x l : ℤ) * u l =
      c + (x i : ℤ) * (u r - u i) + ((x j % d : ℕ) : ℤ) * u r - (x j : ℤ) * u j := by
  have hs := sum_congr (s₁ := univ) rfl fun l _ =>
    congrArg (fun n : ℕ => (n : ℤ) * u l) (fold_accounting hij hir hjr d x l)
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_zero, add_mul, ite_mul, zero_mul,
    sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, hx] at hs
  linear_combination -hs

private theorem same_fiber (hd : 0 < d) (u : Fin k → ℤ) (hp : u i < u j) (hq : u j < u r)
    (spacing : Spaced d (u i) (u j) (u r)) {x y : Fin k → ℕ}
    (hx : ∑ l, (x l : ℤ) * u l = c) (hy : ∑ l, (y l : ℤ) * u l = c)
    (hf : x j / d = y j / d) (he : foldTriple d i j r x = foldTriple d i j r y) :
    x = y := by
  have hij : i ≠ j := fun e => (ne_of_lt hp) (congrArg u e)
  have hir : i ≠ r := fun e => (ne_of_lt (hp.trans hq)) (congrArg u e)
  have hjr : j ≠ r := fun e => (ne_of_lt hq) (congrArg u e)
  have hm := fold_moment hij hir hjr d u x hx
  rw [he, fold_moment hij hir hjr d u y hy] at hm
  have hr : (x j : ℤ) - y j = ((x j % d : ℕ) : ℤ) - ((y j % d : ℕ) : ℤ) := by
    have ex := Nat.mod_add_div (x j) d
    have ey := Nat.mod_add_div (y j) d
    rw [hf] at ex
    omega
  have hlin : (x i : ℤ) * (u r - u i) + (x j : ℤ) * (u r - u j) =
      (y i : ℤ) * (u r - u i) + (y j : ℤ) * (u r - u j) := by
    linear_combination -hm + hr * u r
  have hj : x j = y j := by
    have hmx := Nat.mod_lt (x j) hd
    have hmy := Nat.mod_lt (y j) hd
    rcases lt_trichotomy (x j) (y j) with h | h | h
    · exfalso
      apply spacing ((y j : ℤ) - x j) (by omega) (by omega)
      refine ⟨(x i : ℤ) - y i, ?_⟩
      linear_combination -hlin
    · exact h
    · exfalso
      apply spacing ((x j : ℤ) - y j) (by omega) (by omega)
      refine ⟨(y i : ℤ) - x i, ?_⟩
      linear_combination hlin
  rw [hj] at hlin
  have hi := Int.ofNat_inj.mp (Int.eq_of_mul_eq_mul_right (show u r - u i ≠ 0 by omega)
    (add_right_cancel hlin))
  funext l
  have a := fold_accounting hij hir hjr d x l
  have b := fold_accounting hij hir hjr d y l
  rw [he, hi, hj] at a
  omega

/-- Exact quotient-fiber bound for any injective family of points in an
affine simplex slice. Neither extremality nor integrality of the original
denominations is required for this counting step. -/
theorem fiber_bound (hk : 3 ≤ k) (hd : 0 < d) (x : Fin L → Fin k → ℕ) (u : Fin k → ℤ)
    (hinj : Function.Injective x) (hw : ∀ m, ∑ l, x m l = h)
    (hz : ∀ m, ∑ l, (x m l : ℤ) * u l = c)
    (hp : u i < u j) (hq : u j < u r) (spacing : Spaced d (u i) (u j) (u r)) :
    L ≤ sliceCap d k h := by
  classical
  have hij : i ≠ j := fun e => (ne_of_lt hp) (congrArg u e)
  have hir : i ≠ r := fun e => (ne_of_lt (hp.trans hq)) (congrArg u e)
  have hjr : j ≠ r := fun e => (ne_of_lt hq) (congrArg u e)
  let s := ((univ : Finset (Fin k)).erase i).erase j
  have hs : s.card = k - 2 := by
    unfold s
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_fin]
    omega
  let f (m : Fin L) := x m j / d
  have hf : Set.MapsTo f ↑(univ : Finset (Fin L)) ↑(range (h / d + 1)) := by
    intro m _
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.div_le_div_right
    rw [← hw m]
    exact single_le_sum (f := x m) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have he := card_eq_sum_card_fiberwise hf
  rw [card_fin] at he
  rw [he, sliceCap]
  apply sum_le_sum
  intro t _
  let g (m : Fin L) := foldTriple d i j r (x m)
  have hmap : Set.MapsTo g ↑(univ.filter fun m => f m = t) ↑(s.piAntidiag (h - d * t)) := by
    intro m hm
    have ht : x m j / d = t := (mem_filter.mp hm).2
    have supp (l : Fin k) (hl : g m l ≠ 0) : l ∈ s := by
      apply mem_erase.mpr
      refine ⟨fun e => hl (by simp [g, foldTriple, e]), mem_erase.mpr ⟨?_, mem_univ _⟩⟩
      exact fun e => hl (by simp [g, foldTriple, e])
    apply mem_piAntidiag.mpr
    refine ⟨?_, supp⟩
    have hsum : ∑ l ∈ s, g m l = ∑ l, g m l :=
      sum_subset (subset_univ s) fun l _ hl =>
        Classical.byContradiction fun hn => hl (supp l hn)
    rw [hsum, ← ht]
    exact fold_weight hij hir hjr d (x m) (hw m)
  have hginj : Set.InjOn g ↑(univ.filter fun m => f m = t) := by
    intro m hm n hn hmn
    have ht : f m = f n := (mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm
    exact hinj (same_fiber hd u hp hq spacing (hz m) (hz n) ht hmn)
  have hcard := card_le_card_of_injOn g hmap hginj
  rw [count, hs, show k - 2 + (h - d * t) - 1 = k - 3 + (h - d * t) by omega,
    ← Nat.choose_symm_add] at hcard
  exact hcard

/-- Version with the height-dependent spacing, for a general affine slice. -/
theorem period_bound (hk : 3 ≤ k) (x : Fin L → Fin k → ℕ) (u : Fin k → ℤ)
    (hinj : Function.Injective x) (hw : ∀ m, ∑ l, x m l = h)
    (hz : ∀ m, ∑ l, (x m l : ℤ) * u l = c)
    (hp : u i < u j) (hq : u j < u r) :
    L ≤ sliceCap (period (u i) (u j) (u r)) k h :=
  fiber_bound hk (period_pos (hp.trans hq)) x u hinj hw hz hp hq
    (spaced_period (hp.trans hq))

end Packing

variable {k h L M : ℕ}

/-- The structural exclusion of two and three equally spaced heights now
forces compression by a factor of at least three. -/
theorem FlatPattern.sharp_bound (P : FlatPattern k h L) (hk : 3 ≤ k) (hh : 0 < h)
    (hl : h ≤ L) : L ≤ sliceCap 3 k h := by
  obtain ⟨i, j, r, h₁, h₂, h₃⟩ := P.non_midpoint hh hl
  have hinj : Function.Injective P.x := by
    intro m n e
    have hm := P.value m
    rw [e, P.value] at hm
    exact Fin.ext (Int.ofNat_inj.mp hm.symm)
  exact Packing.fiber_bound hk (by decide : 0 < 3) P.x P.u hinj P.weight P.flat
    h₁ h₂ (Packing.spaced_three h₁ h₂ h₃)

/-- A general diameter criterion with the quotient-fiber bound. -/
theorem bounded_of_sharp (hk : 3 ≤ k) (hh : 0 < h) {A : Finset ℤ} (ha : A.card ≤ k)
    (hc : Covers A h M) (hm : h ≤ M) (hl : sliceCap 3 k h < M) :
    BoundedDiametersOf k h := by
  by_contra hu
  obtain ⟨L, ⟨P⟩⟩ := exists_flatPattern_of_unbounded hu
  have he := P.lower_bound ha hc
  exact Nat.not_le_of_gt hl (he.trans (P.sharp_bound hk hh (hm.trans he)))


end Nathanson19
