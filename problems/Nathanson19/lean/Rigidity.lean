module

public import Nathanson19
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-!
# Extremal integer bases and common representation patterns

This is a finite-pigeonhole proof of the pattern reduction in Schubr, §2.
No choice of a basis for a vector space, or determinant estimate, is needed.
The arity `k` is arbitrary. The last theorem specializes the reduction to
the seven-element problem, including bases with negative elements.
-/

namespace Nathanson19

open Finset

variable {k h L : ℕ} {A B : Finset ℤ}

theorem sums_mono (hAB : A ⊆ B) (t : ℕ) : sums A t ⊆ sums B t := by
  induction t with
  | zero => simp [sums]
  | succ t ih =>
    intro z hz
    obtain ⟨y, hy, a, ha, e⟩ := mem_sums_succ.mp hz
    exact mem_sums_succ.mpr ⟨y, ih hy, a, hAB ha, e⟩

theorem Covers.of_subset (c : Covers A h L) (hAB : A ⊆ B) : Covers B h L :=
  fun m hm => sums_mono hAB h (c m hm)

theorem Covers.restrict {M : ℕ} (c : Covers A h L) (hle : M ≤ L) : Covers A h M :=
  fun m hm => c m (lt_of_lt_of_le hm hle)

theorem Covers.extend (c : Covers A h L) (hl : (L : ℤ) ∈ sums A h) :
    Covers A h (L + 1) := by
  intro m hm
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | hlt
  · exact hl
  · exact c m hlt

theorem mem_sums_repeat {a : ℤ} (ha : a ∈ A) (t : ℕ) : (t : ℤ) * a ∈ sums A t := by
  induction t with
  | zero => simp [sums]
  | succ t ih =>
    exact mem_sums_succ.mpr ⟨_, ih, a, ha, by simp [add_mul]⟩

theorem mem_sums_add {s t : ℕ} {y z : ℤ} (hy : y ∈ sums A s) (hz : z ∈ sums A t) :
    y + z ∈ sums A (s + t) := by
  induction t generalizing z with
  | zero =>
    have he : z = 0 := by simpa [sums] using hz
    simpa [he] using hy
  | succ t ih =>
    obtain ⟨u, hu, a, ha, rfl⟩ := mem_sums_succ.mp hz
    exact mem_sums_succ.mpr ⟨_, ih hu, a, ha, add_assoc _ _ _⟩

/-- Counts at each index give an exact-length sum, also for repeated values of `a`. -/
theorem mem_sums_of_counts (a : Fin k → ℤ) (x : Fin k → ℕ) (hw : ∑ i, x i = h) :
    ∑ i, (x i : ℤ) * a i ∈ sums (univ.image a) h := by
  have aux (s : Finset (Fin k)) :
      ∑ i ∈ s, (x i : ℤ) * a i ∈ sums (univ.image a) (∑ i ∈ s, x i) := by
    induction s using Finset.induction_on with
    | empty => simp [sums]
    | @insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi]
      exact mem_sums_add (mem_sums_repeat (mem_image_of_mem a (mem_univ i)) _) ih
  rw [← hw]
  exact aux univ

theorem counts_of_mem_sums (a : Fin k → ℤ) {z : ℤ} (hz : z ∈ sums (univ.image a) h) :
    ∃ x : Fin k → ℕ, (∑ i, x i) = h ∧ (∑ i, (x i : ℤ) * a i) = z := by
  induction h generalizing z with
  | zero =>
    have he : z = 0 := by simpa [sums] using hz
    exact ⟨fun _ => 0, by simp, by simp [he]⟩
  | succ h ih =>
    obtain ⟨y, hy, b, hb, rfl⟩ := mem_sums_succ.mp hz
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    obtain ⟨x, hx, hv⟩ := ih hy
    refine ⟨fun i => x i + if j = i then 1 else 0, ?_, ?_⟩
    · simp [sum_add_distrib, hx]
    · simp [Nat.cast_add, add_mul, ite_mul, sum_add_distrib, hv]

/-- The integer extremal predicate with arbitrary cardinality. -/
def ExtremalOf (k h : ℕ) (A : Finset ℤ) : Prop :=
  A.card = k ∧ ∃ L : ℕ, 0 < L ∧ Covers A h L ∧
    ∀ B : Finset ℤ, B.card = k → ¬ Covers B h (L + 1)

/-- The diameter question with arbitrary cardinality. -/
def BoundedDiametersOf (k h : ℕ) : Prop :=
  ∃ D : ℕ, ∀ A : Finset ℤ, ExtremalOf k h A →
    ∀ x ∈ A, ∀ y ∈ A, x - y ≤ (D : ℤ)

/-- A common representation pattern and a nonzero integral direction preserving it. -/
structure FlatPattern (k h L : ℕ) where
  a : Fin k → ℤ
  u : Fin k → ℤ
  x : Fin L → Fin k → ℕ
  pos : 0 < L
  weight (m : Fin L) : ∑ i, x m i = h
  value (m : Fin L) : ∑ i, (x m i : ℤ) * a i = (m.val : ℤ)
  flat (m : Fin L) : ∑ i, (x m i : ℤ) * u i = 0
  nonzero : ∃ i, u i ≠ 0
  maximal : ∀ B : Finset ℤ, B.card = k → ¬ Covers B h (L + 1)

namespace FlatPattern

variable (P : FlatPattern k h L)

include P in
/-- Every set with at most `k` elements is subject to the same upper bound. -/
theorem lower_bound {B : Finset ℤ} {M : ℕ} (hb : B.card ≤ k) (hc : Covers B h M) :
    M ≤ L := by
  by_contra hnot
  obtain ⟨C, hBC, hC⟩ := Infinite.exists_superset_card_eq B k hb
  exact P.maximal C hC ((hc.of_subset hBC).restrict (by omega))

theorem solution_covers (b : Fin k → ℤ)
    (hb : ∀ m, ∑ i, (P.x m i : ℤ) * b i = (m.val : ℤ)) :
    Covers (univ.image b) h L := by
  intro m hm
  let n : Fin L := ⟨m, hm⟩
  have hx := mem_sums_of_counts b (P.x n) (P.weight n)
  rw [hb n] at hx
  exact hx

/-- No integral solution of the same pattern can represent the next missing integer. -/
theorem no_extension (b : Fin k → ℤ)
    (hb : ∀ m, ∑ i, (P.x m i : ℤ) * b i = (m.val : ℤ))
    (y : Fin k → ℕ) (hy : ∑ i, y i = h) :
    ∑ i, (y i : ℤ) * b i ≠ (L : ℤ) := by
  intro he
  have hx := mem_sums_of_counts b y hy
  rw [he] at hx
  have hc := (P.solution_covers b hb).extend hx
  exact Nat.not_succ_le_self L (P.lower_bound (by simpa using
    (card_image_le (s := (univ : Finset (Fin k))) (f := b))) hc)

/-- A collision frees an element that can be used to represent `L`. -/
theorem solution_injective (hh : 0 < h) (b : Fin k → ℤ)
    (hb : ∀ m, ∑ i, (P.x m i : ℤ) * b i = (m.val : ℤ)) :
    Function.Injective b := by
  classical
  by_contra hnot
  have ht : (univ.image b).card < k := by
    have hne : (univ.image b).card ≠ (univ : Finset (Fin k)).card := by
      rw [Ne, card_image_iff, coe_univ, Set.injOn_univ]
      exact hnot
    simpa using lt_of_le_of_ne card_image_le hne
  obtain ⟨i, _⟩ := P.nonzero
  let c := (L : ℤ) - ((h - 1 : ℕ) : ℤ) * b i
  let B := insert c (univ.image b)
  have hcard : B.card ≤ k := (card_insert_le _ _).trans ht
  have hc := (P.solution_covers b hb).of_subset (subset_insert c _)
  have hval : (L : ℤ) ∈ sums B h := by
    have hi : b i ∈ B := mem_insert_of_mem (mem_image_of_mem b (mem_univ i))
    have hstep : (L : ℤ) ∈ sums B (h - 1 + 1) :=
      mem_sums_succ.mpr ⟨_, mem_sums_repeat hi _, c, mem_insert_self _ _,
        by dsimp [c]; omega⟩
    rwa [Nat.sub_add_cancel hh] at hstep
  exact Nat.not_succ_le_self L (P.lower_bound hcard (hc.extend hval))

/-- An unused coordinate could be changed freely to create a collision. -/
theorem used (hh : 0 < h) (i : Fin k) : ∃ m, 0 < P.x m i := by
  classical
  by_contra hu
  have hz (m : Fin L) : P.x m i = 0 := Nat.eq_zero_of_not_pos (fun hp => hu ⟨m, hp⟩)
  let n : Fin L := ⟨0, P.pos⟩
  have hj : ∃ j, P.x n j ≠ 0 := by
    by_contra he
    have he' : ∑ j, P.x n j = 0 := sum_eq_zero fun j _ => by
      by_contra hne
      exact he ⟨j, hne⟩
    rw [P.weight] at he'
    omega
  obtain ⟨j, hj⟩ := hj
  have hji : j ≠ i := fun e => hj (e ▸ hz n)
  let b : Fin k → ℤ := fun t => if t = i then P.a j else P.a t
  have hb (m : Fin L) : ∑ t, (P.x m t : ℤ) * b t = (m.val : ℤ) := by
    rw [← P.value m]
    apply sum_congr rfl
    intro t _
    by_cases hti : t = i
    · simp [hti, hz]
    · simp [b, hti]
  exact hji (P.solution_injective hh b hb (by simp [b]))

/-- In particular, zero is strictly between the minimum and maximum heights. -/
theorem mixed (hh : 0 < h) : (∃ i, P.u i < 0) ∧ (∃ j, 0 < P.u j) := by
  obtain ⟨i, hi⟩ := P.nonzero
  obtain ⟨m, hm⟩ := P.used hh i
  have hn : (P.x m i : ℤ) * P.u i ≠ 0 := by
    rw [Ne, Int.mul_eq_zero, Int.ofNat_eq_zero]
    exact not_or_intro (Nat.ne_of_gt hm) hi
  constructor
  · by_contra hneg
    have hpos (j : Fin k) : 0 ≤ P.u j := le_of_not_gt fun hj => hneg ⟨j, hj⟩
    exact hn ((sum_eq_zero_iff_of_nonneg (fun j _ =>
      Int.mul_nonneg (Int.natCast_nonneg _) (hpos j))).mp (P.flat m) i (mem_univ i))
  · by_contra hpos
    have hneg (j : Fin k) : P.u j ≤ 0 := le_of_not_gt fun hj => hpos ⟨j, hj⟩
    exact hn ((sum_eq_zero_iff_of_nonpos (fun j _ =>
      Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (hneg j))).mp
        (P.flat m) i (mem_univ i))

end FlatPattern

/-- A finite collection of bases would have a common bound on every difference. -/
private theorem infinite_extremals (hu : ¬ BoundedDiametersOf k h) :
    Infinite {A : Finset ℤ // ExtremalOf k h A} := by
  classical
  constructor
  intro hf
  let S := {A : Finset ℤ // ExtremalOf k h A}
  let _ : Fintype S := Fintype.ofFinite S
  let d (A : Finset ℤ) (x : ℤ) := A.sup fun y => (x - y).toNat
  let D (A : S) := A.val.sup (d A.val)
  apply hu
  refine ⟨univ.sup D, ?_⟩
  intro A hA x hx y hy
  have hy' : (x - y).toNat ≤ d A x := le_sup (f := fun y => (x - y).toNat) hy
  have hx' : d A x ≤ D ⟨A, hA⟩ := le_sup (f := d A) hx
  have hb : (x - y).toNat ≤ univ.sup D :=
    hy'.trans (hx'.trans (le_sup (f := D) (mem_univ (⟨A, hA⟩ : S))))
  omega

/-- Enumerating a finite set needs no ordering convention. -/
private theorem exists_enumeration (ha : A.card = k) :
    ∃ a : Fin k → ℤ, univ.image a = A := by
  let e := (Finset.equivFinOfCardEq ha).symm
  refine ⟨fun i => (e i).val, ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact (e i).property
  · intro hz
    exact mem_image.mpr ⟨e.symm ⟨z, hz⟩, mem_univ _, by simp⟩

/-- Encoding the counts in `Fin (h+1)` makes the pigeonholes manifestly finite. -/
private theorem exists_encoded_counts (a : Fin k → ℤ) {z : ℤ}
    (hz : z ∈ sums (univ.image a) h) :
    ∃ x : Fin k → Fin (h + 1), (∑ i, (x i).val) = h ∧
      (∑ i, ((x i).val : ℤ) * a i) = z := by
  obtain ⟨x, hw, hv⟩ := counts_of_mem_sums a hz
  have hx (i : Fin k) : x i < h + 1 := by
    apply Nat.lt_succ_of_le
    rw [← hw]
    exact single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact ⟨fun i => ⟨x i, hx i⟩, hw, hv⟩

/-- Two different extremal bases have identical count vectors for every covered
integer. Subtracting the two lists of denominations gives an integral direction. -/
theorem exists_flatPattern_of_unbounded (hu : ¬ BoundedDiametersOf k h) :
    ∃ L : ℕ, Nonempty (FlatPattern k h L) := by
  classical
  let S := {A : Finset ℤ // ExtremalOf k h A}
  let _ : Infinite S := infinite_extremals hu
  obtain ⟨A₀⟩ := Infinite.nonempty S
  obtain ⟨L, hp, hc, hm⟩ := A₀.property.2
  have cov (A : S) : Covers A.val h L := by
    obtain ⟨M, _, hM, hmax⟩ := A.property.2
    apply hM.restrict
    by_contra hlt
    exact hmax A₀.val A₀.property.1 (hc.restrict (by omega))
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice (fun A : S => exists_enumeration A.property.1)
  have rep (A : S) (m : Fin L) : (m.val : ℤ) ∈ sums (univ.image (a A)) h := by
    rw [ha A]
    exact cov A m.val m.isLt
  obtain ⟨p, hpatt⟩ := Classical.axiomOfChoice (fun A : S =>
    Classical.axiomOfChoice (fun m : Fin L => exists_encoded_counts (a A) (rep A m)))
  obtain ⟨A, B, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite p
  refine ⟨L, ⟨{
    a := a A
    u := fun i => a A i - a B i
    x := fun m i => (p A m i).val
    pos := hp
    weight := fun m => (hpatt A m).1
    value := fun m => (hpatt A m).2
    flat := ?_
    nonzero := ?_
    maximal := hm
  }⟩⟩
  · intro m
    simp only [mul_sub, sum_sub_distrib, (hpatt A m).2]
    rw [heq, (hpatt B m).2, sub_self]
  · by_contra hn
    have hfun : a A = a B := by
      funext i
      exact sub_eq_zero.mp (Classical.byContradiction fun hh => hn ⟨i, hh⟩)
    apply hne
    apply Subtype.ext
    exact (ha A).symm.trans ((congrArg (fun f => univ.image f) hfun).trans (ha B))

/-- Specialization to the original seven-element definitions. -/
theorem exists_flatPattern (_hh : 0 < h) (hu : ¬ BoundedDiameters h) :
    ∃ L : ℕ, Nonempty (FlatPattern 7 h L) :=
  exists_flatPattern_of_unbounded (k := 7) (h := h) hu


end Nathanson19
