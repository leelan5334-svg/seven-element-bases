module

public import Rigidity
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A residue obstruction to flat extremal patterns

A full sumset of at least `|G|` nonempty summands in a finite abelian group
has a redundant summand. In the two-block form used here one may exchange
a summand between the two blocks without losing full coverage.

Applied modulo the order `h`, this precludes *any* fixed total multiplicity
on a nonempty proper subset of the indices in an extremal representation
pattern. In particular the heights of a flat pattern have at least three values.
-/

namespace Nathanson19

open Finset
open scoped Pointwise

section FiniteGroup

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Once a sumset stops growing, it is a translate, and this persists
after adding any further summands. -/
private theorem stable_addition {A B : Finset G} (C : Finset G) (hb : B.Nonempty)
    (hc : (A + B).card ≤ A.card) : (A + B + C).card = (A + C).card := by
  obtain ⟨b, h⟩ := hb
  have he : A + {b} = A + B :=
    eq_of_subset_of_card_le (add_subset_add_left (singleton_subset_iff.mpr h))
      (by rwa [card_add_singleton])
  rw [← he, add_right_comm, card_add_singleton]

/-- Either every step grows or the last summand is redundant even in the
presence of the extra summands `C`. -/
private theorem growth_or_redundancy (A B C : Finset G) (hb : B.Nonempty) (n : ℕ) :
    A.card + n ≤ (A + n • B).card ∨
      ∃ r : ℕ, n = r + 1 ∧ (A + n • B + C).card = (A + r • B + C).card := by
  induction n generalizing C with
  | zero => simp
  | succ n ih =>
    rcases ih (B + C) with hg | ⟨r, hr, he⟩
    · rw [succ_nsmul, ← add_assoc A (n • B) B]
      by_cases hc : (A + n • B + B).card ≤ (A + n • B).card
      · exact Or.inr ⟨n, rfl, stable_addition C hb hc⟩
      · exact Or.inl (by omega)
    · subst n
      right
      refine ⟨r + 1, rfl, ?_⟩
      rw [succ_nsmul B (r + 1), succ_nsmul B r]
      simpa only [succ_nsmul, add_assoc] using he

variable [Fintype G]

private theorem full_addition {A B : Finset G} (ha : A.card = Fintype.card G)
    (hb : B.Nonempty) : A + B = univ := by
  obtain ⟨b, h⟩ := hb
  apply eq_univ_of_card
  apply Nat.le_antisymm (card_le_univ _)
  have he : (A + {b}).card ≤ (A + B).card :=
    card_le_card (add_subset_add_left (singleton_subset_iff.mpr h))
  rwa [card_add_singleton, ha] at he

/-- If a full sumset of two types of summands uses at least `|G|` terms,
a term of one type can be exchanged for one of the other type. -/
theorem full_sum_swap {A B : Finset G} {n m : ℕ} (ha : A.Nonempty) (hb : B.Nonempty)
    (large : Fintype.card G ≤ n + m) (full : n • A + m • B = univ) :
    (∃ r : ℕ, n = r + 1 ∧ r • A + (m + 1) • B = univ) ∨
    (∃ s : ℕ, m = s + 1 ∧ s • B + (n + 1) • A = univ) := by
  have h₁ := growth_or_redundancy 0 A (m • B) ha n
  have h₂ := growth_or_redundancy (n • A) B 0 hb m
  simp only [zero_add, card_zero] at h₁
  simp only [add_zero] at h₂
  rcases h₁ with hg | ⟨r, hr, he⟩
  · rcases h₂ with hg' | ⟨s, hs, he⟩
    · rw [full, card_univ] at hg'
      omega
    · right
      refine ⟨s, hs, ?_⟩
      rw [succ_nsmul, ← add_assoc, add_comm (s • B)]
      apply full_addition _ ha
      rw [← he, full, card_univ]
  · left
    refine ⟨r, hr, ?_⟩
    rw [succ_nsmul, ← add_assoc]
    apply full_addition _ hb
    rw [← he, full, card_univ]

end FiniteGroup

section Residues

variable {k h L : ℕ}

private def residues (h : ℕ) (a : Fin k → ℤ) (I : Finset (Fin k)) : Finset (ZMod h) :=
  I.image fun i => (a i : ZMod h)

/-- Project a block of multiplicities to a sumset in the residue group. -/
private theorem counts_residues (h : ℕ) (a : Fin k → ℤ) (I : Finset (Fin k))
    (x : Fin k → ℕ) :
    ((∑ i ∈ I, (x i : ℤ) * a i : ℤ) : ZMod h) ∈ (∑ i ∈ I, x i) • residues h a I := by
  have aux (s : Finset (Fin k)) (hs : s ⊆ I) :
      ((∑ i ∈ s, (x i : ℤ) * a i : ℤ) : ZMod h) ∈ (∑ i ∈ s, x i) • residues h a I := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      obtain ⟨hi', hs'⟩ := insert_subset_iff.mp hs
      rw [sum_insert hi, sum_insert hi, Int.cast_add, add_nsmul]
      apply add_mem_add _ (ih hs')
      have ha : (a i : ZMod h) ∈ residues h a I := mem_image_of_mem _ hi'
      simpa only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast] using
        (nsmul_mem_nsmul (n := x i) ha)
  exact aux I (Subset.refl I)

/-- Lift a modular sum to an integer sum. If every denomination in the block
is translated by the same amount, the lifted sum translates predictably. -/
private theorem lift_residues {a : Fin k → ℤ} {I : Finset (Fin k)} {n : ℕ} {z : ZMod h}
    (hz : z ∈ n • residues h a I) :
    ∃ t : ℤ, (t : ZMod h) = z ∧ ∀ (b : Fin k → ℤ) (c : ℤ),
      (∀ i ∈ I, b i = a i + c) → t + (n : ℤ) * c ∈ sums (univ.image b) n := by
  induction n generalizing z with
  | zero =>
    have he : z = 0 := by simpa using hz
    exact ⟨0, by simp [he], fun _ _ _ => by simp [sums]⟩
  | succ n ih =>
    rw [succ_nsmul] at hz
    obtain ⟨w, hw, v, hv, rfl⟩ := mem_add.mp hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    obtain ⟨t, ht, hl⟩ := ih hw
    refine ⟨t + a i, by rw [Int.cast_add, ht], ?_⟩
    intro b c hb
    refine mem_sums_succ.mpr
      ⟨_, hl b c hb, b i, mem_image_of_mem b (mem_univ i), ?_⟩
    rw [hb i hi, Nat.cast_succ]
    ring

private theorem sum_shift {a b : Fin k → ℤ} {I : Finset (Fin k)} {c : ℤ}
    (x : Fin k → ℕ) (hb : ∀ i ∈ I, b i = a i + c) :
    ∑ i ∈ I, (x i : ℤ) * b i =
      (∑ i ∈ I, (x i : ℤ) * a i) + ((∑ i ∈ I, x i : ℕ) : ℤ) * c := by
  rw [Nat.cast_sum, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [hb i hi, mul_add]

namespace FlatPattern

variable (P : FlatPattern k h L) {n m : ℕ} {I : Finset (Fin k)}

/-- A constant block count and its complement cover all residues. -/
private theorem full_residues [NeZero h] (hl : h ≤ L)
    (hi : ∀ l, ∑ i ∈ I, P.x l i = n) (hj : ∀ l, ∑ i ∈ Iᶜ, P.x l i = m) :
    n • residues h P.a I + m • residues h P.a Iᶜ = univ := by
  apply eq_univ_of_forall
  intro z
  let l : Fin L := ⟨z.val, lt_of_lt_of_le z.val_lt hl⟩
  have hz := add_mem_add (counts_residues h P.a I (P.x l))
    (counts_residues h P.a Iᶜ (P.x l))
  rw [hi l, hj l, ← Int.cast_add, sum_add_sum_compl, P.value, Int.cast_natCast] at hz
  change (z.val : ZMod h) ∈ _ at hz
  rwa [ZMod.natCast_zmod_val] at hz

/-- A swap changes the weight of a block translation from zero to `-h`.
Choosing the translation then realizes the next missing integer exactly. -/
private theorem no_swapped_cover [NeZero h] {r s : ℕ} (hw : r + 1 + s = h)
    (hi : ∀ l, ∑ i ∈ I, P.x l i = r + 1) (hj : ∀ l, ∑ i ∈ Iᶜ, P.x l i = s)
    (full : r • residues h P.a I + (s + 1) • residues h P.a Iᶜ = univ) : False := by
  have hz : ((L : ℤ) : ZMod h) ∈ r • residues h P.a I + (s + 1) • residues h P.a Iᶜ := by
    rw [full]
    exact mem_univ _
  obtain ⟨y, hy, z, hz, he⟩ := mem_add.mp hz
  obtain ⟨u, hu, lu⟩ := lift_residues hy
  obtain ⟨v, hv, lv⟩ := lift_residues hz
  have hd : (h : ℤ) ∣ u + v - (L : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_add, hu, hv, he]
  obtain ⟨N, hN⟩ := hd
  let p := (s : ℤ) * N
  let q := -((r : ℤ) + 1) * N
  let b := fun i => if i ∈ I then P.a i + p else P.a i + q
  have hp (i) (hI : i ∈ I) : b i = P.a i + p := by simp [b, hI]
  have hq (i) (hI : i ∈ Iᶜ) : b i = P.a i + q := by simp [b, mem_compl.mp hI]
  have hb (l : Fin L) : ∑ i, (P.x l i : ℤ) * b i = (l.val : ℤ) := by
    rw [← sum_add_sum_compl I, sum_shift (P.x l) hp, sum_shift (P.x l) hq,
      hi l, hj l, ← P.value l, ← sum_add_sum_compl I (fun i => (P.x l i : ℤ) * P.a i)]
    dsimp [p, q]
    ring
  have hval := mem_sums_add (lu b p hp) (lv b q hq)
  have heq : u + (r : ℤ) * p + (v + ((s + 1 : ℕ) : ℤ) * q) = (L : ℤ) := by
    calc
      _ = u + v - (h : ℤ) * N := by
        rw [← hw]
        dsimp [p, q]
        ring
      _ = _ := by omega
  rw [show r + (s + 1) = h by omega, heq] at hval
  have hc := (P.solution_covers b hb).extend hval
  exact Nat.not_succ_le_self L (P.lower_bound (by simpa using
    (card_image_le (s := (univ : Finset (Fin k))) (f := b))) hc)

/-- No nonempty proper block can have a fixed total multiplicity across
all the selected representations. The proof does not use the direction `P.u`. -/
theorem no_constant_block (hh : 0 < h) (hl : h ≤ L) (I : Finset (Fin k))
    (hi : I.Nonempty) (hj : Iᶜ.Nonempty) (n : ℕ) :
    ¬ ∀ l, ∑ i ∈ I, P.x l i = n := by
  intro hc
  let _ : NeZero h := ⟨Nat.ne_of_gt hh⟩
  let m := ∑ i ∈ Iᶜ, P.x ⟨0, P.pos⟩ i
  have hs (l : Fin L) : n + ∑ i ∈ Iᶜ, P.x l i = h := by
    rw [← hc l, sum_add_sum_compl, P.weight]
  have hnm : n + m = h := hs ⟨0, P.pos⟩
  have hd (l : Fin L) : ∑ i ∈ Iᶜ, P.x l i = m := Nat.add_left_cancel ((hs l).trans hnm.symm)
  have large : Fintype.card (ZMod h) ≤ n + m := by rw [ZMod.card, hnm]
  have ha : (residues h P.a I).Nonempty := image_nonempty.mpr hi
  have hb : (residues h P.a Iᶜ).Nonempty := image_nonempty.mpr hj
  rcases full_sum_swap ha hb large (P.full_residues hl hc hd) with ⟨r, hr, he⟩ | ⟨s, hs', he⟩
  · rw [hr] at hc
    exact P.no_swapped_cover (by omega) hc hd he
  · have hd' (l : Fin L) : ∑ i ∈ Iᶜ, P.x l i = s + 1 := (hd l).trans hs'
    have hc' (l : Fin L) : ∑ i ∈ Iᶜᶜ, P.x l i = n := by simpa using hc l
    apply P.no_swapped_cover (by omega) hd' hc'
    simpa using he

/-- The heights in a flat extremal pattern assume at least three distinct values. -/
theorem three_levels (hh : 0 < h) (hl : h ≤ L) :
    ∃ i j r, P.u i < P.u j ∧ P.u j < P.u r := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := P.mixed hh
  have hij : P.u i < P.u j := lt_trans hi hj
  by_contra hnot
  have dichotomy (t : Fin k) : P.u t = P.u i ∨ P.u t = P.u j := by
    rcases lt_trichotomy (P.u t) (P.u i) with ht | ht | ht
    · exact False.elim (hnot ⟨t, i, j, ht, hij⟩)
    · exact Or.inl ht
    · rcases lt_trichotomy (P.u t) (P.u j) with ht' | ht' | ht'
      · exact False.elim (hnot ⟨i, t, j, ht, ht'⟩)
      · exact Or.inr ht'
      · exact False.elim (hnot ⟨i, j, t, hij, ht'⟩)
  let I := univ.filter fun t => P.u t = P.u i
  have hI : I.Nonempty := ⟨i, by simp [I]⟩
  have hJ : Iᶜ.Nonempty := ⟨j, by simp [I, ne_of_gt hij]⟩
  have eqn (l : Fin L) :
      ((∑ t ∈ I, P.x l t : ℕ) : ℤ) * (P.u i - P.u j) = 0 - (h : ℤ) * P.u j := by
    calc
      _ = ∑ t, (P.x l t : ℤ) * (P.u t - P.u j) := by
        rw [Nat.cast_sum, sum_mul]
        unfold I
        rw [sum_filter]
        apply sum_congr rfl
        intro t _
        rcases dichotomy t with hti | htj
        · simp [hti]
        · simp [htj, ne_of_gt hij]
      _ = _ := by
        simp only [mul_sub, sum_sub_distrib, P.flat]
        rw [← sum_mul, ← Nat.cast_sum, P.weight]
  let l₀ : Fin L := ⟨0, P.pos⟩
  apply P.no_constant_block hh hl I hI hJ (∑ t ∈ I, P.x l₀ t)
  intro l
  exact Int.ofNat_inj.mp (Int.eq_of_mul_eq_mul_right (sub_ne_zero.mpr (ne_of_lt hij))
    ((eqn l).trans (eqn l₀).symm))

end FlatPattern
end Residues


end Nathanson19
