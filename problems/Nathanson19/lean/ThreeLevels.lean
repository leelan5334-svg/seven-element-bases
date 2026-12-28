module

public import TwoLevels

@[expose] public section

/-!
# Arithmetic progressions of three heights

The key finite-group step counts the growth of a sumset in which a summand
of weight two contains a fixed translate of one of weight one. We then
apply the resulting exchange to the residues of an extremal pattern.
-/

namespace Nathanson19

open Finset
open scoped Pointwise

section FiniteGroup

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Suppose that adding `D` to any partial sumset grows it by at least `q`.
Adding a superset `V` of a translate of `D` either grows it by one more unit
per step, or one `V` can be replaced by `D` without changing the cardinality
of the final sumset, even after adding `Z`. -/
theorem growth_or_replace (X V D Y Z : Finset G) (n q : ℕ)
    (hv : ∃ v : G, D + {v} ⊆ V)
    (hg : ∀ T U : Finset G, T + U = X + n • V + Y → T.card + q ≤ (T + D).card) :
    X.card + n * (q + 1) ≤ (X + n • V).card ∨
      ∃ r : ℕ, n = r + 1 ∧
        (X + n • V + Y + Z).card = (X + r • V + D + Y + Z).card := by
  by_cases hd : ∃ i < n, (X + i • V + V).card ≤ (X + i • V).card + q
  · right
    obtain ⟨i, hi, hc⟩ := hd
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    have hn : n = i + 1 + j := hj
    obtain ⟨v, hv⟩ := hv
    let T := X + i • V
    have ht : T.card + q ≤ (T + D).card := by
      apply hg T (V + j • V + Y)
      rw [hn, add_nsmul, succ_nsmul]
      dsimp [T]
      ac_rfl
    have he : T + D + {v} = T + V := by
      apply eq_of_subset_of_card_le
      · rw [add_assoc]
        exact add_subset_add_left hv
      · rw [card_add_singleton]
        exact hc.trans ht
    refine ⟨i + j, by omega, ?_⟩
    have h₁ : X + n • V + Y + Z = T + V + (j • V + Y + Z) := by
      rw [hn, add_nsmul, succ_nsmul]
      dsimp [T]
      ac_rfl
    have h₂ : X + (i + j) • V + D + Y + Z = T + D + (j • V + Y + Z) := by
      rw [add_nsmul]
      dsimp [T]
      ac_rfl
    rw [h₁, h₂, ← he, add_right_comm (T + D) ({v} : Finset G) (j • V + Y + Z), card_add_singleton]
  · left
    have gain (i : ℕ) (hi : i ≤ n) : X.card + i * (q + 1) ≤ (X + i • V).card := by
      induction i with
      | zero => simp
      | succ i ih =>
        have prev := ih (Nat.le_of_succ_le hi)
        have step : (X + i • V).card + q < (X + i • V + V).card :=
          lt_of_not_ge fun he => hd ⟨i, hi, he⟩
        rw [Nat.succ_mul, succ_nsmul, ← add_assoc X]
        omega
    exact gain n le_rfl

variable [Fintype G]

private theorem add_full_of_size {A B : Finset G} (ha : A.card = Fintype.card G)
    (hb : B.Nonempty) : A + B = univ := by
  obtain ⟨b, hb⟩ := hb
  rw [eq_univ_of_card A ha]
  exact eq_univ_of_forall fun z => mem_add.mpr ⟨z - b, mem_univ _, b, hb, sub_add_cancel _ _⟩

private theorem critical_growth {S A : Finset G} (ha : A.Nonempty)
    (hfull : S + A = univ) (hsmall : S.card < Fintype.card G)
    (T U : Finset G) (he : T + U = S) : T.card + 1 ≤ (T + A).card := by
  obtain ⟨a, ha⟩ := ha
  by_contra hnot
  have ht : T + {a} = T + A :=
    eq_of_subset_of_card_le (add_subset_add_left (singleton_subset_iff.mpr ha))
      (by rw [card_add_singleton]; omega)
  have hc : (S + A).card = S.card := by
    rw [← he, add_right_comm T U A, ← ht, add_right_comm T {a} U, card_add_singleton]
  rw [hfull, card_univ] at hc
  omega

/-- Three possible exchanges. The last two lower the order of a weight-two
or weight-one block. No restriction on the number of weight-one blocks is
needed. The group need not be cyclic. -/
theorem ternary_exchange {A B V : Finset G} {a b d : ℕ}
    (ha : A.Nonempty) (hb : B.Nonempty) (hv : ∃ v : G, A + {v} ⊆ V)
    (large : Fintype.card G ≤ a + 1 + b + 2 * d)
    (full : (a + 1) • A + b • B + d • V = univ) :
    a • A + (b + 1) • B + d • V = univ ∨
    (∃ r : ℕ, b = r + 1 ∧ (a + 2) • A + r • B + d • V = univ) ∨
    (∃ r : ℕ, d = r + 1 ∧ (a + 2) • A + (b + 1) • B + r • V = univ) := by
  let S := a • A + b • B + d • V
  have hfull : S + A = univ := by
    rw [← full, succ_nsmul]
    dsimp [S]
    ac_rfl
  have htop (hsize : S.card = Fintype.card G) : a • A + (b + 1) • B + d • V = univ := by
    rw [← add_full_of_size hsize hb, succ_nsmul]
    dsimp [S]
    rw [← add_assoc (a • A) (b • B) B, add_right_comm _ B (d • V)]
  by_cases hsmall : S.card < Fintype.card G
  case neg => exact Or.inl (htop (Nat.le_antisymm (card_le_univ _) (le_of_not_gt hsmall)))
  have hzero (U : Finset G) (hu : U.Nonempty) : ∃ v : G, (0 : Finset G) + {v} ⊆ U := by
    obtain ⟨v, hv⟩ := hu
    exact ⟨v, by rw [zero_add]; exact singleton_subset_iff.mpr hv⟩
  have h₁ := growth_or_replace 0 A 0 (b • B + d • V) A a 0 (hzero A ha)
    (fun _ _ _ => by simp)
  have h₂ := growth_or_replace (a • A) B 0 (d • V) A b 0 (hzero B hb)
    (fun _ _ _ => by simp)
  have h₃ := growth_or_replace (a • A + b • B) V A 0 A d 1 hv
    (fun T U he => critical_growth ha hfull hsmall T U (by simpa [S] using he))
  simp only [zero_add, add_zero, card_zero, Nat.mul_one] at h₁ h₂ h₃
  rcases h₁ with hg₁ | ⟨r, hr, he⟩
  case inr =>
    have hs : r • A + (b • B + d • V) + A = S := by
      dsimp [S]
      rw [hr, succ_nsmul, add_right_comm (r • A) (b • B + d • V) A, ← add_assoc]
    rw [hs, ← add_assoc (a • A) (b • B), hfull, card_univ] at he
    exact Or.inl (htop he.symm)
  rcases h₂ with hg₂ | ⟨r, hr, he⟩
  case inr =>
    right
    left
    refine ⟨r, hr, ?_⟩
    rw [hfull, card_univ] at he
    rw [← add_full_of_size he.symm ha, show a + 2 = a + 1 + 1 by omega,
      succ_nsmul, succ_nsmul]
    ac_rfl
  rcases h₃ with hg₃ | ⟨r, hr, he⟩
  case inr =>
    right
    right
    refine ⟨r, hr, ?_⟩
    rw [hfull, card_univ] at he
    rw [← add_full_of_size he.symm hb, show a + 2 = a + 1 + 1 by omega,
      succ_nsmul, succ_nsmul, succ_nsmul]
    ac_rfl
  dsimp [S] at hsmall
  omega

end FiniteGroup

section LabelSums

variable {k h L : ℕ}

/-- Each residue in `S` is attained with exactly `n` terms and label sum `c`. -/
private def Realizes (a : Fin k → ℤ) (z : Fin k → ℕ) (n c : ℕ)
    (S : Finset (ZMod h)) : Prop :=
  ∀ w ∈ S, ∃ y : Fin k → ℕ, (∑ i, y i) = n ∧ (∑ i, y i * z i) = c ∧
    ((∑ i, (y i : ℤ) * a i : ℤ) : ZMod h) = w

variable {a : Fin k → ℤ} {z : Fin k → ℕ} {n m c e : ℕ} {S T : Finset (ZMod h)}

private theorem Realizes.add (hs : Realizes a z n c S) (ht : Realizes a z m e T) :
    Realizes a z (n + m) (c + e) (S + T) := by
  intro w hw
  obtain ⟨y, hy, v, hv, rfl⟩ := mem_add.mp hw
  obtain ⟨x, hx, hx', hx''⟩ := hs y hy
  obtain ⟨u, hu, hu', hu''⟩ := ht v hv
  refine ⟨fun i => x i + u i, ?_, ?_, ?_⟩
  · rw [sum_add_distrib, hx, hu]
  · simp only [add_mul, sum_add_distrib, hx', hu']
  · simp only [Nat.cast_add, add_mul, sum_add_distrib, Int.cast_add, hx'', hu'']

private theorem Realizes.union (hs : Realizes a z n c S) (ht : Realizes a z n c T) :
    Realizes a z n c (S ∪ T) := by
  intro w hw
  exact (mem_union.mp hw).elim (hs w) (ht w)

private theorem Realizes.repeat (hs : Realizes a z n c S) (r : ℕ) :
    Realizes a z (r * n) (r * c) (r • S) := by
  induction r with
  | zero =>
    intro w hw
    have he : w = 0 := by simpa using hw
    exact ⟨fun _ => 0, by simp, by simp, by simp [he]⟩
  | succ r ih =>
    rw [Nat.succ_mul, Nat.succ_mul, succ_nsmul]
    exact ih.add hs

private def block (z : Fin k → ℕ) (j : ℕ) : Finset (Fin k) :=
  univ.filter fun i => z i = j

private def level (h : ℕ) (a : Fin k → ℤ) (z : Fin k → ℕ) (j : ℕ) : Finset (ZMod h) :=
  (block z j).image fun i => (a i : ZMod h)

private theorem level_nonempty (h : ℕ) (a : Fin k → ℤ) {j : ℕ} (hj : ∃ i, z i = j) :
    (level h a z j).Nonempty := by
  obtain ⟨i, hi⟩ := hj
  exact image_nonempty.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩

private theorem realizes_level (h : ℕ) (a : Fin k → ℤ) (z : Fin k → ℕ) (j : ℕ) :
    Realizes a z 1 j (level h a z j) := by
  intro w hw
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
  have hi' : z i = j := (mem_filter.mp hi).2
  refine ⟨fun t => if i = t then 1 else 0, by simp, ?_, ?_⟩
  · simp [ite_mul, hi']
  · simp [ite_mul]

private theorem realizes_pairs (h : ℕ) (a : Fin k → ℤ) (z : Fin k → ℕ) :
    Realizes a z 2 2 ((level h a z 0 + level h a z 2) ∪
      (level h a z 1 + level h a z 1)) :=
  ((realizes_level h a z 0).add (realizes_level h a z 2)).union
    ((realizes_level h a z 1).add (realizes_level h a z 1))

/-- A union of pair types realizes exactly the counts required in the exchange. -/
private theorem realizes_chain (h : ℕ) (a : Fin k → ℤ) (z : Fin k → ℕ) (r b d : ℕ) :
    Realizes a z (r + b + 2 * d) (b + 2 * d)
      (r • level h a z 0 + b • level h a z 1 +
        d • ((level h a z 0 + level h a z 2) ∪ (level h a z 1 + level h a z 1))) := by
  have ht := (((realizes_level h a z 0).repeat r).add
    ((realizes_level h a z 1).repeat b)).add ((realizes_pairs h a z).repeat d)
  simpa only [Nat.mul_one, Nat.mul_zero, Nat.zero_add, Nat.mul_comm d 2] using ht

/-- Split the coordinates according to the three labels. -/
private theorem sum_three_blocks {M : Type*} [AddCommMonoid M] (hz : ∀ i, z i ≤ 2)
    (f : Fin k → M) :
    ∑ i ∈ block z 0, f i + ∑ i ∈ block z 1, f i + ∑ i ∈ block z 2, f i = ∑ i, f i := by
  simp only [block, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hv : z i = 0 ∨ z i = 1 ∨ z i = 2 := by have := hz i; omega
  rcases hv with hv | hv | hv <;> simp [hv]

private theorem label_in_block (x : Fin k → ℕ) (z : Fin k → ℕ) (j : ℕ) :
    ∑ i ∈ block z j, x i * z i = (∑ i ∈ block z j, x i) * j := by
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [(mem_filter.mp hi).2]

private theorem block_mem (h : ℕ) (a : Fin k → ℤ) (z x : Fin k → ℕ) (j : ℕ) :
    ((∑ i ∈ block z j, (x i : ℤ) * a i : ℤ) : ZMod h) ∈
      (∑ i ∈ block z j, x i) • level h a z j := by
  have aux (s : Finset (Fin k)) (hs : s ⊆ block z j) :
      ((∑ i ∈ s, (x i : ℤ) * a i : ℤ) : ZMod h) ∈ (∑ i ∈ s, x i) • level h a z j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      obtain ⟨hi', hs'⟩ := insert_subset_iff.mp hs
      rw [sum_insert hi, sum_insert hi, Int.cast_add, add_nsmul]
      apply add_mem_add _ (ih hs')
      have ha : (a i : ZMod h) ∈ level h a z j := mem_image_of_mem _ hi'
      simpa only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast] using
        (nsmul_mem_nsmul (n := x i) ha)
  exact aux _ (Subset.refl _)

/-- Pair each 2 with a 0, then pair the remaining 1s. -/
private theorem regroup_pairs {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B C : Finset G) {p q t r b d : ℕ} (hb : b ≤ 1)
    (hw : p + q + t = r + b + 2 * d) (hz : q + 2 * t = b + 2 * d) :
    p • A + q • B + t • C ⊆ r • A + b • B + d • ((A + C) ∪ (B + B)) := by
  have ht : t ≤ d := by omega
  have hp : p = r + t := by omega
  have hq : q = b + 2 * (d - t) := by omega
  have he : p • A + q • B + t • C =
      r • A + b • B + (t • (A + C) + (d - t) • (B + B)) := by
    rw [hp, hq, add_nsmul, add_nsmul, mul_nsmul, two_nsmul, nsmul_add A C]
    rw [add_add_add_comm (r • A) (t • A) (b • B), add_assoc (r • A + b • B),
      add_right_comm (t • A) _ (t • C)]
  rw [he]
  apply add_subset_add_left
  let V := (A + C) ∪ (B + B)
  have h₁ : t • (A + C) ⊆ t • V := nsmul_subset_nsmul_left subset_union_left
  have h₂ : (d - t) • (B + B) ⊆ (d - t) • V := nsmul_subset_nsmul_left subset_union_right
  apply (add_subset_add h₁ h₂).trans
  rw [← add_nsmul, Nat.add_sub_of_le ht]

namespace FlatPattern

variable (P : FlatPattern k h L)

/-- The selected representations force the full residue group to occur
in one layer of the chain. -/
private theorem full_chain [NeZero h] (hl : h ≤ L) {r b d : ℕ}
    (hz : ∀ i, z i ≤ 2) (hb : b ≤ 1) (hw : h = r + b + 2 * d)
    (htag : ∀ l, ∑ i, P.x l i * z i = b + 2 * d) :
    r • level h P.a z 0 + b • level h P.a z 1 +
      d • ((level h P.a z 0 + level h P.a z 2) ∪ (level h P.a z 1 + level h P.a z 1)) =
        univ := by
  apply eq_univ_of_forall
  intro w
  let l : Fin L := ⟨w.val, lt_of_lt_of_le w.val_lt hl⟩
  have hweight := (sum_three_blocks hz (P.x l)).trans ((P.weight l).trans hw)
  have hlabel := (sum_three_blocks hz (fun i => P.x l i * z i)).trans (htag l)
  rw [label_in_block, label_in_block, label_in_block, Nat.mul_zero, Nat.zero_add,
    Nat.mul_one, Nat.mul_comm _ 2] at hlabel
  apply regroup_pairs _ _ _ hb hweight hlabel
  have hu := add_mem_add (add_mem_add (block_mem h P.a z (P.x l) 0)
    (block_mem h P.a z (P.x l) 1)) (block_mem h P.a z (P.x l) 2)
  rw [← Int.cast_add, ← Int.cast_add, sum_three_blocks hz, P.value, Int.cast_natCast] at hu
  change (w.val : ZMod h) ∈ _ at hu
  rwa [ZMod.natCast_zmod_val] at hu

/-- Translation affine in the label acts affinely on the total label. -/
private theorem affine_sum (a : Fin k → ℤ) (z x : Fin k → ℕ) (p q : ℤ) :
    ∑ i, (x i : ℤ) * (a i + (z i : ℤ) * p + q) =
      (∑ i, (x i : ℤ) * a i) + ((∑ i, x i * z i : ℕ) : ℤ) * p +
        ((∑ i, x i : ℕ) : ℤ) * q := by
  simp only [Nat.cast_sum, sum_mul, Nat.cast_mul, mul_add, mul_assoc, sum_add_distrib]

/-- A full neighboring layer would represent the next missing integer after
an integer translation preserving the selected representations. -/
private theorem no_adjacent [NeZero h] {w : ℕ}
    (hc : ∀ l, ∑ i, P.x l i * z i = c)
    (ht : Realizes P.a z h w (univ : Finset (ZMod h)))
    (hw : c + 1 = w ∨ w + 1 = c) : False := by
  obtain ⟨y, hy, htag, hres⟩ := ht ((L : ℤ) : ZMod h) (mem_univ _)
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hres
  obtain ⟨N, hN⟩ := hres
  let v := ∑ i, (y i : ℤ) * P.a i
  have hv : v + (h : ℤ) * N = (L : ℤ) := by dsimp [v]; omega
  have hm : ∃ M : ℤ, v + (w : ℤ) * ((h : ℤ) * M) + (h : ℤ) * (-(c : ℤ) * M) =
      (L : ℤ) := by
    rcases hw with hw | hw
    · refine ⟨N, ?_⟩
      rw [← hw, Nat.cast_add, Nat.cast_one, ← hv]
      ring
    · refine ⟨-N, ?_⟩
      rw [← hw, Nat.cast_add, Nat.cast_one, ← hv]
      ring
  obtain ⟨M, hm⟩ := hm
  let a' := fun i => P.a i + (z i : ℤ) * ((h : ℤ) * M) + (-(c : ℤ) * M)
  have ha' (l : Fin L) : ∑ i, (P.x l i : ℤ) * a' i = (l.val : ℤ) := by
    unfold a'
    rw [affine_sum, hc, P.value, P.weight]
    ring
  apply P.no_extension a' ha' y hy
  unfold a'
  rw [affine_sum, htag, hy]
  exact hm

/-- In the central layer one can instead force two denominations to coincide. -/
private theorem no_center (hh : 0 < h) (h₀ : ∃ i, z i = 0) (h₁ : ∃ j, z j = 1)
    (hc : ∀ l, ∑ i, P.x l i * z i = h) : False := by
  obtain ⟨i, hi⟩ := h₀
  obtain ⟨j, hj⟩ := h₁
  let N := P.a i - P.a j
  let a' := fun t => P.a t + (z t : ℤ) * N + (-N)
  have ha' (l : Fin L) : ∑ t, (P.x l t : ℤ) * a' t = (l.val : ℤ) := by
    unfold a'
    rw [affine_sum, hc, P.value, P.weight]
    ring
  have he : a' i = a' j := by
    simp [a', hi, hj, N]
  have hij := P.solution_injective hh a' ha' he
  rw [hij, hj] at hi
  omega

/-- In a layer below the middle there is at least one spare label 0.
Apply the finite-group growth argument to exchange a term or a pair. -/
private theorem no_lower_layer (hh : 0 < h) (hl : h ≤ L) (hz : ∀ i, z i ≤ 2)
    (h₀ : ∃ i, z i = 0) (h₁ : ∃ j, z j = 1) (h₂ : ∃ j, z j = 2)
    (hlt : c < h) (hc : ∀ l, ∑ i, P.x l i * z i = c) : False := by
  let _ : NeZero h := ⟨Nat.ne_of_gt hh⟩
  let a := h - c - 1
  let b := c % 2
  let d := c / 2
  have hb : b ≤ 1 := by dsimp [b]; omega
  have htag : c = b + 2 * d := by dsimp [b, d]; omega
  have hw : h = a + 1 + b + 2 * d := by dsimp [a]; omega
  let A := level h P.a z 0
  let B := level h P.a z 1
  let C := level h P.a z 2
  let V := (A + C) ∪ (B + B)
  have hA : A.Nonempty := level_nonempty h P.a h₀
  have hB : B.Nonempty := level_nonempty h P.a h₁
  obtain ⟨v, hv⟩ := level_nonempty h P.a h₂
  have hV : ∃ v : ZMod h, A + {v} ⊆ V :=
    ⟨v, (add_subset_add_left (singleton_subset_iff.mpr hv)).trans subset_union_left⟩
  have large : Fintype.card (ZMod h) ≤ a + 1 + b + 2 * d := by rw [ZMod.card, ← hw]
  have full : (a + 1) • A + b • B + d • V = univ :=
    P.full_chain hl hz hb hw (fun l => (hc l).trans htag)
  have exclude (r s t : ℕ) (hw' : r + s + 2 * t = h)
      (hnear : c + 1 = s + 2 * t ∨ s + 2 * t + 1 = c)
      (hf : r • A + s • B + t • V = univ) : False := by
    have ht := realizes_chain h P.a z r s t
    change Realizes P.a z (r + s + 2 * t) (s + 2 * t) (r • A + s • B + t • V) at ht
    rw [hw', hf] at ht
    exact P.no_adjacent hc ht hnear
  rcases ternary_exchange hA hB hV large full with he | ⟨r, hr, he⟩ | ⟨r, hr, he⟩
  · exact exclude a (b + 1) d (by omega) (by omega) he
  · exact exclude (a + 2) r d (by omega) (by omega) he
  · exact exclude (a + 2) (b + 1) r (by omega) (by omega) he

/-- No surjective labeling by `0, 1, 2` can have constant total label across
an extremal pattern. The label direction need not be the given `P.u`. -/
theorem no_ternary_labels (hh : 0 < h) (hl : h ≤ L) (z : Fin k → ℕ) (hz : ∀ i, z i ≤ 2)
    (h₀ : ∃ i, z i = 0) (h₁ : ∃ j, z j = 1) (h₂ : ∃ j, z j = 2) (c : ℕ) :
    ¬ ∀ l, ∑ i, P.x l i * z i = c := by
  intro hc
  rcases lt_trichotomy c h with hlt | heq | hgt
  · exact P.no_lower_layer hh hl hz h₀ h₁ h₂ hlt hc
  · exact P.no_center hh h₀ h₁ (fun l => (hc l).trans heq)
  · let z' := fun i => 2 - z i
    obtain ⟨i, hi⟩ := h₀
    obtain ⟨j, hj⟩ := h₁
    obtain ⟨t, ht⟩ := h₂
    refine P.no_lower_layer (c := 2 * h - c) (z := z') hh hl
      (fun s => Nat.sub_le _ _) ⟨t, by simp [z', ht]⟩ ⟨j, by simp [z', hj]⟩
      ⟨i, by simp [z', hi]⟩ (by omega) ?_
    intro l
    have hsum : ∑ s, P.x l s * z' s + ∑ s, P.x l s * z s = h * 2 := by
      rw [← sum_add_distrib]
      conv_rhs => rw [← P.weight l, sum_mul]
      apply sum_congr rfl
      intro s _
      rw [← Nat.mul_add, show z' s + z s = 2 from Nat.sub_add_cancel (hz s)]
    rw [hc] at hsum
    omega

/-- There are three heights whose middle one is not the arithmetic mean
of the other two. This is the entrance to compression by a factor of three. -/
theorem non_midpoint (hh : 0 < h) (hl : h ≤ L) :
    ∃ i j r, P.u i < P.u j ∧ P.u j < P.u r ∧ 2 * P.u j ≠ P.u i + P.u r := by
  obtain ⟨i, j, r, hij, hjr⟩ := P.three_levels hh hl
  by_contra hnot
  have mid (s t : Fin k) (hs : P.u s < P.u j) (ht : P.u j < P.u t) :
      2 * P.u j = P.u s + P.u t :=
    Classical.byContradiction fun he => hnot ⟨s, j, t, hs, ht, he⟩
  have he := mid i r hij hjr
  have three (t : Fin k) : P.u t = P.u i ∨ P.u t = P.u j ∨ P.u t = P.u r := by
    rcases lt_trichotomy (P.u t) (P.u j) with h₁ | h₁ | h₁
    · have := mid t r h₁ hjr
      omega
    · exact Or.inr (Or.inl h₁)
    · have := mid i t hij h₁
      omega
  let z : Fin k → ℕ := fun t => if P.u t = P.u i then 0 else if P.u t = P.u j then 1 else 2
  have hz (t) : z t ≤ 2 := by
    unfold z
    split
    · decide
    · split <;> decide
  have h₀ : z i = 0 := by simp [z]
  have h₁ : z j = 1 := by simp [z, ne_of_gt hij]
  have h₂ : z r = 2 := by simp [z, ne_of_gt hjr, ne_of_gt (hij.trans hjr)]
  have he' (t : Fin k) : (z t : ℤ) * (P.u j - P.u i) + P.u i = P.u t := by
    rcases three t with ht | ht | ht
    · simp [z, ht]
    · simp [z, ht, ne_of_gt hij]
    · simp [z, ht, ne_of_gt hjr, ne_of_gt (hij.trans hjr)]
      omega
  have hlabel (l : Fin L) :
      ((∑ t, P.x l t * z t : ℕ) : ℤ) * (P.u j - P.u i) + (h : ℤ) * P.u i = 0 := by
    calc
      _ = ((∑ t, P.x l t * z t : ℕ) : ℤ) * (P.u j - P.u i) +
          ((∑ t, P.x l t : ℕ) : ℤ) * P.u i := by rw [P.weight]
      _ = ∑ t, (P.x l t : ℤ) * ((z t : ℤ) * (P.u j - P.u i) + P.u i) := by
        simp only [Nat.cast_sum, Nat.cast_mul, sum_mul, mul_add, mul_assoc, sum_add_distrib]
      _ = 0 := by simp only [he', P.flat]
  let l₀ : Fin L := ⟨0, P.pos⟩
  apply P.no_ternary_labels hh hl z hz ⟨i, h₀⟩ ⟨j, h₁⟩ ⟨r, h₂⟩
    (∑ t, P.x l₀ t * z t)
  intro l
  have hmul := add_right_cancel ((hlabel l).trans (hlabel l₀).symm)
  exact Int.ofNat_inj.mp (Int.eq_of_mul_eq_mul_right (sub_ne_zero.mpr (ne_of_gt hij)) hmul)

end FlatPattern
end LabelSums


end Nathanson19
