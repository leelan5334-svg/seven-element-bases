module

public import BitCover
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Composable lower-bound certificates

The parameter `d` in `HasInterval d h L` counts the available places besides zero.
Cardinality is an upper bound, so no uniqueness of mixed-radix representations is required.
-/

namespace Nathanson19

open Finset

variable {h t L M p q d e : ℕ} {A B : Finset ℤ}

/-- Overlap of a prefix and its translate by a denomination. -/
theorem Covers.one_more (hc : Covers A h L) (hz : 0 ∈ A) (hd : (d : ℤ) ∈ A)
    (hle : d ≤ L) : Covers A (h + 1) (L + d) := by
  intro n hn
  by_cases hh : n < L
  · exact mem_sums_succ.mpr ⟨_, hc n hh, 0, hz, add_zero _⟩
  · exact mem_sums_succ.mpr ⟨_, hc (n - d) (by omega), d, hd, by omega⟩

theorem Covers.prolong (hc : Covers A t L) (hz : 0 ∈ A) (hd : (d : ℤ) ∈ A)
    (hle : d ≤ L) (ht : t ≤ h) : Covers A h (L + (h - t) * d) := by
  induction h, ht using Nat.le_induction with
  | base => simpa using hc
  | succ h hth ih =>
    rw [Nat.succ_sub hth, Nat.succ_mul, ← add_assoc]
    exact ih.one_more hz hd (by omega)

theorem sum_scale {x : ℤ} (hx : x ∈ sums B q) (b : ℤ) :
    b * x ∈ sums (B.image fun z => b * z) q := by
  induction q generalizing x with
  | zero =>
    have : x = 0 := by simpa [sums] using hx
    simp [sums, this]
  | succ q ih =>
    obtain ⟨y, hy, a, ha, rfl⟩ := mem_sums_succ.mp hx
    exact mem_sums_succ.mpr ⟨_, ih hy, b * a, mem_image_of_mem _ ha, (mul_add b y a).symm⟩

/-- Concatenation in radix L, as in Schubr's product lemma. -/
theorem Covers.product (ha : Covers A p L) (hb : Covers B q M) :
    Covers (A ∪ B.image (fun z => (L : ℤ) * z)) (p + q) (L * M) := by
  intro n hn
  have hl : 0 < L := Nat.pos_of_ne_zero fun he => by simp [he] at hn
  have hr := ha (n % L) (Nat.mod_lt _ hl)
  have hd := hb (n / L) ((Nat.div_lt_iff_lt_mul hl).mpr (by rwa [mul_comm]))
  have hsum := mem_sums_add (sums_mono (subset_union_left (s₁ := A)
      (s₂ := B.image (fun z => (L : ℤ) * z))) p hr)
    (sums_mono subset_union_right q (sum_scale hd (L : ℤ)))
  rwa [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div] at hsum

def HasInterval (d h L : ℕ) : Prop :=
  ∃ A : Finset ℤ, 0 ∈ A ∧ A.card ≤ d + 1 ∧ Covers A h L

namespace HasInterval

theorem mul (ha : HasInterval d p L) (hb : HasInterval e q M) :
    HasInterval (d + e) (p + q) (L * M) := by
  obtain ⟨A, hA, hca, hpa⟩ := ha
  obtain ⟨B, hB, hcb, hqb⟩ := hb
  let C := B.image fun z => (L : ℤ) * z
  have hz : (0 : ℤ) ∈ C := mem_image.mpr ⟨0, hB, mul_zero _⟩
  have hi : 0 < (A ∩ C).card := card_pos.mpr ⟨0, mem_inter.mpr ⟨hA, hz⟩⟩
  have hcc : C.card ≤ B.card := card_image_le
  have hcard := card_union_add_card_inter A C
  exact ⟨A ∪ C, mem_union_left _ hA, by omega, hpa.product hqb⟩

theorem pad (hc : HasInterval d t L) (ht : t ≤ h) : HasInterval d h L := by
  obtain ⟨A, ha, hcard, hh⟩ := hc
  refine ⟨A, ha, hcard, ?_⟩
  simpa using hh.prolong ha (d := 0) (by simpa using ha) (Nat.zero_le _) ht

theorem unit (n : ℕ) : HasInterval 1 n (n + 1) := by
  have hz : (0 : ℤ) ∈ ({0, 1} : Finset ℤ) := by decide
  have hc : Covers ({0, 1} : Finset ℤ) 0 1 := by
    intro m hm
    have : m = 0 := by omega
    simp [this, sums]
  refine ⟨{0, 1}, hz, by decide, ?_⟩
  simpa [add_comm] using hc.prolong hz (d := 1) (by decide) le_rfl (Nat.zero_le n)

theorem radix (d n : ℕ) : HasInterval d (d * n) ((n + 1) ^ d) := by
  induction d with
  | zero =>
    refine ⟨{0}, by simp, by simp, ?_⟩
    intro m hm
    simp only [pow_zero] at hm
    simp [show m = 0 by omega, sums]
  | succ d ih =>
    rw [Nat.succ_mul, pow_succ]
    exact ih.mul (unit n)

end HasInterval

/-- A finite list can be checked without computing a Finset of all sums. -/
structure Seed where
  ds : List ℕ
  t : ℕ
  len : ℕ
  step : ℕ
  dim : ℕ

namespace Seed

def valid (s : Seed) : Bool :=
  decide (0 ∈ s.ds) && decide (s.step ∈ s.ds) && decide (s.step ≤ s.len) &&
  decide (s.ds.length ≤ s.dim + 1) && Bits.check s.ds s.t s.len

def lenAt (s : Seed) (p : ℕ) : ℕ :=
  s.len + (p - s.t) * s.step

theorem interval {s : Seed} (hs : s.valid = true) (hp : s.t ≤ p) :
    HasInterval s.dim p (s.lenAt p) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨h₀, hd⟩, hle⟩, hdims⟩, check⟩ := hs
  have hz : 0 ∈ Bits.values s.ds := (Bits.mem_values _ _).mpr ⟨0, h₀, by simp⟩
  have hd' : (s.step : ℤ) ∈ Bits.values s.ds := (Bits.mem_values _ _).mpr ⟨_, hd, rfl⟩
  have hk : (Bits.values s.ds).card ≤ s.dim + 1 :=
    card_image_le.trans ((List.toFinset_card_le _).trans hdims)
  exact ⟨_, hz, hk, (Bits.sound check).prolong hz hd' hle hp⟩

end Seed

end Nathanson19
