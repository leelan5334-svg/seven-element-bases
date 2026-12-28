module

public import Eventual
public import SmallWitness
public import Relations

@[expose] public section

/-!
A second formulation in the original closed-interval convention.

Definitions through 'spectrum' do not use the recursive sumset, the extremality
predicate or the diameter function from the main development. Membership uses
a word of length h over the integers. No zero-membership or sign restriction is
imposed on the competing sets. The upper bound in 'endpoint' is justified below.
-/
namespace Nathanson19.Original

open Finset
open scoped Classical

def word (A : Finset ℤ) (h : ℕ) (m : ℤ) : Prop :=
  ∃ f : Fin h → ℤ, (∀ j, f j ∈ A) ∧ ∑ j, f j = m

def through (A : Finset ℤ) (h n : ℕ) : Prop :=
  ∀ m : ℤ, 0 ≤ m → m ≤ (n : ℤ) → word A h m

def available (k h n : ℕ) : Prop :=
  ∃ A : Finset ℤ, A.card = k ∧ through A h n

noncomputable def endpoint (k h : ℕ) : ℕ :=
  Nat.findGreatest (available k h) (k^h)

def best (k h : ℕ) (A : Finset ℤ) : Prop :=
  A.card = k ∧ through A h (endpoint k h)

def exactDistance (A : Finset ℤ) (d : ℕ) : Prop :=
  (∀ x ∈ A, ∀ y ∈ A, |x - y| ≤ (d : ℤ)) ∧ ∃ x ∈ A, ∃ y ∈ A, |x - y| = (d : ℤ)

def spectrum (k h : ℕ) : Set ℕ :=
  {d | ∃ A : Finset ℤ, best k h A ∧ exactDistance A d}

variable {A : Finset ℤ} {k h n s d : ℕ} {m : ℤ}

theorem word_iff : word A h m ↔ m ∈ sums A h := by
  induction h generalizing m with
  | zero =>
    simp only [sums, mem_singleton]
    constructor
    · rintro ⟨f, _, rfl⟩
      simp
    · intro hm
      exact ⟨fun _ => 0, fun j => Fin.elim0 j, by simp [hm]⟩
  | succ h ih =>
    rw [mem_sums_succ]
    constructor
    · rintro ⟨f, hf, rfl⟩
      refine ⟨∑ j : Fin h, f j.succ, ih.mp ⟨fun j => f j.succ, fun j => hf _, rfl⟩,
        f 0, hf _, ?_⟩
      rw [Fin.sum_univ_succ, add_comm]
    · rintro ⟨t, ht, x, hx, rfl⟩
      obtain ⟨f, hf, rfl⟩ := ih.mpr ht
      refine ⟨Fin.cons x f, ?_, ?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => simpa only [Fin.cons_zero] using hx
        | succ i => simpa only [Fin.cons_succ] using hf i
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_succ, Fin.cons_zero, add_comm]

theorem through_iff : through A h n ↔ Covers A h (n + 1) := by
  constructor
  · intro hc j hj
    exact word_iff.mp (hc j (by omega) (by omega))
  · intro hc j hj hle
    apply word_iff.mpr
    simpa only [Int.toNat_of_nonneg hj] using hc j.toNat (by omega)

theorem available_lt (ha : available k h n) : n < k^h := by
  obtain ⟨B, hb, hc⟩ := ha
  have ht := (through_iff.mp hc).length_le_card_pow
  rwa [hb] at ht

theorem endpoint_max (ha : available k h n) : n ≤ endpoint k h :=
  Nat.le_findGreatest (available_lt ha).le ha

theorem endpoint_exists (hk : 0 < k) : available k h (endpoint k h) := by
  obtain ⟨B, hb, L, hpos, hc, _⟩ := exists_extremal h hk
  have hu : available k h 0 :=
    ⟨B, hb, through_iff.mpr (hc.restrict (by omega))⟩
  exact Nat.findGreatest_spec (available_lt hu).le hu

theorem best_iff : best k h A ↔ ExtremalOf k h A := by
  constructor
  · rintro ⟨hk, ha⟩
    refine ⟨hk, endpoint k h + 1, Nat.succ_pos _, through_iff.mp ha, ?_⟩
    intro B hb hc
    have he := endpoint_max (k := k) (h := h) (n := endpoint k h + 1)
      ⟨B, hb, through_iff.mpr hc⟩
    exact Nat.not_succ_le_self _ he
  · rintro ⟨hk, L, hp, hc, hm⟩
    have hu : available k h 0 := ⟨A, hk, through_iff.mpr (hc.restrict hp)⟩
    have hopt : available k h (endpoint k h) := Nat.findGreatest_spec (available_lt hu).le hu
    obtain ⟨B, hb, hb'⟩ := hopt
    have hle : endpoint k h + 1 ≤ L := by
      by_contra hbad
      exact hm B hb ((through_iff.mp hb').restrict (by omega))
    exact ⟨hk, through_iff.mpr (hc.restrict hle)⟩

theorem exact_iff (hn : A.Nonempty) : exactDistance A d ↔ diameter A = d := by
  have hm : A.min' hn ≤ A.max' hn := A.min'_le _ (A.max'_mem hn)
  have he : (diameter A : ℤ) = A.max' hn - A.min' hn := by
    rw [diameter, dite_eq_left hn, Int.toNat_of_nonneg (by omega)]
  have bound : ∀ x ∈ A, ∀ y ∈ A, |x-y| ≤ (diameter A : ℤ) := by
    intro x hx y hy
    have := sub_le_diameter hx hy
    have := sub_le_diameter hy hx
    rw [abs_le]
    omega
  constructor
  · rintro ⟨hu, x, hx, y, hy, hxy⟩
    have ht := hu _ (A.max'_mem hn) _ (A.min'_mem hn)
    rw [abs_of_nonneg (sub_nonneg.mpr hm)] at ht
    have := bound x hx y hy
    omega
  · rintro rfl
    exact ⟨bound, _, A.max'_mem hn, _, A.min'_mem hn,
      (abs_of_nonneg (sub_nonneg.mpr hm)).trans he.symm⟩

theorem mem_spectrum (hk : 0 < k) : d ∈ spectrum k h ↔
    ∃ A, ExtremalOf k h A ∧ diameter A = d := by
  constructor
  · rintro ⟨A, ha, hd⟩
    have hn := card_pos.mp (hk.trans_eq ha.1.symm)
    exact ⟨A, best_iff.mp ha, (exact_iff hn).mp hd⟩
  · rintro ⟨A, ha, hd⟩
    have hn := card_pos.mp (hk.trans_eq ha.1.symm)
    exact ⟨A, best_iff.mpr ha, (exact_iff hn).mpr hd⟩

theorem finite_iff (hk : 0 < k) : (spectrum k h).Finite ↔ BoundedDiametersOf k h := by
  constructor
  · intro hf
    obtain ⟨D, hD⟩ := hf.bddAbove
    refine ⟨D, ?_⟩
    intro A ha x hx y hy
    have hle : diameter A ≤ D := hD ((mem_spectrum hk).mpr ⟨A, ha, rfl⟩)
    exact (sub_le_diameter hx hy).trans (Nat.cast_le.mpr hle)
  · rintro ⟨D, hD⟩
    refine (Set.finite_Iic D).subset ?_
    intro d hd
    obtain ⟨A, ha, rfl⟩ := (mem_spectrum hk).mp hd
    have hn := card_pos.mp (hk.trans_eq ha.1.symm)
    have hb := hD _ ha _ (A.max'_mem hn) _ (A.min'_mem hn)
    change diameter A ≤ D
    rw [diameter, dite_eq_left hn]
    omega

theorem seven_original (h : ℕ) (hh : 2 ≤ h) :
    {A | best 7 h A}.Nonempty ∧ {A | best 7 h A}.Finite ∧
    (spectrum 7 h).Nonempty ∧ (spectrum 7 h).Finite ∧
    ∀ d ∈ spectrum 7 h, (h / 6 + 1)^6 ≤ h*d+1 ∧ d ≤ 6*h^5 := by
  obtain ⟨⟨A, ha⟩, hf, hall⟩ := seven_classification h hh
  refine ⟨⟨A, best_iff.mpr ha⟩, hf.subset (fun _ hB => best_iff.mp hB),
    ⟨diameter A, (mem_spectrum (by decide : 0 < 7)).mpr ⟨A, ha, rfl⟩⟩,
    (finite_iff (by decide)).mpr (seven_bounded h hh), ?_⟩
  intro d hd
  obtain ⟨B, hb, rfl⟩ := (mem_spectrum (by decide : 0 < 7)).mp hd
  exact hall B hb

theorem effective_original (hh : 0 < h) (hf : (spectrum (s+1) h).Finite)
    (hd : d ∈ spectrum (s+1) h) :
    (h / s + 1)^s ≤ endpoint (s+1) h + 1 ∧
      endpoint (s+1) h + 1 ≤ h*d + 1 ∧ d ≤ s*h^(s-1) := by
  obtain ⟨A, ha, rfl⟩ := (mem_spectrum (Nat.succ_pos s)).mp hd
  have hc := (best_iff.mpr ha).2
  have low := ha.at_least ((HasInterval.radix s (h / s)).pad (Nat.mul_div_le h s))
  have high := (through_iff.mp hc).length_le_diameter
  refine ⟨?_, high, diameter_upper hh ((finite_iff (Nat.succ_pos s)).mp hf) ha⟩
  by_contra hbad
  have he := endpoint_max (k := s+1) (h := h) (n := endpoint (s+1) h + 1)
    ⟨A, ha.1, through_iff.mpr (low.restrict (by omega))⟩
  omega

theorem eventual_original (hs : 0 < s) (hbig : s^(s+1) ≤ h) :
    (spectrum (s+1) h).Finite ∧
      ∀ d ∈ spectrum (s+1) h, d ≤ s*h^(s-1) ∧ s*h^(s-1) ≤ endpoint (s+1) h := by
  have hf := (finite_iff (Nat.succ_pos s)).mpr (eventual_bounded hs hbig)
  refine ⟨hf, ?_⟩
  intro d hd
  have hh : 0 < h := (Nat.pow_pos hs).trans_le hbig
  obtain ⟨hlo, _, hup⟩ := effective_original hh hf hd
  exact ⟨hup, Nat.le_of_lt_succ ((radix_beats_diameter hs hbig).trans_le hlo)⟩

end Nathanson19.Original

#print axioms Nathanson19.Original.word_iff
#print axioms Nathanson19.Original.through_iff
#print axioms Nathanson19.Original.available_lt
#print axioms Nathanson19.Original.endpoint_max
#print axioms Nathanson19.Original.endpoint_exists
#print axioms Nathanson19.Original.best_iff
#print axioms Nathanson19.Original.exact_iff
#print axioms Nathanson19.Original.mem_spectrum
#print axioms Nathanson19.Original.finite_iff
#print axioms Nathanson19.Original.seven_original
#print axioms Nathanson19.Original.effective_original
#print axioms Nathanson19.Original.eventual_original
#check Nathanson19.Original.seven_original
#check Nathanson19.Original.effective_original
#check Nathanson19.Original.eventual_original
