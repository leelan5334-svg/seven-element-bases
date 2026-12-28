module

public import Rigidity

@[expose] public section

/-!
# Kernel-checkable interval certificates

All integers in a list of denominations are nonnegative. The mathematical
sumset still lives in the integers. The bit operations below use arbitrary
precision natural numbers, with no truncation between rounds.
-/

namespace Nathanson19

namespace Bits

def values (as : List ℕ) : Finset ℤ :=
  as.toFinset.image fun a : ℕ => (a : ℤ)

@[simp]
theorem mem_values (as : List ℕ) (z : ℤ) :
    z ∈ values as ↔ ∃ a ∈ as, (a : ℤ) = z := by
  simp [values]

def shifts (b : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => (b <<< a) ||| shifts b as

def reach (as : List ℕ) : ℕ → ℕ
  | 0 => 1
  | h + 1 => shifts (reach as h) as

def check (as : List ℕ) (h L : ℕ) : Bool :=
  (reach as h % 2 ^ L) == 2 ^ L - 1

theorem shifts_iff (as : List ℕ) (b n : ℕ) :
    (shifts b as).testBit n = true ↔ ∃ a ∈ as, a ≤ n ∧ b.testBit (n - a) = true := by
  induction as with
  | nil => simp [shifts]
  | cons a as ih =>
    simp only [shifts, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (ha | ⟨c, hc, hb⟩)
      · exact ⟨a, Or.inl rfl, ha⟩
      · exact ⟨c, Or.inr hc, hb⟩
    · rintro ⟨c, rfl | hc, hb⟩
      · exact Or.inl hb
      · exact Or.inr ⟨c, hc, hb⟩

private theorem nonnegative (as : List ℕ) {h : ℕ} {n : ℤ} (hn : n ∈ sums (values as) h) :
    0 ≤ n := by
  induction h generalizing n with
  | zero => have : n = 0 := by simpa [sums] using hn
            omega
  | succ h ih =>
    obtain ⟨m, hm, v, hv, rfl⟩ := mem_sums_succ.mp hn
    obtain ⟨a, _, rfl⟩ := (mem_values _ _).mp hv
    exact add_nonneg (ih hm) (Int.natCast_nonneg _)

/-- Every bit has exactly the intended meaning, including the first absent bit. -/
theorem reach_iff (as : List ℕ) (h n : ℕ) :
    (reach as h).testBit n = true ↔ (n : ℤ) ∈ sums (values as) h := by
  induction h generalizing n with
  | zero => simp [reach, sums, Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ h ih =>
    rw [reach, shifts_iff, mem_sums_succ]
    constructor
    · rintro ⟨a, ha, hle, hb⟩
      exact ⟨_, (ih _).mp hb, a, (mem_values _ _).mpr ⟨a, ha, rfl⟩, by omega⟩
    · rintro ⟨m, hm, v, hv, he⟩
      obtain ⟨a, ha, rfl⟩ := (mem_values _ _).mp hv
      have hm0 := nonnegative as hm
      refine ⟨a, ha, by omega, (ih _).mpr ?_⟩
      rwa [show ((n - a : ℕ) : ℤ) = m by omega]

theorem sound {as : List ℕ} {h L : ℕ} (hc : check as h L = true) :
    Covers (values as) h L := by
  have he := beq_iff_eq.mp hc
  intro n hn
  apply (reach_iff as h n).mp
  have hb := congrArg (fun x : ℕ => x.testBit n) he
  simpa only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
    decide_eq_true hn, Bool.true_and] using hb

theorem missing {as : List ℕ} {h L : ℕ} (hc : (reach as h).testBit L = false) :
    (L : ℤ) ∉ sums (values as) h := by
  rw [← reach_iff, hc]
  decide

end Bits

attribute [local irreducible] Covers sums Bits.values

/-- The order-25 row of Challis–Robinson's six-denomination table, extended to order 26. -/
theorem witness26 :
    Covers (Bits.values [0, 1, 19, 157, 896, 5656, 19313]) 26 149097 ∧
    (149097 : ℤ) ∉ sums (Bits.values [0, 1, 19, 157, 896, 5656, 19313]) 26 := by
  have hc : Bits.check [0, 1, 19, 157, 896, 5656, 19313] 26 149097 = true := by decide +kernel
  have hm : (Bits.reach [0, 1, 19, 157, 896, 5656, 19313] 26).testBit 149097 = false := by
    decide +kernel
  exact ⟨@Bits.sound [0, 1, 19, 157, 896, 5656, 19313] 26 149097 hc,
    @Bits.missing [0, 1, 19, 157, 896, 5656, 19313] 26 149097 hm⟩

end Nathanson19
