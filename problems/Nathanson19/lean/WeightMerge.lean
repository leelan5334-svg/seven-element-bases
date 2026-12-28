module

public import SharpPacking
public import Mathlib.Algebra.GCDMonoid.Finset

@[expose] public section

/-!
# Weighted encodings for a modular slice

A new coordinate decreases the gcd of the current labels. Its quotient
by the ratio of the two gcds can be stored together with the old heavy
coordinate. Each step creates only one additional unit-weight coordinate.
-/

namespace Nathanson19.Packing

open Finset

/-- Changing weights `u,v` to `u*v,1` need not increase the cost. -/
theorem merge_cost {u : ℕ} (hu : 0 < u) (v b c : ℕ) :
    u * v * (b / v) + (b % v + v * c) ≤ u * b + v * c := by
  have h₁ := Nat.le_mul_of_pos_left (b % v) hu
  have h₂ := congrArg (fun a => u * a) (Nat.mod_add_div b v)
  rw [Nat.mul_add, ← Nat.mul_assoc] at h₂
  omega

/-- The light coordinate recovers both the lost digit and the second input. -/
theorem merge_injective {v b b' c c' : ℕ} (hv : 0 < v) (h₁ : b / v = b' / v)
    (h₂ : b % v + v * c = b' % v + v * c') : b = b' ∧ c = c' := by
  have hr : b % v = b' % v := by
    have hm := congrArg (fun a => a % v) h₂
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_mod] using hm
  have hb := Nat.mod_add_div b v
  rw [hr, h₁] at hb
  rw [hr] at h₂
  exact ⟨hb.symm.trans (Nat.mod_add_div b' v), Nat.mul_left_cancel hv (Nat.add_left_cancel h₂)⟩

/-- A prescribed residue of the label product fixes the discarded digit. -/
private theorem restore_digit {g z x y : ℕ} (hg : 0 < g)
    (he : x / (g / Nat.gcd g z) = y / (g / Nat.gcd g z))
    (hd : (g : ℤ) ∣ ((x : ℤ) - y) * (z : ℤ)) : x = y := by
  let d := g / Nat.gcd g z
  have hp : 0 < d := Nat.div_pos (Nat.le_of_dvd hg (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hg)
  change x / d = y / d at he
  have hs : ∀ n : ℤ, 0 < n → n < (d : ℤ) → ¬ (g : ℤ) ∣ n * (z : ℤ) := by
    simpa only [Spaced, period, sub_neg_eq_add, zero_add, Int.gcd_def, Int.natAbs_natCast, d]
      using (spaced_period (p := -(g : ℤ)) (q := -(z : ℤ)) (s := 0) (by omega))
  have hx := Nat.mod_add_div x d
  have hy := Nat.mod_add_div y d
  rw [he] at hx
  have hm := Nat.mod_lt x hp
  have hn := Nat.mod_lt y hp
  rcases lt_trichotomy x y with h | h | h
  · exfalso
    apply hs ((y : ℤ) - x) (by omega) (by omega)
    rw [← neg_sub (x : ℤ) (y : ℤ), neg_mul]
    exact dvd_neg.mpr hd
  · exact h
  · exact False.elim (hs ((x : ℤ) - y) (by omega) (by omega) hd)

variable {ι : Type*} [DecidableEq ι] {D : ℕ}

private theorem join_ratio (z : ι → ℕ) (T : Finset ι) (i : ι) :
    D / Nat.gcd D ((insert i T).gcd z) =
      D / Nat.gcd D (T.gcd z) *
        (Nat.gcd D (T.gcd z) / Nat.gcd (Nat.gcd D (T.gcd z)) (z i)) := by
  rw [gcd_insert]
  change D / Nat.gcd D (Nat.gcd (z i) (T.gcd z)) = _
  rw [Nat.gcd_comm (z i) (T.gcd z), ← Nat.gcd_assoc, ← Nat.mul_div_assoc _
    (Nat.gcd_dvd_left (Nat.gcd D (T.gcd z)) (z i)), Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

/-- A modular slice has an injective encoding whose coordinates, except for
a single weight `D / gcd(D, labels)`, all have weight one. The encoding is
uniform in the value of the residue, though its decoding may use that value. -/
theorem mixed_encoding (hd : 0 < D) (z : ι → ℕ) (j : ι) (s : Finset ι) (hj : j ∉ s) :
    ∃ (b : (ι → ℕ) → ℕ) (y : (ι → ℕ) → ι → ℕ),
      (∀ x, D / Nat.gcd D ((insert j s).gcd z) * b x + ∑ l ∈ s, y x l ≤
        ∑ l ∈ insert j s, x l) ∧
      ∀ x x' : ι → ℕ, (D : ℤ) ∣ ∑ l ∈ insert j s, ((x l : ℤ) - x' l) * (z l : ℤ) →
        b x = b x' → (∀ l ∈ s, y x l = y x' l) → ∀ l ∈ insert j s, x l = x' l := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun x => x j / (D / Nat.gcd D (z j)), fun _ _ => 0, ?_, ?_⟩
    · intro x
      simpa using Nat.mul_div_le (x j) (D / Nat.gcd D (z j))
    · intro x x' hmod he _ l hl
      have hl' : l = j := by simpa using hl
      subst l
      exact restore_digit hd he (by simpa using hmod)
  | @insert i s hi ih =>
    have hj' : j ∉ s := fun h => hj (mem_insert_of_mem h)
    have hij : i ≠ j := fun h => hj (h ▸ mem_insert_self _ _)
    have hit : i ∉ insert j s := by simp [hij, hi]
    obtain ⟨b, y, hcost, hdecode⟩ := ih hj'
    let g := Nat.gcd D ((insert j s).gcd z)
    let u := D / g
    let v := g / Nat.gcd g (z i)
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd
    have hgD : g ∣ D := Nat.gcd_dvd_left _ _
    have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd hd hgD) hg
    have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd hg (Nat.gcd_dvd_left _ _))
      (Nat.gcd_pos_of_pos_left _ hg)
    let b' (x : ι → ℕ) := b x / v
    let y' (x : ι → ℕ) (l : ι) :=
      if l = i then b x % v + v * (x i / v) else y x l
    have hy (x : ι → ℕ) (l : ι) (hl : l ∈ s) : y' x l = y x l := by
      have hne : l ≠ i := fun h => hi (h ▸ hl)
      simp [y', hne]
    refine ⟨b', y', ?_, ?_⟩
    · intro x
      rw [insert_comm j i, join_ratio, sum_insert hi, sum_insert hit,
        sum_congr rfl (hy x), show y' x i = b x % v + v * (x i / v) by simp [y']]
      change u * v * (b x / v) + ((b x % v + v * (x i / v)) + ∑ l ∈ s, y x l) ≤ _
      have h₁ := merge_cost hu v (b x) (x i / v)
      have h₂ := hcost x
      change u * b x + _ ≤ _ at h₂
      have h₃ := Nat.mul_div_le (x i) v
      omega
    · intro x x' hmod hbig hsmall
      rw [insert_comm j i, sum_insert hit] at hmod
      have hsum : (g : ℤ) ∣ ∑ l ∈ insert j s, ((x l : ℤ) - x' l) * (z l : ℤ) := by
        apply dvd_sum
        intro l hl
        have hgl : g ∣ z l := Nat.dvd_trans (Nat.gcd_dvd_right _ _) (gcd_dvd hl)
        exact Int.dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hgl)
      have hdigit : (g : ℤ) ∣ ((x i : ℤ) - x' i) * (z i : ℤ) := by
        simpa only [add_sub_cancel_right] using
          Int.dvd_sub (Int.dvd_trans (Int.ofNat_dvd.mpr hgD) hmod) hsum
      have hrest := hsmall i (mem_insert_self _ _)
      simp only [y', ↓reduceIte] at hrest
      obtain ⟨hb, hc⟩ := merge_injective hv hbig hrest
      have hxi : x i = x' i := restore_digit hg hc hdigit
      rw [hxi, sub_self, zero_mul, zero_add] at hmod
      have htail (l) (hl : l ∈ s) : y x l = y x' l := by
        rw [← hy x l hl, ← hy x' l hl]
        exact hsmall l (mem_insert_of_mem hl)
      rw [insert_comm j i]
      intro l hl
      rcases mem_insert.mp hl with rfl | hl
      · exact hxi
      · exact hdecode x x' hmod hb htail l hl

/-- Count an injective encoding with one weight `d`, the coordinates in `s`
of unit weight, and a fresh index used for the slack in the sum bound. -/
theorem code_bound {k h d L : ℕ} (hd : 0 < d) (s : Finset (Fin k)) (hs : s.card = k - 3)
    (e : Fin k) (he : e ∉ s) (b : Fin L → ℕ) (y : Fin L → Fin k → ℕ)
    (hc : ∀ m, d * b m + ∑ l ∈ s, y m l ≤ h)
    (hinj : ∀ m n, b m = b n → (∀ l ∈ s, y m l = y n l) → m = n) :
    L ≤ sliceCap d k h := by
  classical
  have hf : Set.MapsTo b ↑(univ : Finset (Fin L)) ↑(range (h / d + 1)) := by
    intro m _
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
    exact (Nat.le_add_right _ _).trans (hc m)
  have heq := card_eq_sum_card_fiberwise hf
  rw [card_fin] at heq
  rw [heq, sliceCap]
  apply sum_le_sum
  intro t _
  let f (m : Fin L) (l : Fin k) :=
    if l = e then h - d * t - ∑ i ∈ s, y m i else if l ∈ s then y m l else 0
  have hf' (m : Fin L) (l : Fin k) (hl : l ∈ s) : f m l = y m l := by
    have hne : l ≠ e := fun h => he (h ▸ hl)
    simp [f, hne, hl]
  have hmap : Set.MapsTo f ↑(univ.filter fun m => b m = t)
      ↑((insert e s).piAntidiag (h - d * t)) := by
    intro m hm
    have ht : b m = t := (mem_filter.mp hm).2
    apply mem_piAntidiag.mpr
    constructor
    · have hcost := hc m
      rw [ht] at hcost
      rw [sum_insert he, sum_congr rfl (hf' m)]
      have hfit : ∑ l ∈ s, y m l ≤ h - d * t := by omega
      simpa only [f, ↓reduceIte] using Nat.sub_add_cancel hfit
    · intro l hl
      by_contra hnot
      have hno : l ≠ e := fun h => hnot (mem_insert.mpr (Or.inl h))
      have hns : l ∉ s := fun h => hnot (mem_insert_of_mem h)
      exact hl (by simp [f, hno, hns])
  have hinjf : Set.InjOn f ↑(univ.filter fun m => b m = t) := by
    intro m hm n hn hmn
    apply hinj m n ((mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm)
    intro l hl
    rw [← hf' m l hl, ← hf' n l hl, hmn]
  have hcard := card_le_card_of_injOn f hmap hinjf
  rw [count, card_insert_of_notMem he, hs,
    show k - 3 + 1 + (h - d * t) - 1 = k - 3 + (h - d * t) by omega,
    ← Nat.choose_symm_add] at hcard
  exact hcard


end Nathanson19.Packing
