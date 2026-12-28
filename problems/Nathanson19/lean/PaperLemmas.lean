module

public import Specification

@[expose] public section

/-!
Interfaces to the precise statements used in the paper. In particular there
is no flatness hypothesis in the block lemma, no unexplained length hypothesis
in the counting statements, and the closed-interval optimum is used below.
-/

namespace Nathanson19.Original

open Finset Matrix DifferenceDet
variable {k h L s r : ℕ}

private theorem flat_length (P : FlatPattern k h L) (hk : 2 ≤ k) : h ≤ L := by
  obtain ⟨A, _, ha, hc⟩ := HasInterval.radix 1 h
  simp only [one_mul, pow_one] at hc
  have he := P.lower_bound (ha.trans hk) hc
  omega

/-- Lemma 2 for an arbitrary extremal choice of rows, with no assumed direction. -/
theorem block_lemma (hk : 2 ≤ k) (hh : 0 < h) (hp : 0 < L)
    (a : Fin k → ℤ) (x : Fin L → Fin k → ℕ)
    (hw : ∀ m, ∑ i, x m i = h)
    (hv : ∀ m, ∑ i, (x m i : ℤ) * a i = (m.val : ℤ))
    (hm : ∀ B : Finset ℤ, B.card = k → ¬ Covers B h (L + 1))
    (I : Finset (Fin k)) (hi : I.Nonempty) (ho : Iᶜ.Nonempty) (n : ℕ) :
    ¬ ∀ m, ∑ i ∈ I, x m i = n := by
  intro fixed
  let u (i : Fin k) : ℤ := (if i ∈ I then (h : ℤ) else 0) - n
  have nz : ∃ i, u i ≠ 0 := by
    obtain ⟨i, hii⟩ := hi
    obtain ⟨j, hjj⟩ := ho
    have hj := mem_compl.mp hjj
    by_cases he : n = 0
    · exact ⟨i, by simp [u, hii, he, Nat.ne_of_gt hh]⟩
    · exact ⟨j, by simp [u, hj, he]⟩
  have hz (m : Fin L) : ∑ i, (x m i : ℤ) * u i = 0 := by
    have hx : ∑ i, (x m i : ℤ) = h := by exact_mod_cast hw m
    have hxI : ∑ i ∈ I, (x m i : ℤ) = n := by exact_mod_cast fixed m
    simp only [u, mul_sub, mul_ite, mul_zero, sum_sub_distrib, sum_ite_mem,
      univ_inter, ← sum_mul, hx, hxI]
    ring
  let P : FlatPattern k h L := ⟨a, u, x, hp, hw, hv, hz, nz, hm⟩
  exact P.no_constant_block hh (flat_length P hk) I hi ho n fixed

/-- Propositions 3 and 9 with the binomial coefficients as printed. -/
theorem packing_formulas (P : FlatPattern k h L) (hk : 3 ≤ k) (hh : 0 < h) :
    2 * L ≤ (h+k-2).choose (k-2) + (h+k-3).choose (k-3) ∧
    L ≤ ∑ j ∈ range (h/3+1), (h-3*j+k-3).choose (k-3) := by
  have hl := flat_length P (by omega)
  constructor
  · have he := P.packing_bound hh hl
    unfold pairCap at he
    rw [show k - 1 + h - 1 = h + (k-2) by omega, Nat.choose_symm_add,
      show k - 2 + h - 1 = h + (k-3) by omega, Nat.choose_symm_add] at he
    rwa [show h+k-2 = h+(k-2) by omega, show h+k-3 = h+(k-3) by omega]
  · have he := P.sharp_bound hk hh hl
    apply he.trans
    unfold sliceCap
    apply le_of_eq
    exact sum_congr rfl (fun j _ => by rw [show k-3+(h-3*j) = h-3*j+k-3 by omega])

/-- Proposition 4. The first missing index of any optimum is larger than B(h). -/
theorem seven_threshold (hh : 2 ≤ h) :
    ((h+1)*(h+2)*(h+3)*(h+4)*(h+10)) / 240 < endpoint 7 h + 1 := by
  obtain ⟨B, hb, hB⟩ := endpoint_exists (h := h) (by decide : 0 < 7)
  have he : ExtremalOf 7 h B := best_iff.mp ⟨hb, hB⟩
  obtain ⟨N, hi, _, ht⟩ := seven_interval h hh
  have hc := he.at_least hi
  have hu : N ≤ endpoint 7 h + 1 := by
    by_contra le
    have hx := endpoint_max (k := 7) (h := h) (n := endpoint 7 h + 1)
      ⟨B, hb, through_iff.mpr (hc.restrict (by omega))⟩
    omega
  unfold capacityPolynomial at ht
  omega

/-- Deleting the last column preserves independence of zero-sum rows. -/
private theorem independent_deleted (E : Fin r → Fin (s+1) → ℤ)
    (hi : LinearIndependent ℤ E) (hz : ∀ i, ∑ j, E i j = 0) :
    LinearIndependent ℤ (fun i (j : Fin s) => E i j.castSucc) := by
  rw [Fintype.linearIndependent_iff] at hi ⊢
  intro g hg
  have eq (j : Fin s) : ∑ i, g i * E i j.castSucc = 0 := by
    have q := congrFun hg j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using q
  have eqL : ∑ i, g i * E i (Fin.last s) = 0 := by
    have q : (∑ j : Fin (s+1), ∑ i, g i * E i j) = 0 := by
      rw [sum_comm]
      simp only [← mul_sum, hz, mul_zero, sum_const_zero]
    rw [Fin.sum_univ_castSucc] at q
    simpa only [eq, sum_const_zero, zero_add] using q
  apply hi
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  cases j using Fin.lastCases with
  | last => exact eqL
  | cast t => exact eq t

/-- The total positive mass of a signed row, after cancellations. -/
def positiveMass (v : Fin (s+1) → ℤ) : ℕ := ∑ j, (v j).toNat

private theorem cost_deleted (v : Fin (s+1) → ℤ) (hz : ∑ j, v j = 0) :
    Cost (positiveMass v) (fun j : Fin s => v j.castSucc) := by
  have hd (j : Fin (s+1)) : ((v j).toNat : ℤ) - (-v j).toNat = v j := by omega
  have hn : ∑ j, (-v j).toNat = positiveMass v := by
    have he : (∑ j, (((v j).toNat : ℤ) - ((-v j).toNat : ℤ))) = 0 := by
      simp only [hd, hz]
    rw [sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum] at he
    unfold positiveMass
    omega
  refine ⟨fun j => (v j.castSucc).toNat, fun j => (-v j.castSucc).toNat, ?_, ?_,
    fun j => (hd _).symm⟩
  · unfold positiveMass
    rw [Fin.sum_univ_castSucc]
    exact Nat.le_add_right _ _
  · rw [← hn, Fin.sum_univ_castSucc]
    exact Nat.le_add_right _ _

/-- Proposition 7 with full balanced relations and the basepoint at the minimum.
The last-coordinate convention merely specifies how the tuple is enumerated. -/
theorem full_relations (hs : 0 < s) (hh : 0 < h) (hf : (spectrum (s+1) h).Finite)
    (a : Fin (s+1) → ℤ) (ha : best (s+1) h (univ.image a))
    (hmin : ∀ i, a (Fin.last s) ≤ a i)
    (E : Fin r → Fin (s+1) → ℤ) (hi : LinearIndependent ℤ E)
    (hz : ∀ i, ∑ j, E i j = 0) (hv : ∀ i, ∑ j, E i j * a j = 0) :
    r ≤ s - 1 ∧ diameter (univ.image a) ≤
      (s-r) * h^(s-r-1) * ∏ i, positiveMass (E i) := by
  let A := univ.image a
  have hA : A.Nonempty := ⟨a (Fin.last s), mem_image_of_mem _ (mem_univ _)⟩
  have hcard : A.card = s+1 := ha.1
  have mn : A.min' hA = a (Fin.last s) := by
    apply le_antisymm (A.min'_le _ (mem_image_of_mem _ (mem_univ _)))
    obtain ⟨j, _, he⟩ := mem_image.mp (A.min'_mem hA)
    exact (hmin j).trans_eq he
  have sep : A.min' hA < A.max' hA := by
    by_contra ht
    have hsub : A ⊆ {A.min' hA} := by
      intro z hz'
      rw [mem_singleton]
      exact le_antisymm ((A.le_max' _ hz').trans (le_of_not_gt ht)) (A.min'_le _ hz')
    have := card_le_card hsub
    rw [card_singleton, hcard] at this
    omega
  obtain ⟨t, _, ht⟩ := mem_image.mp (A.max'_mem hA)
  obtain ⟨j, hj⟩ : ∃ j : Fin s, a j.castSucc = A.max' hA := by
    cases t using Fin.lastCases with
    | last => exact False.elim ((ne_of_lt sep) (mn.trans ht))
    | cast i => exact ⟨i, ht⟩
  have he (i : Fin r) :
      (fun j : Fin s => E i j.castSucc) ⬝ᵥ (fun j => a j.castSucc - a (Fin.last s)) = 0 := by
    have full : ∑ j, E i j * (a j - a (Fin.last s)) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hz i, hv i, zero_mul, sub_self]
    rw [Fin.sum_univ_castSucc] at full
    simpa only [dotProduct, sub_self, mul_zero, add_zero] using full
  have hu := relation_bound hh ((finite_iff (Nat.succ_pos s)).mp hf) a (best_iff.mp ha)
    _ (fun i => positiveMass (E i)) (independent_deleted E hi hz)
    (fun i => cost_deleted _ (hz i)) he j
  rw [hj, ← mn, abs_of_pos (sub_pos.mpr sep)] at hu
  have hr : r ≤ s - 1 := by
    by_contra hbad
    rw [show s-r = 0 by omega, Nat.cast_zero, zero_mul] at hu
    omega
  refine ⟨hr, ?_⟩
  change diameter A ≤ _
  rw [diameter, dite_eq_left hA]
  have hh' : A.max' hA - A.min' hA ≤
      (((s-r) * h^(s-r-1) * ∏ i, positiveMass (E i) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod]
    exact hu.trans_eq (by ring)
  omega

/-- An explicit form of the uniform lower order of growth. -/
theorem uniform_lower (hs : 0 < s) (hh : 0 < h) {d : ℕ}
    (hd : d ∈ spectrum (s+1) h) : h^(s-1) < 2*s^s*d := by
  obtain ⟨A, ha, rfl⟩ := (mem_spectrum (Nat.succ_pos s)).mp hd
  have hA : A.Nonempty := card_pos.mp (by rw [ha.1]; omega)
  have hpos : 0 < diameter A := by
    by_contra bad
    have hsub : A ⊆ {A.min' hA} := by
      intro x hx
      rw [mem_singleton]
      have := sub_le_diameter hx (A.min'_mem hA)
      have := A.min'_le x hx
      omega
    have hle := card_le_card hsub
    rw [card_singleton, ha.1] at hle
    omega
  have hmul : 0 < h * diameter A := Nat.mul_pos hh hpos
  have hl := diameter_lower ha
  apply Nat.lt_of_mul_lt_mul_left (a := h)
  calc
    _ = h^s := by rw [← pow_succ', Nat.sub_add_cancel hs]
    _ < (s * (h / s + 1))^s := Nat.pow_lt_pow_left (Nat.lt_mul_div_succ h hs) hs.ne'
    _ = s^s * (h / s + 1)^s := mul_pow _ _ _
    _ ≤ s^s * (2 * (h * diameter A)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

theorem seven_scale (hh : 2 ≤ h) {d : ℕ} (hd : d ∈ spectrum 7 h) :
    h^5 < 93312*d ∧ d ≤ 6*h^5 := by
  exact ⟨uniform_lower (s := 6) (by decide) (by omega) hd,
    ((seven_original h hh).2.2.2.2 d hd).2⟩

end Nathanson19.Original

#print axioms Nathanson19.Original.block_lemma
#print axioms Nathanson19.Original.packing_formulas
#print axioms Nathanson19.Original.seven_threshold
#print axioms Nathanson19.Original.full_relations
#print axioms Nathanson19.Original.uniform_lower
#print axioms Nathanson19.Original.seven_scale
#check Nathanson19.Original.seven_scale
#check Nathanson19.Original.block_lemma
#check Nathanson19.Original.packing_formulas
#check Nathanson19.Original.seven_threshold
#check Nathanson19.Original.full_relations
