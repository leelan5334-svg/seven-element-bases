module

public import Quantitative

@[expose] public section

/-!
# Incorporating short additive equalities

A family of independent short equalities can be used as prescribed zero
rows. Complete it with adjacent differences, which have right hand side
one. The bound applies to the actual entries of the original extremal
basis. Related determinant estimates for the construction of integer
models appear in Shin, arXiv:2609.01690, §7.
-/

namespace Nathanson19

open Finset Matrix DifferenceDet

namespace Relations

variable {s r h : ℕ}

private theorem minor_product (w : Fin (s+1) → ℕ) (I : Finset (Fin (s+1)))
    (hh : 0 < h) (hw : ∀ i ∉ I, w i = h) (i : Fin (s+1)) (hi : i ∉ I) :
    (∏ l : Fin s, (w (i.succAbove l) : ℤ)) =
      (∏ l ∈ I, (w l : ℤ)) * (h : ℤ)^(s+1-I.card-1) := by
  have hpos : 0 < Iᶜ.card := card_pos.mpr ⟨i, mem_compl.mpr hi⟩
  have hcomp : Iᶜ.card = s + 1 - I.card := by rw [card_compl, Fintype.card_fin]
  have ht : (∏ l ∈ Iᶜ, (w l : ℤ)) = (h : ℤ)^Iᶜ.card := by
    rw [← prod_const]
    exact prod_congr rfl fun j hj => by rw [hw j (mem_compl.mp hj)]
  have he := prod_mul_prod_compl I (fun l => (w l : ℤ))
  rw [ht, Fin.prod_univ_succAbove _ i, hw i hi] at he
  apply mul_left_cancel₀ (show (h : ℤ) ≠ 0 by omega)
  rw [← he, ← hcomp]
  nth_rw 1 [show Iᶜ.card = Iᶜ.card - 1 + 1 by omega]
  rw [pow_succ]
  ring

/-- Only the rows with unit right hand side enter the cofactor sum. -/
theorem mixed_bound (A : Square s) (z : Fin s → ℤ) (w : Fin s → ℕ)
    (I : Finset (Fin s)) (hh : 0 < h) (hd : A.det ≠ 0)
    (hc : ∀ i, Cost (w i) (A i)) (hz : ∀ i ∈ I, A.mulVec z i = 0)
    (ho : ∀ i ∉ I, A.mulVec z i = 1 ∧ w i = h) (j : Fin s) :
    |z j| ≤ ((s - I.card : ℕ) : ℤ) * ((∏ i ∈ I, (w i : ℤ)) * (h : ℤ)^(s-I.card-1)) := by
  cases s with
  | zero => exact Fin.elim0 j
  | succ s =>
    let P := (∏ i ∈ I, (w i : ℤ)) * (h : ℤ)^(s+1-I.card-1)
    have he : A.cramer (A.mulVec z) = A.det • z := by
      rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
        Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hu := congrFun he j
    rw [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at hu
    apply (le_mul_of_one_le_left (abs_nonneg (z j)) (Int.one_le_abs hd)).trans
    rw [← abs_mul, ← hu, Matrix.det_succ_column _ j]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i : Fin (s+1), if i ∈ I then 0 else P := by
        apply sum_le_sum
        intro i _
        rw [Matrix.updateCol_self]
        by_cases hi : i ∈ I
        · simp [hi, hz i hi]
        have heq : (A.updateCol j (A.mulVec z)).submatrix i.succAbove j.succAbove =
            A.submatrix i.succAbove j.succAbove := by
          ext a b
          simp only [Matrix.submatrix_apply, Matrix.updateCol_ne (Fin.succAbove_ne j b)]
        rw [ite_eq_right hi, (ho i hi).1, mul_one, abs_mul, abs_neg_one_pow, one_mul, heq]
        have hb := det_bound_minor A w hc i j
        rw [minor_product w I hh (fun l hl => (ho l hl).2) i hi] at hb
        exact hb
      _ = _ := by
        rw [Finset.sum_ite]
        simp only [sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
        have eq : (univ.filter fun i => i ∉ I) = Iᶜ := by ext; simp
        rw [eq, card_compl, Fintype.card_fin]

/-- Prescribe any independent family of homogeneous rows and complete
it with rows of unit right hand side. -/
theorem complete_bound {ι : Type} [Finite ι] (z : Fin s → ℤ)
    (E : Fin r → Fin s → ℤ) (d : Fin r → ℕ) (v : ι → Fin s → ℤ)
    (hh : 0 < h) (hi : LinearIndependent ℤ E)
    (he : ∀ i, Cost (d i) (E i)) (hez : ∀ i, E i ⬝ᵥ z = 0)
    (hc : ∀ i, Cost h (v i)) (ho : ∀ i, v i ⬝ᵥ z = 1)
    (hk : ∀ w : Fin s → ℤ, (∀ i, v i ⬝ᵥ w = 0) → w = 0) (j : Fin s) :
    |z j| ≤ ((s - r : ℕ) : ℤ) * ((∏ i, (d i : ℤ)) * (h : ℤ)^(s-r-1)) := by
  classical
  let u : Fin r ⊕ ι → Fin s → ℤ := Sum.elim E v
  have hu : LinearIndepOn ℤ u (Set.range (Sum.inl : Fin r → Fin r ⊕ ι)) :=
    (linearIndepOn_range_iff Sum.inl_injective u).mpr hi
  obtain ⟨e, hdet, hin, hmem⟩ := Adjacent.select_rows_with u _ hu
    (fun w hw => hk w fun i => hw (Sum.inr i))
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice
    (fun i : Fin r => show ∃ j, e j = Sum.inl i from hmem (Set.mem_range_self i))
  have hfinj : Function.Injective f := by
    intro a b hab
    exact Sum.inl.inj ((hf a).symm.trans ((congrArg e hab).trans (hf b)))
  let I := univ.image f
  let w := fun i => Sum.elim d (fun _ : ι => h) (e i)
  let A : Square s := Matrix.of fun i => u (e i)
  have hcost (i : Fin s) : Cost (w i) (A i) := by
    change Cost (Sum.elim d (fun _ : ι => h) (e i)) (u (e i))
    cases e i with
    | inl a => exact he a
    | inr b => exact hc b
  have hzero (i : Fin s) (hi : i ∈ I) : A.mulVec z i = 0 := by
    obtain ⟨l, _, rfl⟩ := mem_image.mp hi
    change u (e (f l)) ⬝ᵥ z = 0
    rw [hf]
    exact hez l
  have hone (i : Fin s) (hi : i ∉ I) : A.mulVec z i = 1 ∧ w i = h := by
    change u (e i) ⬝ᵥ z = 1 ∧ Sum.elim d (fun _ : ι => h) (e i) = h
    cases hcase : e i with
    | inr b => exact ⟨ho b, rfl⟩
    | inl a =>
      exact False.elim (hi (mem_image.mpr ⟨a, mem_univ _, hin ((hf a).trans hcase.symm)⟩))
  have heq : I.card = r := by rw [show I = univ.image f by rfl,
    card_image_of_injective _ hfinj, card_univ, Fintype.card_fin]
  have hprod : (∏ i ∈ I, (w i : ℤ)) = ∏ l, (d l : ℤ) := by
    unfold I
    rw [prod_image hfinj.injOn]
    exact prod_congr rfl fun l _ => by simp [w, hf]
  have hb := mixed_bound A z w I hh hdet hcost hzero hone j
  rw [heq, hprod] at hb
  exact hb

end Relations

/-- A rank-sensitive diameter estimate for an actual extremal tuple.
Its final coordinate is an arbitrary basepoint. The given independent
rows can be any deleted-coordinate balanced additive equalities. -/
theorem relation_bound {s r h : ℕ} (hh : 0 < h) (hb : BoundedDiametersOf (s + 1) h)
    (a : Fin (s + 1) → ℤ) (ha : ExtremalOf (s + 1) h (univ.image a))
    (E : Fin r → Fin s → ℤ) (d : Fin r → ℕ) (hi : LinearIndependent ℤ E)
    (he : ∀ i, Cost (d i) (E i))
    (hez : ∀ i, E i ⬝ᵥ (fun j => a j.castSucc - a (Fin.last s)) = 0) (j : Fin s) :
    |a j.castSucc - a (Fin.last s)| ≤
      ((s - r : ℕ) : ℤ) * ((∏ i, (d i : ℤ)) * (h : ℤ)^(s-r-1)) := by
  obtain ⟨_, L, hp, hc, hm⟩ := ha
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hp)
  obtain ⟨x, hx⟩ := Classical.axiomOfChoice (fun m : Fin (t + 1) =>
    counts_of_mem_sums a (hc m.val m.isLt))
  have hw (m) := (hx m).1
  have hv (m) := (hx m).2
  have htrim (m : Fin (t + 1)) : (∑ l : Fin s, x m l.castSucc) ≤ h := by
    have hsum := hw m
    rw [Fin.sum_univ_castSucc] at hsum
    omega
  have hcost (i : Fin t) : Cost h (Adjacent.step x i) :=
    ⟨_, _, htrim i.succ, htrim i.castSucc, fun _ => rfl⟩
  exact Relations.complete_bound _ E d (Adjacent.step x) hh hi he hez hcost
    (Adjacent.step_one a x rfl hw hv)
    (Adjacent.step_kernel hh a x hw hv hm (isEmpty_flatPattern_of_bounded hh hb)) j

end Nathanson19
