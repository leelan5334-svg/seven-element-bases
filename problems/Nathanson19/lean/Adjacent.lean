module

public import Rigidity
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Adjacent representation differences

Choose any denomination as basepoint. The successive differences in the
representation counts have trivial integral kernel when no flat pattern
exists. A maximal independent family among their rows is square, without
passing to a field. The resulting linear system has all right-hand sides 1.
-/

namespace Nathanson19

open Finset Matrix

variable {k h L : ℕ} {A : Finset ℤ} {y : ℤ}

/-- A nontrivial direction produces extremal sets of arbitrarily large
diameter, by translating in that direction. -/
theorem isEmpty_flatPattern_of_bounded (hh : 0 < h) (hb : BoundedDiametersOf k h) :
    IsEmpty (FlatPattern k h L) := by
  obtain ⟨D, hD⟩ := hb
  constructor
  intro P
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := P.mixed hh
  let N := (D : ℤ) + (P.a i - P.a j).natAbs + 1
  let b := fun t => P.a t + P.u t * N
  have hsol (m : Fin L) : ∑ t, (P.x m t : ℤ) * b t = (m.val : ℤ) := by
    unfold b
    simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, P.value, P.flat, zero_mul,
      add_zero]
  have hext : ExtremalOf k h (univ.image b) :=
    ⟨by rw [card_image_of_injective _ (P.solution_injective hh b hsol), card_fin],
      L, P.pos, P.solution_covers b hsol, P.maximal⟩
  have hd := hD _ hext (b j) (mem_image_of_mem b (mem_univ j))
    (b i) (mem_image_of_mem b (mem_univ i))
  have hp : 0 ≤ N := by unfold N; omega
  have hle : N ≤ (P.u j - P.u i) * N := by
    have hstep := Int.mul_le_mul_of_nonneg_right
      (show 1 ≤ P.u j - P.u i by omega) hp
    simpa only [one_mul] using hstep
  rw [sub_mul] at hle
  unfold b at hd
  unfold N at *
  omega

namespace Adjacent

/-- Extract a nonsingular square submatrix from a family with trivial
integral kernel. A nonzero multiple of every omitted row is in the span
of a maximal independent subfamily, so its kernel is still trivial. -/
theorem select_rows_with {ι : Type*} [Finite ι] (v : ι → Fin k → ℤ)
    (I : Set ι) (hI : LinearIndepOn ℤ v I)
    (hker : ∀ w : Fin k → ℤ, (∀ i, v i ⬝ᵥ w = 0) → w = 0) :
    ∃ e : Fin k → ι, (Matrix.of (fun i => v (e i))).det ≠ 0 ∧
      Function.Injective e ∧ I ⊆ Set.range e := by
  classical
  let candidates := {s : Set ι | I ⊆ s ∧ LinearIndepOn ℤ v s}
  have hne : candidates.Nonempty := ⟨I, Set.Subset.rfl, hI⟩
  obtain ⟨s, ⟨hIs, hind⟩, hm⟩ :=
    Set.Finite.exists_maximalFor id candidates (Set.toFinite _) hne
  have hmax (i : ι) (hi : i ∉ s) :
      ∃ a : ℤ, a ≠ 0 ∧ a • v i ∈ Submodule.span ℤ (v '' s) := by
    by_contra! hn
    have hin : LinearIndepOn ℤ v (insert i s) := by
      apply hind.insert'
      intro r hr
      by_contra hne'
      exact hn r hne' hr
    have he : insert i s ⊆ s := hm (j := insert i s)
      ⟨hIs.trans (Set.subset_insert _ _), hin⟩ (Set.subset_insert _ _)
    exact hi (he (Set.mem_insert _ _))
  let _ : Fintype s := Fintype.ofFinite s
  let M : Matrix s (Fin k) ℤ := Matrix.of (fun i => v i.val)
  have hrow : LinearIndependent ℤ M.row := hind
  have hlow : Fintype.card s ≤ Fintype.card (Fin k) :=
    card_le_of_injective ℤ M.vecMulLinear (Matrix.vecMul_injective_iff.mpr hrow)
  have hinj : Function.Injective M.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    have hsub (i : s) : v i.val ⬝ᵥ w = 0 := congrFun hw i
    have hspan (x : Fin k → ℤ) (hx : x ∈ Submodule.span ℤ (v '' s)) :
        x ⬝ᵥ w = 0 := by
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, hi, rfl⟩ := hx
        exact hsub ⟨i, hi⟩
      | zero => exact zero_dotProduct _
      | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
      | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
    apply hker
    intro i
    by_cases hi : i ∈ s
    · exact hsub ⟨i, hi⟩
    obtain ⟨a, ha, hx⟩ := hmax i hi
    have hmul := hspan _ hx
    rw [smul_dotProduct, smul_eq_mul] at hmul
    exact (Int.mul_eq_zero.mp hmul).resolve_left ha
  have hupp := card_le_of_injective ℤ M.mulVecLin hinj
  have heq : Fintype.card s = k := (Nat.le_antisymm hlow hupp).trans (Fintype.card_fin _)
  let e := (Fintype.equivFinOfCardEq heq).symm
  refine ⟨fun i => (e i).val, ?_, Subtype.val_injective.comp e.injective, ?_⟩
  · apply Matrix.nonsingular_iff_det_ne_zero.mp
    apply Matrix.Nonsingular.of_linearIndependent_row
    exact hrow.comp e e.injective
  · intro i hi
    exact ⟨e.symm ⟨i, hIs hi⟩, by simp⟩

theorem select_rows {ι : Type*} [Finite ι] (v : ι → Fin k → ℤ)
    (hker : ∀ w : Fin k → ℤ, (∀ i, v i ⬝ᵥ w = 0) → w = 0) :
    ∃ e : Fin k → ι, (Matrix.of (fun i => v (e i))).det ≠ 0 := by
  obtain ⟨e, hd, _⟩ := select_rows_with v ∅ (by simp) hker
  exact ⟨e, hd⟩

/-- Enumerate a set, placing the user-selected basepoint last. -/
private theorem enumerate_last (hcard : A.card = k + 1) (hy : y ∈ A) :
    ∃ a : Fin (k + 1) → ℤ, univ.image a = A ∧ a (Fin.last k) = y := by
  have hs : (A.erase y).card = k := by rw [card_erase_of_mem hy, hcard]; omega
  let e := (Finset.equivFinOfCardEq hs).symm
  let a : Fin (k + 1) → ℤ := Fin.snoc (fun i => (e i).val) y
  refine ⟨a, ?_, by simp [a]⟩
  ext b
  constructor
  · intro hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    cases i using Fin.lastCases with
    | last => simpa only [a, Fin.snoc_last] using hy
    | cast t => simpa only [a, Fin.snoc_castSucc] using (mem_erase.mp (e t).property).2
  · intro hb
    by_cases he : b = y
    · exact mem_image.mpr ⟨Fin.last k, mem_univ _, by simp [a, he]⟩
    · let i := e.symm ⟨b, mem_erase.mpr ⟨he, hb⟩⟩
      exact mem_image.mpr ⟨i.castSucc, mem_univ _, by simp [a, i]⟩

variable {t : ℕ}

/-- The last coordinate is omitted because the total number of terms is fixed. -/
def step (x : Fin (t + 1) → Fin (k + 1) → ℕ) (m : Fin t) (j : Fin k) : ℤ :=
  (x m.succ j.castSucc : ℤ) - x m.castSucc j.castSucc

private theorem step_dot (x : Fin (t + 1) → Fin (k + 1) → ℕ)
    (w : Fin (k + 1) → ℤ) (hw : w (Fin.last k) = 0) (m : Fin t) :
    step x m ⬝ᵥ (fun i => w i.castSucc) =
      (∑ i, (x m.succ i : ℤ) * w i) - ∑ i, (x m.castSucc i : ℤ) * w i := by
  rw [Fin.sum_univ_castSucc (fun i => (x m.succ i : ℤ) * w i),
    Fin.sum_univ_castSucc (fun i => (x m.castSucc i : ℤ) * w i)]
  simp only [dotProduct, step, sub_mul, sum_sub_distrib, hw, mul_zero, add_zero]

theorem step_one (a : Fin (k + 1) → ℤ) (x : Fin (t + 1) → Fin (k + 1) → ℕ)
    (ha : a (Fin.last k) = y) (hw : ∀ m, ∑ i, x m i = h)
    (hv : ∀ m, ∑ i, (x m i : ℤ) * a i = (m.val : ℤ)) (m : Fin t) :
    step x m ⬝ᵥ (fun i => a i.castSucc - y) = 1 := by
  let z := fun i => a i - y
  have hz : z (Fin.last k) = 0 := by simp [z, ha]
  have hs (l : Fin (t + 1)) : ∑ i, (x l i : ℤ) * z i = (l.val : ℤ) - (h : ℤ) * y := by
    simp only [z, mul_sub, sum_sub_distrib, hv, ← sum_mul, ← Nat.cast_sum, hw]
  change step x m ⬝ᵥ (fun i => z i.castSucc) = 1
  rw [step_dot x z hz, hs, hs, Fin.val_succ, Fin.val_castSucc]
  omega

/-- If all adjacent differences annihilate `w`, the full coefficient vectors
with an appended zero in the missing position have constant dot product `c`.
Replacing the weight vector by `h w - c 1` makes this dot product zero while
retaining an integer vector. -/
theorem step_kernel (hh : 0 < h) (a : Fin (k + 1) → ℤ)
    (x : Fin (t + 1) → Fin (k + 1) → ℕ)
    (hw : ∀ m, ∑ i, x m i = h) (hv : ∀ m, ∑ i, (x m i : ℤ) * a i = (m.val : ℤ))
    (hmax : ∀ C : Finset ℤ, C.card = k + 1 → ¬ Covers C h (t + 1 + 1))
    (hf : IsEmpty (FlatPattern (k + 1) h (t + 1))) :
    ∀ w : Fin k → ℤ, (∀ m, step x m ⬝ᵥ w = 0) → w = 0 := by
  intro w hw'
  let W : Fin (k + 1) → ℤ := Fin.snoc w 0
  let T := fun m => ∑ i, (x m i : ℤ) * W i
  have hT (m : Fin (t + 1)) : T m = T 0 := by
    induction m using Fin.induction with
    | zero => rfl
    | succ i ih =>
      apply Eq.trans _ ih
      apply sub_eq_zero.mp
      unfold T
      rw [← step_dot x W (by simp [W])]
      simpa only [W, Fin.snoc_castSucc] using hw' i
  let u := fun i => W i * (h : ℤ) - T 0
  have hflat (m : Fin (t + 1)) : ∑ i, (x m i : ℤ) * u i = 0 := by
    calc
      _ = T m * (h : ℤ) - (h : ℤ) * T 0 := by
        unfold u
        simp only [mul_sub, ← mul_assoc, sum_sub_distrib, ← sum_mul, ← Nat.cast_sum, hw]
        rfl
      _ = 0 := by rw [hT]; ring
  have hu (i : Fin (k + 1)) : u i = 0 := by
    by_contra hne
    exact hf.false {
      a := a
      u := u
      x := x
      pos := Nat.succ_pos _
      weight := hw
      value := hv
      flat := hflat
      nonzero := ⟨i, hne⟩
      maximal := hmax
    }
  have hzero : T 0 = 0 := by simpa [u, W] using hu (Fin.last k)
  funext i
  have hi : w i * (h : ℤ) = 0 := by
    simpa only [u, W, Fin.snoc_castSucc, hzero, sub_zero] using hu i.castSucc
  exact (Int.mul_eq_zero.mp hi).resolve_right (by omega)

end Adjacent

/-- With no flat pattern, successive representation differences contain a
nonsingular square system determining all differences from any chosen `y`. -/
theorem adjacent_matrix (hh : 0 < h) (hcard : A.card = k + 1) (hp : 0 < L)
    (hc : Covers A h L)
    (hmax : ∀ C : Finset ℤ, C.card = k + 1 → ¬ Covers C h (L + 1))
    (hf : IsEmpty (FlatPattern (k + 1) h L)) (hy : y ∈ A) :
    ∃ (B : Matrix (Fin k) (Fin k) ℤ) (z : Fin k → ℤ),
      B.det ≠ 0 ∧ B.mulVec z = (fun _ => 1) ∧
      (∀ i, ∃ p q : Fin k → ℕ, (∑ j, p j) ≤ h ∧ (∑ j, q j) ≤ h ∧
        ∀ j, B i j = (p j : ℤ) - q j) ∧
      ∀ b ∈ A, b ≠ y → ∃ i, z i = b - y := by
  classical
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hp)
  obtain ⟨a, ha, hlast⟩ := Adjacent.enumerate_last hcard hy
  have hcov (m : Fin (t + 1)) : (m.val : ℤ) ∈ sums (univ.image a) h := by
    rw [ha]
    exact hc m.val m.isLt
  obtain ⟨x, hx⟩ := Classical.axiomOfChoice (fun m => counts_of_mem_sums a (hcov m))
  have hw (m) := (hx m).1
  have hv (m) := (hx m).2
  obtain ⟨e, hdet⟩ := Adjacent.select_rows (Adjacent.step x)
    (Adjacent.step_kernel hh a x hw hv hmax hf)
  let z := fun i : Fin k => a i.castSucc - y
  have htrim (m : Fin (t + 1)) : (∑ j : Fin k, x m j.castSucc) ≤ h := by
    have hsum := hw m
    rw [Fin.sum_univ_castSucc] at hsum
    omega
  refine ⟨Matrix.of (fun i => Adjacent.step x (e i)), z, hdet, ?_, ?_, ?_⟩
  · funext i
    exact Adjacent.step_one a x hlast hw hv (e i)
  · intro i
    exact ⟨fun j => x (e i).succ j.castSucc, fun j => x (e i).castSucc j.castSucc,
      htrim _, htrim _, fun _ => rfl⟩
  · intro b hb hby
    rw [← ha] at hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    cases i using Fin.lastCases with
    | last => exact False.elim (hby hlast)
    | cast i => exact ⟨i, rfl⟩


end Nathanson19
