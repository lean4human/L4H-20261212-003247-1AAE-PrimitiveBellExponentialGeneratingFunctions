import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace PrimitiveBell

theorem det_row_expansion {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    A.det = ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A i (σ i) := by
  rw [←Matrix.det_transpose, Matrix.det_apply']
  rfl

theorem det_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ} {x : ℝ}
    (h : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) x) :
    HasDerivAt (fun t => (A t).det) (∑ i, ((A x).updateRow i (B i)).det) x := by
  simp_rw [det_row_expansion]
  have hd := HasDerivAt.fun_sum
    (u := (Finset.univ : Finset (Equiv.Perm ι))) fun σ _ =>
    (HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset ι)) fun i _ => h i (σ i)).const_mul
      (((Equiv.Perm.sign σ : ℤ) : ℝ))
  convert hd using 1
  simp_rw [smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  rw [Matrix.updateRow_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hj)]

theorem cyclic_row_derivative_zero {n : ℕ} (hn : 0 < n)
    {A : ℝ → Matrix (Fin (n+1)) (Fin (n+1)) ℝ} {x c : ℝ}
    (hstep : ∀ (i : Fin n) j, HasDerivAt (fun t => A t i.castSucc j) (A x i.succ j) x)
    (hlast : ∀ j, HasDerivAt (fun t => A t (Fin.last n) j) (c * A x 0 j) x) :
    HasDerivAt (fun t => (A t).det) 0 x := by
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    fun i => Fin.lastCases (c • A x 0) (fun j => A x j.succ) i
  have hd (i j : Fin (n+1)) : HasDerivAt (fun t => A t i j) (B i j) x := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simpa [B, Pi.smul_apply, smul_eq_mul] using hlast j
    · simpa [B] using hstep k j
  have hz (i : Fin (n+1)) : ((A x).updateRow i (B i)).det=0 := by
    refine Fin.lastCases ?_ (fun k => ?_) i
    · rw [show B (Fin.last n) = c • A x 0 by simp [B],Matrix.det_updateRow_smul,
        Matrix.det_updateRow_eq_zero (show (0:Fin (n+1))≠Fin.last n by
          intro he
          have hv := congrArg Fin.val he
          simp at hv
          omega),mul_zero]
    · rw [show B k.castSucc = A x k.succ by simp [B]]
      exact Matrix.det_updateRow_eq_zero (by intro he; have hv := congrArg Fin.val he; simp at hv)
  simpa [hz] using det_hasDerivAt hd

end PrimitiveBell
