import Wronskian
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.LinearAlgebra.Matrix.Adjugate

open Complex
open scoped Matrix

namespace PrimitiveBell

noncomputable section

def weight (m : ℕ) (r j : Fin m) : ℝ :=
  ((wronskian m 0).updateCol j (fun i => if i = r then 1 else 0)).det / (wronskian m 0).det

def generatingJet (m : ℕ) (r : Fin m) (i : ℕ) (z : ℂ) : ℂ :=
  ∑ j : Fin m, (weight m r j : ℂ) * jet m i j.val z

lemma re_generatingJet (m : ℕ) (r : Fin m) (i : ℕ) (x : ℝ) :
    (generatingJet m r i x).re = ∑ j : Fin m, weight m r j * (jet m i j.val x).re := by
  simp [generatingJet, Complex.re_sum]

lemma hasDerivAt_generatingJet {m : ℕ} (hm : 2 ≤ m) (r : Fin m) (i : ℕ) (z : ℂ) :
    HasDerivAt (generatingJet m r i) (generatingJet m r (i + 1) z) z :=
  HasDerivAt.fun_sum fun j _ => (hasDerivAt_jet hm i j.val z).const_mul _

lemma iteratedDeriv_generatingJet {m : ℕ} (hm : 2 ≤ m) (r : Fin m) (i : ℕ) :
    iteratedDeriv i (generatingJet m r 0) = generatingJet m r i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    exact (hasDerivAt_generatingJet hm r i z).deriv

lemma generatingJet_initial {m : ℕ} (hm : 2 ≤ m) (r : Fin m) (i : Fin m) :
    (generatingJet m r i.val 0).re = if i = r then 1 else 0 := by
  let A := wronskian m 0
  let b : Fin m → ℝ := fun j => if j = r then 1 else 0
  have hd : A.det = 1 := wronskian_det_one hm 0
  have hw (j : Fin m) : weight m r j = Matrix.cramer A b j := by
    simp [weight, ← show A = wronskian m 0 from rfl, hd, Matrix.cramer_apply, b]
  rw [← Complex.ofReal_zero, re_generatingJet]
  simp_rw [hw, ← show ∀ j : Fin m, A i j = (jet m i.val j.val (0 : ℝ)).re by intros; rfl]
  have h := congrFun (Matrix.mulVec_cramer A b) i
  simpa [Matrix.mulVec, dotProduct, mul_comm, hd] using h

lemma generatingJet_ode {m : ℕ} (hm : 2 ≤ m) (r : Fin m) :
    generatingJet m r m = fun z => cexp ((m : ℂ) * z) * generatingJet m r 0 z := by
  funext z
  unfold generatingJet
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [jet_ode hm j.isLt]
  ring

lemma generatingJet_recurrence {m : ℕ} (hm : 2 ≤ m) (r : Fin m) (n : ℕ) :
    (generatingJet m r (n + m) 0).re =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (m : ℝ) ^ (n - k) *
        (generatingJet m r k 0).re := by
  have he : iteratedDeriv (n + m) (generatingJet m r 0) =
      iteratedDeriv n (iteratedDeriv m (generatingJet m r 0)) := by
    simp only [iteratedDeriv_eq_iterate, Function.iterate_add, Function.comp_apply]
  rw [iteratedDeriv_generatingJet hm r (n + m), iteratedDeriv_generatingJet hm r m,
    generatingJet_ode hm r] at he
  rw [congrFun he 0, iteratedDeriv_fun_mul]
  · rw [Complex.re_sum]
    nth_rewrite 1 [← Finset.sum_range_reflect]
    simp only [Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hh : n - (n - k) = k := by omega
    rw [hh, Nat.choose_symm hkn, iteratedDeriv_cexp_const_mul,
      iteratedDeriv_generatingJet hm r k]
    simp only [mul_zero, Complex.exp_zero, mul_one]
    rw [← Complex.ofReal_natCast (n.choose k), ← Complex.ofReal_natCast m,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · fun_prop
  · have hd : Differentiable ℂ (generatingJet m r 0) :=
      fun z => (hasDerivAt_generatingJet hm r 0 z).differentiableAt
    exact (hd.analyticAt 0).contDiffAt

lemma generatingJet_coefficients {m : ℕ} (hm : 2 ≤ m) (r : Fin m) (a : ℕ → ℕ)
    (ha₀ : ∀ n, n < m → a n = if n = r.val then 1 else 0)
    (ha : ∀ n, a (n + m) = ∑ k ∈ Finset.range (n + 1), n.choose k * m ^ (n - k) * a k)
    (n : ℕ) : (generatingJet m r n 0).re = (a n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < m
    · have hh := generatingJet_initial hm r (⟨n, hn⟩ : Fin m)
      rw [ha₀ n hn]
      simpa only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fin.mk.injEq, Fin.ext_iff] using hh
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + m := ⟨n - m, by omega⟩
      rw [generatingJet_recurrence hm r k, ha k]
      push_cast
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih i (by have := Finset.mem_range.mp hi; omega)]

lemma hasSum_generatingJet {m : ℕ} (hm : 2 ≤ m) (r : Fin m) (a : ℕ → ℕ)
    (ha₀ : ∀ n, n < m → a n = if n = r.val then 1 else 0)
    (ha : ∀ n, a (n + m) = ∑ k ∈ Finset.range (n + 1), n.choose k * m ^ (n - k) * a k)
    (x : ℝ) : HasSum (fun n : ℕ => (a n : ℝ) * x ^ n / n.factorial)
      (∑ j : Fin m, weight m r j * (jet m 0 j.val x).re) := by
  have hd : Differentiable ℂ (generatingJet m r 0) :=
    fun z => (hasDerivAt_generatingJet hm r 0 z).differentiableAt
  have hs := (Complex.hasSum_taylorSeries_of_entire hd 0 (x : ℂ)).map reCLM reCLM.continuous
  rw [← re_generatingJet]
  convert hs using 1
  · funext n
    simp only [Function.comp_apply, Complex.reCLM_apply, sub_zero, smul_eq_mul,
      iteratedDeriv_generatingJet hm r]
    rw [← Complex.ofReal_natCast n.factorial, ← Complex.ofReal_inv, ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      generatingJet_coefficients hm r a ha₀ ha, div_eq_mul_inv]
    ring
  · rfl


end

end PrimitiveBell
