import AbelIdentity
import DifferentialEquation
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Algebra.Group.Matrix

open Set Metric Filter Complex
open scoped Topology

namespace PrimitiveBell

noncomputable section

def wronskian (m : ℕ) (x : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (jet m i.val j.val x).re

lemma wronskian_const {m : ℕ} (hm : 2 ≤ m) (x : ℝ) :
    (wronskian m x).det = (wronskian m 0).det := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
  have h (t : ℝ) : HasDerivAt (fun y => (wronskian (n + 1) y).det) 0 t := by
    apply cyclic_row_derivative_zero (by omega)
      (c := Real.exp (((n + 1 : ℕ) : ℝ) * t))
    · intro i j
      exact (hasDerivAt_jet hm i.val j.val (t : ℂ)).real_of_complex
    · intro j
      have hh := (hasDerivAt_jet hm n j.val (t : ℂ)).real_of_complex
      change HasDerivAt _ (Real.exp (((n + 1 : ℕ) : ℝ) * t) * (jet (n + 1) 0 j.val t).re) t
      rw [show Real.exp (((n + 1 : ℕ) : ℝ) * t) * (jet (n + 1) 0 j.val t).re =
          (jet (n + 1) (n + 1) j.val t).re by
        rw [jet_ode hm j.isLt]
        rw [← Complex.ofReal_natCast (n + 1), ← Complex.ofReal_mul]
        simp only [Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im, zero_mul, sub_zero]]
      exact hh
  exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) x 0

def tail (m i j : ℕ) (x : ℝ) : ℂ :=
  ∑' k, parameterCoeff j (term m i (k + 1) x)

private def envelope (m i k : ℕ) : ℝ := (1 + (m : ℝ) * k) ^ i / k.factorial

private lemma summable_envelope_tail (m i : ℕ) :
    Summable (fun k => envelope m i (k + 1)) := by
  have h : Summable (fun k => envelope m i k) := by
    simpa [envelope] using (summable_envelope m i (R := 0))
  exact (summable_nat_add_iff 1).2 h

private lemma norm_coeff_tail_le {m : ℕ} (hm : 2 ≤ m) (i j k : ℕ) {x : ℝ} (hx : x ≤ 0) :
    ‖parameterCoeff j (term m i (k + 1) x)‖ ≤ envelope m i (k + 1) * Real.exp x := by
  unfold envelope
  rw [div_mul_eq_mul_div]
  apply norm_parameterCoeff_le (fun _ hu => analyticAt_term hm i (k + 1) x hu)
  intro u hu
  apply norm_term_le hm i (k + 1) (x : ℂ) hu.le
  have hr : 1 ≤ (frequency m (k + 1) u).re := by
    have hmin := Complex.abs_re_le_norm u
    have hre : -1 ≤ u.re := by linarith [neg_abs_le u.re]
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hk' : (1 : ℝ) ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
    have hmk := mul_le_mul hm' hk' (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
    simp [frequency, Nat.cast_succ]
    linarith
  simpa [Complex.mul_re] using mul_le_mul_of_nonpos_right hr hx

lemma norm_tail_le {m : ℕ} (hm : 2 ≤ m) (i j : ℕ) {x : ℝ} (hx : x ≤ 0) :
    ‖tail m i j x‖ ≤ (∑' k, envelope m i (k + 1)) * Real.exp x := by
  have hb := (summable_envelope_tail m i).mul_right (Real.exp x)
  have hf := hb.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => norm_coeff_tail_le hm i j k hx
  unfold tail
  rw [← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hf).trans (hf.tsum_le_tsum (fun k => norm_coeff_tail_le hm i j k hx) hb)

lemma wronskian_entry_split {m : ℕ} (hm : 2 ≤ m) (i j : Fin m) (x : ℝ) :
    wronskian m x i j =
      (j.val.descFactorial i.val : ℝ) * x ^ (j.val - i.val) / j.val.factorial +
      (tail m i.val j.val x).re := by
  unfold wronskian jet
  rw [(summable_coeff hm i.val j.val x).tsum_eq_zero_add, zero_index_coefficient hm, Complex.add_re]
  simp [tail, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_div]

private def scale (m : ℕ) (x : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i : Fin m => x ^ i.val)

private def scaleInv (m : ℕ) (x : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i : Fin m => (x ^ i.val)⁻¹)

private def scaled (m : ℕ) (x : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  scale m x * wronskian m x * scaleInv m x

private def limitMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (j.val.descFactorial i.val : ℝ) / j.val.factorial

private lemma det_scaled {m : ℕ} {x : ℝ} (hx : x ≠ 0) :
    (scaled m x).det = (wronskian m x).det := by
  have he : scaleInv m x * scale m x = 1 := by
    unfold scaleInv scale
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (pow_ne_zero i.val hx)
  rw [scaled, Matrix.det_mul_comm, ← Matrix.mul_assoc, he, one_mul]

private lemma det_limitMatrix (m : ℕ) : (limitMatrix m).det = 1 := by
  have h : (limitMatrix m).IsUpperTriangular := by
    intro i j hij
    have hji : j.val < i.val := hij
    simp [limitMatrix, Nat.descFactorial_eq_zero_iff_lt.mpr hji]
  rw [Matrix.det_of_isUpperTriangular h]
  simp [limitMatrix, Nat.descFactorial_self, Nat.factorial_ne_zero]

private lemma scaled_entry_split {m : ℕ} (hm : 2 ≤ m) (i j : Fin m) {x : ℝ} (hx : x ≠ 0) :
    scaled m x i j = limitMatrix m i j +
      x ^ i.val * (tail m i.val j.val x).re * (x ^ j.val)⁻¹ := by
  simp only [scaled, scale, scaleInv, Matrix.mul_diagonal, Matrix.diagonal_mul,
    wronskian_entry_split hm i j]
  rw [mul_add, add_mul]
  congr 1
  by_cases h : i.val ≤ j.val
  · have he : x ^ i.val * x ^ (j.val - i.val) = x ^ j.val := by
      rw [← pow_add, Nat.add_sub_of_le h]
    unfold limitMatrix
    calc
      _ = ((j.val.descFactorial i.val : ℝ) / j.val.factorial) *
          (x ^ i.val * x ^ (j.val - i.val)) * (x ^ j.val)⁻¹ := by ring
      _ = _ := by rw [he, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx), mul_one]
  · simp [limitMatrix, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge h)]

private lemma tendsto_scaled_tail {m : ℕ} (hm : 2 ≤ m) (i j : Fin m) :
    Tendsto (fun x : ℝ => x ^ i.val * (tail m i.val j.val x).re * (x ^ j.val)⁻¹)
      atBot (𝓝 0) := by
  let C : ℝ := ∑' k, envelope m i.val (k + 1)
  have hb : Tendsto (fun x : ℝ => C * ((-x) ^ i.val * Real.exp x)) atBot (𝓝 0) := by
    have hq := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero i.val).comp tendsto_neg_atBot_atTop
    simpa only [Function.comp_apply, neg_neg, mul_zero] using
      (tendsto_const_nhds (x := C)).mul hq
  apply squeeze_zero_norm' _ hb
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
  have hx0 : x ≤ 0 := by linarith
  have hx1 : 1 ≤ ‖x‖ := by rw [Real.norm_of_nonpos hx0]; linarith
  have hpow : 1 ≤ ‖x‖ ^ j.val := one_le_pow₀ hx1
  have ht := (Complex.abs_re_le_norm (tail m i.val j.val x)).trans (norm_tail_le hm i.val j.val hx0)
  rw [norm_mul, norm_mul, norm_pow, norm_inv, norm_pow]
  calc
    _ ≤ ‖x‖ ^ i.val * ‖(tail m i.val j.val x).re‖ * 1 := by
      gcongr
      exact inv_le_one_of_one_le₀ hpow
    _ ≤ ‖x‖ ^ i.val * (C * Real.exp x) * 1 := by
      gcongr
      exact ht
    _ = _ := by rw [Real.norm_of_nonpos hx0]; ring

lemma wronskian_det_one {m : ℕ} (hm : 2 ≤ m) (x : ℝ) :
    (wronskian m x).det = 1 := by
  rw [wronskian_const hm x]
  have ht : Tendsto (scaled m) atBot (𝓝 (limitMatrix m)) := by
    apply tendsto_pi_nhds.2
    intro i
    apply tendsto_pi_nhds.2
    intro j
    have hh := (tendsto_const_nhds (x := limitMatrix m i j)).add (tendsto_scaled_tail hm i j)
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with t ht
    exact (scaled_entry_split hm i j (by linarith : t ≠ 0)).symm
  have hd : Continuous (fun A : Matrix (Fin m) (Fin m) ℝ => A.det) := by
    simp_rw [det_row_expansion]
    fun_prop
  have ht' := hd.continuousAt.tendsto.comp ht
  rw [det_limitMatrix] at ht'
  have he : (fun y => (scaled m y).det) =ᶠ[atBot] (fun _ => (wronskian m 0).det) := by
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with t ht
    rw [det_scaled (by linarith : t ≠ 0), wronskian_const hm t]
  exact tendsto_nhds_unique tendsto_const_nhds (ht'.congr' he)


end

end PrimitiveBell
