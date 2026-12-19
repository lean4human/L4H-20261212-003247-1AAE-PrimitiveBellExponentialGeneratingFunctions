import CoefficientDerivative
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Set Metric Filter Complex
open scoped Topology

namespace PrimitiveBell

noncomputable section

lemma term_zero_index (m i : ℕ) (z u : ℂ) :
    term m i 0 z u = u ^ i * cexp (u * z) := by
  simp [term, denominator, frequency]

lemma term_shift {m : ℕ} (hm : 2 ≤ m) (k : ℕ) (z : ℂ) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    term m m (k + 1) z u = cexp ((m : ℂ) * z) * term m 0 k z u := by
  have he : frequency m (k + 1) u * z = (m : ℂ) * z + frequency m k u * z := by
    simp [frequency, Nat.cast_succ]
    ring
  have hf : frequency m (k + 1) u ≠ 0 := by
    apply norm_pos_iff.mp
    have h := frequency_succ_norm_ge hm k hu
    exact (by positivity : (0 : ℝ) < ↑k + 1).trans_le h
  simp only [term, denominator, Finset.prod_range_succ, he, Complex.exp_add, pow_zero, one_mul]
  field_simp

lemma parameterCoeff_shift {m : ℕ} (hm : 2 ≤ m) (j k : ℕ) (z : ℂ) :
    parameterCoeff j (term m m (k + 1) z) =
      cexp ((m : ℂ) * z) * parameterCoeff j (term m 0 k z) := by
  have he : term m m (k + 1) z =ᶠ[𝓝 (0 : ℂ)]
      (fun u => cexp ((m : ℂ) * z) * term m 0 k z u) := by
    have hball : ∀ᶠ u : ℂ in 𝓝 0, ‖u‖ ≤ 1 := by
      filter_upwards [closedBall_mem_nhds (0 : ℂ) zero_lt_one] with u hu
      simpa [Metric.mem_closedBall, dist_zero_right] using hu
    exact hball.mono fun _ hu => term_shift hm k z hu
  unfold parameterCoeff
  rw [he.iteratedDeriv_eq, iteratedDeriv_const_mul _]
  · ring
  · exact (analyticAt_term hm 0 k z (by simp)).contDiffAt

lemma zero_index_vanish {m : ℕ} {j : ℕ} (hj : j < m) (z : ℂ) :
    parameterCoeff j (term m m 0 z) = 0 := by
  unfold parameterCoeff
  have hterm : term m m 0 z = fun u => u ^ m * cexp (u * z) :=
    funext (term_zero_index m m z)
  rw [hterm, iteratedDeriv_fun_mul]
  · suffices (∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℂ) * iteratedDeriv i (fun u : ℂ => u ^ m) 0 *
          iteratedDeriv (j - i) (fun u => cexp (u * z)) 0) = 0 by rw [this, zero_div]
    apply Finset.sum_eq_zero
    intro i hi
    have hlt : i < m := by
      have := Finset.mem_range.mp hi
      omega
    simp only [iteratedDeriv_fun_pow_zero, ite_eq_right hlt.ne, Nat.cast_zero, mul_zero, zero_mul]
  · fun_prop
  · fun_prop

lemma jet_ode {m j : ℕ} (hm : 2 ≤ m) (hj : j < m) (z : ℂ) :
    jet m m j z = cexp ((m : ℂ) * z) * jet m 0 j z := by
  unfold jet
  rw [(summable_coeff hm m j z).tsum_eq_zero_add, zero_index_vanish hj, zero_add]
  simp_rw [parameterCoeff_shift hm]
  exact tsum_mul_left

lemma zero_index_coefficient_base (m j : ℕ) (z : ℂ) :
    parameterCoeff j (term m 0 0 z) = z ^ j / (j.factorial : ℂ) := by
  have he : term m 0 0 z = fun u => cexp (z * u) := by
    funext u
    simp [term_zero_index, mul_comm]
  simp [parameterCoeff, he, iteratedDeriv_cexp_const_mul]

lemma zero_index_coefficient {m : ℕ} (hm : 2 ≤ m) (i j : ℕ) (z : ℂ) :
    parameterCoeff j (term m i 0 z) =
      (j.descFactorial i : ℂ) * z ^ (j - i) / (j.factorial : ℂ) := by
  have he (n : ℕ) :
      iteratedDeriv n (fun w => parameterCoeff j (term m 0 0 w)) =
        fun w => parameterCoeff j (term m n 0 w) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      funext w
      exact (hasDerivAt_coefficient hm n j 0 w).deriv
  rw [← congrFun (he i) z]
  simp_rw [zero_index_coefficient_base]
  rw [iteratedDeriv_div_const, iteratedDeriv_pow]


end

end PrimitiveBell
