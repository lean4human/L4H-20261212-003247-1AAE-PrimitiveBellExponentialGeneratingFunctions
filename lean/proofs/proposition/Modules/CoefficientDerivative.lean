import Parameters
import Mathlib.Analysis.Calculus.ParametricCircleIntegral
import Mathlib.Analysis.Calculus.SmoothSeries

open Set Metric Filter MeasureTheory Complex
open scoped Topology Real Interval

namespace PrimitiveBell

noncomputable section

private lemma norm_le_one_of_mem_sphere {u : ℂ} (hu : u ∈ sphere 0 1) : ‖u‖ ≤ 1 :=
  (mem_sphere_zero_iff_norm.mp hu).le

private def integrand (m i j k : ℕ) (z u : ℂ) :=
  (1 / u ^ (j + 1)) * term m i k z u

private def circleFactor : ℂ := (2 * (π : ℂ) * I)⁻¹

lemma parameterCoeff_eq_circleIntegral {j : ℕ} {f : ℂ → ℂ}
    (hf : ∀ u, ‖u‖ ≤ 1 → AnalyticAt ℂ f u) :
    parameterCoeff j f = circleFactor * ∮ u in C(0, 1), (1 / u ^ (j + 1)) * f u := by
  have hd : DiffContOnCl ℂ f (ball 0 1) := by
    apply DifferentiableOn.diffContOnCl_ball (U := closedBall 0 1)
    · intro u hu
      exact (hf u (by simpa [Metric.mem_closedBall, dist_zero_right] using hu)).differentiableAt.differentiableWithinAt
    · rfl
  have h := hd.circleIntegral_one_div_sub_center_pow_smul zero_lt_one j
  simp only [sub_zero, smul_eq_mul] at h
  rw [h]
  have hc : (2 * (π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero]
  have hfac : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  unfold parameterCoeff circleFactor
  field_simp

private lemma continuousOn_integrand {m : ℕ} (hm : 2 ≤ m) (i j k : ℕ) (z : ℂ) :
    ContinuousOn (integrand m i j k z) (sphere 0 1) := by
  intro u hu
  have hu' : u ≠ 0 := by
    have hnorm := mem_sphere_zero_iff_norm.mp hu
    intro h
    subst u
    norm_num at hnorm
  exact ((continuousAt_const.div (continuousAt_id.pow _) (pow_ne_zero _ hu')).mul
    (analyticAt_term hm i k z (norm_le_one_of_mem_sphere hu)).continuousAt).continuousWithinAt

private lemma hasDerivAt_integrand (m i j k : ℕ) (u z : ℂ) :
    HasDerivAt (fun w => integrand m i j k w u) (integrand m (i + 1) j k z u) z := by
  have he := (Complex.hasDerivAt_exp (frequency m k u * z)).comp z
    ((hasDerivAt_id z).const_mul (frequency m k u))
  have hh := (he.const_mul (frequency m k u ^ i)).div_const (denominator m k u)
    |>.const_mul (1 / u ^ (j + 1))
  convert hh using 1
  · rfl
  · simp only [integrand, term, pow_succ, mul_one]
    ring

lemma hasDerivAt_coefficient {m : ℕ} (hm : 2 ≤ m) (i j k : ℕ) (z : ℂ) :
    HasDerivAt (fun w => parameterCoeff j (term m i k w))
      (parameterCoeff j (term m (i + 1) k z)) z := by
  have he (n : ℕ) (w : ℂ) : parameterCoeff j (term m n k w) =
      circleFactor * ∮ u in C(0, 1), integrand m n j k w u :=
    parameterCoeff_eq_circleIntegral fun _ hu => analyticAt_term hm n k w hu
  simp_rw [he]
  apply HasDerivAt.const_mul
  let R : ℝ := ‖z‖ + 1
  let bound : ℝ := (1 + (m : ℝ) * k) ^ (i + 1) * Real.exp ((1 + (m : ℝ) * k) * R) / k.factorial
  have measurableIntegrand (n : ℕ) (w : ℂ) :
      AEStronglyMeasurable (fun θ : ℝ => integrand m n j k w (circleMap 0 1 θ))
        (volume.restrict (Ι 0 (2 * π))) :=
    ((continuousOn_integrand hm n j k w).comp_continuous (continuous_circleMap _ _)
      (fun θ => by simp)).aestronglyMeasurable
  apply (hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
    (bound := fun _ => bound) (s := ball z 1) (ball_mem_nhds _ zero_lt_one)
    (Eventually.of_forall (measurableIntegrand i))
    ((continuousOn_integrand hm i j k z).circleIntegrable zero_le_one)
    (measurableIntegrand (i + 1) z) ?_ (circleIntegrable_const _ _ _)
    (fun u _ w _ => hasDerivAt_integrand m i j k u w)).2
  intro u hu w hw
  have hu' : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (by simpa using hu)
  have hw' : ‖w‖ ≤ R := by
    rw [mem_ball, dist_eq_norm] at hw
    have hn := norm_add_le (w - z) z
    rw [sub_add_cancel] at hn
    dsimp [R]
    linarith
  simp only [integrand, norm_mul, norm_div, norm_one, norm_pow, hu', one_pow, div_one, one_mul]
  apply norm_term_le hm (i + 1) k w hu'.le
  calc
    _ ≤ ‖frequency m k u * w‖ := Complex.re_le_norm _
    _ ≤ _ := by
      rw [norm_mul]
      exact mul_le_mul (frequency_norm_le m k hu'.le) hw' (norm_nonneg _) (by positivity)

def jet (m i j : ℕ) (z : ℂ) : ℂ := ∑' k, parameterCoeff j (term m i k z)

lemma hasDerivAt_jet {m : ℕ} (hm : 2 ≤ m) (i j : ℕ) (z : ℂ) :
    HasDerivAt (jet m i j) (jet m (i + 1) j z) z := by
  let R : ℝ := ‖z‖ + 1
  have hz : z ∈ ball (0 : ℂ) R := by simp [R, Metric.mem_ball, dist_zero_right]
  exact hasDerivAt_tsum_of_isPreconnected (summable_envelope m (i + 1))
    isOpen_ball (convex_ball _ _).isPreconnected
    (fun k w _ => hasDerivAt_coefficient hm i j k w)
    (fun k w hw => norm_coeff_le hm (i + 1) j k (by simpa [Metric.mem_ball, dist_zero_right] using (mem_ball.mp hw).le))
    hz (summable_coeff hm i j z) hz

lemma iteratedDeriv_jet {m : ℕ} (hm : 2 ≤ m) (i j : ℕ) :
    iteratedDeriv i (jet m 0 j) = jet m i j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    exact (hasDerivAt_jet hm i j z).deriv


end

end PrimitiveBell
