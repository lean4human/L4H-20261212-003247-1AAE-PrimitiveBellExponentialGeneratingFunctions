import Target
import GeneratingFunction

open scoped BigOperators
open Complex

theorem wishpool_solution : wishpool_target_prop := by
  intro m hm frequency denominator parameterCoeff basisTerm initialTerm basis initial weight
  have hm₂ : 2 ≤ m := by omega
  have hfreq (k : ℕ) (u : ℝ) :
      PrimitiveBell.frequency m k u = (frequency k u : ℂ) := by
    simp [PrimitiveBell.frequency, frequency]
  have hden (k : ℕ) (u : ℝ) :
      PrimitiveBell.denominator m k u = (denominator k u : ℂ) := by
    unfold PrimitiveBell.denominator
    simp only [hfreq, denominator]
    push_cast
    rfl
  have hb (j : Fin m) (k : ℕ) (x : ℝ) :
      (PrimitiveBell.parameterCoeff j.val (PrimitiveBell.term m 0 k x)).re = basisTerm j k x := by
    rw [PrimitiveBell.parameterCoeff_re (fun _ hu => PrimitiveBell.analyticAt_term hm₂ 0 k x hu.le)]
    have h (u : ℝ) : (PrimitiveBell.term m 0 k x u).re = Real.exp (frequency k u * x) / denominator k u := by
      simp only [PrimitiveBell.term, pow_zero, one_mul, hfreq, hden, ← Complex.ofReal_mul,
        ← Complex.ofReal_exp, ← Complex.ofReal_div, Complex.ofReal_re]
    simp only [basisTerm, parameterCoeff, h]
  have hi (i j : Fin m) (k : ℕ) :
      (PrimitiveBell.parameterCoeff j.val (PrimitiveBell.term m i.val k 0)).re = initialTerm i j k := by
    rw [PrimitiveBell.parameterCoeff_re (fun _ hu => PrimitiveBell.analyticAt_term hm₂ i.val k 0 hu.le)]
    have h (u : ℝ) : (PrimitiveBell.term m i.val k 0 u).re = frequency k u ^ i.val / denominator k u := by
      simp only [PrimitiveBell.term, mul_zero, Complex.exp_zero, mul_one, hfreq, hden,
        ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
    simp only [initialTerm, parameterCoeff, h]
  have hbasis (j : Fin m) (x : ℝ) : (PrimitiveBell.jet m 0 j.val x).re = basis j x := by
    unfold PrimitiveBell.jet
    rw [Complex.re_tsum (PrimitiveBell.summable_coeff hm₂ 0 j.val x)]
    simp only [hb, basis]
  have hmatrix : PrimitiveBell.wronskian m 0 = initial := by
    ext i j
    change (PrimitiveBell.jet m i.val j.val (0 : ℝ)).re = ∑' k, initialTerm i j k
    rw [Complex.ofReal_zero, PrimitiveBell.jet, Complex.re_tsum (PrimitiveBell.summable_coeff hm₂ i.val j.val 0)]
    simp only [hi]
  have hweight (r j : Fin m) : PrimitiveBell.weight m r j = weight r j := by
    have hcol : initial.updateCol j (fun i => if i = r then 1 else 0) =
        Matrix.of (fun (i column : Fin m) => if column = j then
          (if i = r then (1 : ℝ) else 0) else initial i column) := by
      ext i c
      simp [Matrix.updateCol_apply, eq_comm]
    simp only [PrimitiveBell.weight, hmatrix, hcol, weight]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j x
    have h := Complex.hasSum_re (PrimitiveBell.summable_coeff hm₂ 0 j.val x).hasSum
    simpa only [hb] using h.summable
  · intro i j
    have h := Complex.hasSum_re (PrimitiveBell.summable_coeff hm₂ i.val j.val 0).hasSum
    simpa only [hi] using h.summable
  · rw [← hmatrix, PrimitiveBell.wronskian_det_one hm₂]
    exact one_ne_zero
  · intro r a ha₀ ha x
    simpa only [hweight, hbasis] using PrimitiveBell.hasSum_generatingJet hm₂ r a ha₀ ha x
