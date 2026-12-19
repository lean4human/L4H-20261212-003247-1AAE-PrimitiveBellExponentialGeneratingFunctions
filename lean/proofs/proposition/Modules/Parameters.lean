import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecificLimits.Normed

open Set Metric Filter
open scoped Topology

namespace PrimitiveBell

noncomputable section

def frequency (m k : ℕ) (u : ℂ) : ℂ := u + (m : ℂ) * (k : ℂ)

def denominator (m k : ℕ) (u : ℂ) : ℂ :=
  ∏ l ∈ Finset.range k, frequency m (l + 1) u ^ m

def parameterCoeff (j : ℕ) (f : ℂ → ℂ) : ℂ :=
  iteratedDeriv j f 0 / (j.factorial : ℂ)

def term (m i k : ℕ) (z u : ℂ) : ℂ :=
  frequency m k u ^ i * Complex.exp (frequency m k u * z) / denominator m k u

lemma frequency_norm_le (m k : ℕ) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖frequency m k u‖ ≤ 1 + (m : ℝ) * k := by
  unfold frequency
  apply (norm_add_le _ _).trans
  simpa [Complex.norm_natCast] using add_le_add_right hu ((m : ℝ) * k)

lemma frequency_succ_norm_ge {m : ℕ} (hm : 2 ≤ m) (l : ℕ) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    (l : ℝ) + 1 ≤ ‖frequency m (l + 1) u‖ := by
  have h₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h₃ : (2 : ℝ) * (l + 1) ≤ m * (l + 1) :=
    mul_le_mul_of_nonneg_right h₂ (by positivity)
  have h₄ := norm_sub_le (frequency m (l + 1) u) u
  have h₅ : ‖frequency m (l + 1) u - u‖ = (m : ℝ) * (l + 1) := by
    rw [show frequency m (l + 1) u - u = (m : ℂ) * ((l + 1 : ℕ) : ℂ) by
      unfold frequency
      ring]
    rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
  rw [h₅] at h₄
  linarith

lemma denominator_norm_ge {m : ℕ} (hm : 2 ≤ m) (k : ℕ) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    (k.factorial : ℝ) ≤ ‖denominator m k u‖ := by
  induction k with
  | zero => simp [denominator]
  | succ k ih =>
    simp only [denominator, Finset.prod_range_succ, norm_mul, norm_pow] at ih ⊢
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm ((k : ℝ) + 1)]
    apply mul_le_mul ih _ (by positivity) (by positivity)
    have hl := frequency_succ_norm_ge hm k hu
    exact hl.trans (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by omega))

lemma denominator_ne_zero {m : ℕ} (hm : 2 ≤ m) (k : ℕ) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    denominator m k u ≠ 0 := by
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  exact norm_pos_iff.mp (hf.trans_le (denominator_norm_ge hm k hu))

lemma analyticAt_term {m : ℕ} (hm : 2 ≤ m) (i k : ℕ) (z : ℂ) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    AnalyticAt ℂ (term m i k z) u := by
  have hfreq (l : ℕ) : AnalyticAt ℂ (frequency m l) u := by
    unfold frequency
    fun_prop
  have hden : AnalyticAt ℂ (denominator m k) u := by
    unfold denominator
    convert Finset.analyticAt_prod (Finset.range k) (fun l _ => (hfreq (l + 1)).pow m) using 1
    funext w
    simp
  exact ((hfreq k).pow i |>.mul (((hfreq k).mul analyticAt_const).cexp)).div
    hden (denominator_ne_zero hm k hu)

lemma norm_parameterCoeff_le {j : ℕ} {f : ℂ → ℂ} {B : ℝ}
    (hf : ∀ u, ‖u‖ ≤ 1 → AnalyticAt ℂ f u)
    (hB : ∀ u, ‖u‖ = 1 → ‖f u‖ ≤ B) :
    ‖parameterCoeff j f‖ ≤ B := by
  have hd : DiffContOnCl ℂ f (ball 0 1) := by
    apply DifferentiableOn.diffContOnCl_ball (U := closedBall 0 1)
    · intro u hu
      exact (hf u (by simpa [Metric.mem_closedBall, dist_zero_right] using hu)).differentiableAt.differentiableWithinAt
    · rfl
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    j zero_lt_one hd (fun u hu => hB u (by simpa [Metric.mem_sphere, dist_zero_right] using hu))
  unfold parameterCoeff
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast Nat.factorial_pos j)]
  simpa [mul_comm] using h


lemma norm_term_le {m : ℕ} (hm : 2 ≤ m) (i k : ℕ) (z : ℂ) {u : ℂ}
    (hu : ‖u‖ ≤ 1) {C : ℝ} (hC : (frequency m k u * z).re ≤ C) :
    ‖term m i k z u‖ ≤ (1 + (m : ℝ) * k) ^ i * Real.exp C / k.factorial := by
  unfold term
  rw [norm_div, norm_mul, norm_pow, Complex.norm_exp]
  have hpow := pow_le_pow_left₀ (norm_nonneg _) (frequency_norm_le m k hu) i
  have hexp := Real.exp_le_exp.mpr hC
  have hden := denominator_norm_ge hm k hu
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  gcongr

lemma norm_coeff_le {m : ℕ} (hm : 2 ≤ m) (i j k : ℕ) {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖parameterCoeff j (term m i k z)‖ ≤
      (1 + (m : ℝ) * k) ^ i * Real.exp ((1 + (m : ℝ) * k) * R) / k.factorial := by
  apply norm_parameterCoeff_le (fun _ hu => analyticAt_term hm i k z hu)
  intro u hu
  apply norm_term_le hm i k z hu.le
  calc
    _ ≤ ‖frequency m k u * z‖ := Complex.re_le_norm _
    _ ≤ _ := by
      rw [norm_mul]
      exact mul_le_mul (frequency_norm_le m k hu.le) hz (norm_nonneg _) (by positivity)


lemma summable_envelope (m i : ℕ) {R : ℝ} :
    Summable (fun k : ℕ => (1 + (m : ℝ) * k) ^ i *
      Real.exp ((1 + (m : ℝ) * k) * R) / k.factorial) := by
  have hnat (k : ℕ) : k + 1 ≤ 2 ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      omega
  refine (Real.summable_pow_div_factorial ((2 : ℝ) ^ i * Real.exp ((m : ℝ) * R))).mul_left
    (((m : ℝ) + 1) ^ i * Real.exp R) |>.of_nonneg_of_le (fun _ => by positivity) ?_
  intro k
  have hcast : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast hnat k
  have hbound : (1 + (m : ℝ) * k) ≤ ((m : ℝ) + 1) * 2 ^ k := calc
    _ ≤ ((m : ℝ) + 1) * ((k : ℝ) + 1) := by
      have hm : (0 : ℝ) ≤ m := by positivity
      have hk : (0 : ℝ) ≤ k := by positivity
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hcast (by positivity)
  have hpow := pow_le_pow_left₀ (by positivity) hbound i
  have hexp : Real.exp ((1 + (m : ℝ) * k) * R) = Real.exp R * Real.exp ((m : ℝ) * R) ^ k := by
    rw [show (1 + (m : ℝ) * k) * R = R + k * ((m : ℝ) * R) by ring, Real.exp_add,
      Real.exp_nat_mul]
  have hf : (1 + (m : ℝ) * k) ^ i ≤ ((m : ℝ) + 1) ^ i * (2 ^ i) ^ k := by
    simpa only [mul_pow, ← pow_mul, Nat.mul_comm k i] using hpow
  rw [hexp]
  calc
    _ ≤ ((((m : ℝ) + 1) ^ i * (2 ^ i) ^ k) *
        (Real.exp R * Real.exp ((m : ℝ) * R) ^ k)) / k.factorial :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hf (by positivity)) (by positivity)
    _ = _ := by rw [mul_pow]; ring

lemma summable_coeff {m : ℕ} (hm : 2 ≤ m) (i j : ℕ) (z : ℂ) :
    Summable (fun k => parameterCoeff j (term m i k z)) :=
  .of_norm_bounded (summable_envelope m i) fun k => norm_coeff_le hm i j k le_rfl

lemma analyticAt_iteratedDeriv {f : ℂ → ℂ} {u : ℂ} (n : ℕ) (hf : AnalyticAt ℂ f u) :
    AnalyticAt ℂ (iteratedDeriv n f) u := by
  induction n with
  | zero => exact hf
  | succ n ih => simpa only [iteratedDeriv_succ] using ih.deriv

lemma iteratedDeriv_re_ofReal {f : ℂ → ℂ}
    (hf : ∀ u, ‖u‖ < 1 → AnalyticAt ℂ f u) (n : ℕ) {x : ℝ} (hx : ‖x‖ < 1) :
    iteratedDeriv n (fun y : ℝ => (f y).re) x = (iteratedDeriv n f x).re := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have he : (fun y : ℝ => iteratedDeriv n (fun v : ℝ => (f v).re) y) =ᶠ[𝓝 x]
        (fun y : ℝ => (iteratedDeriv n f y).re) := by
      have hball : ∀ᶠ y : ℝ in 𝓝 x, ‖y‖ < 1 :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds hx
      exact hball.mono fun _ hy => ih hy
    rw [he.deriv_eq]
    have hh : DifferentiableAt ℂ (iteratedDeriv n f) (x : ℂ) := by
      exact (analyticAt_iteratedDeriv n (hf (x : ℂ) (by simpa [Complex.norm_real] using hx))).differentiableAt
    exact hh.hasDerivAt.real_of_complex.deriv

lemma parameterCoeff_re {f : ℂ → ℂ} (hf : ∀ u, ‖u‖ < 1 → AnalyticAt ℂ f u) (j : ℕ) :
    (parameterCoeff j f).re = iteratedDeriv j (fun x : ℝ => (f x).re) 0 / (j.factorial : ℝ) := by
  rw [iteratedDeriv_re_ofReal hf j (by norm_num : ‖(0 : ℝ)‖ < 1)]
  simp [parameterCoeff, ← Complex.ofReal_natCast, Complex.div_ofReal_re]


end

end PrimitiveBell
