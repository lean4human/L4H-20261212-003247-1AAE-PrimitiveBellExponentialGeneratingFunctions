import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (m : ℕ), 3 ≤ m →
  let frequency : ℕ → ℝ → ℝ := fun k u => u + (m : ℝ) * (k : ℝ)
  let denominator : ℕ → ℝ → ℝ := fun k u =>
    Finset.prod (Finset.range k) (fun l => frequency (l + 1) u ^ m)
  let parameterCoeff : ℕ → (ℝ → ℝ) → ℝ := fun j g =>
    iteratedDeriv j g 0 / (Nat.factorial j : ℝ)
  let basisTerm : Fin m → ℕ → ℝ → ℝ := fun j k x =>
    parameterCoeff j.val (fun u => Real.exp (frequency k u * x) / denominator k u)
  let initialTerm : Fin m → Fin m → ℕ → ℝ := fun i j k =>
    parameterCoeff j.val (fun u => frequency k u ^ i.val / denominator k u)
  let basis : Fin m → ℝ → ℝ := fun j x =>
    tsum (fun k => basisTerm j k x)
  let initial : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of (fun i j => tsum (initialTerm i j))
  let weight : Fin m → Fin m → ℝ := fun r j =>
    Matrix.det (Matrix.of (fun (i column : Fin m) =>
      if column = j then (if i = r then (1 : ℝ) else 0) else initial i column)) /
      Matrix.det initial
  (∀ (j : Fin m) (x : ℝ), Summable (fun k => basisTerm j k x)) ∧
  (∀ (i j : Fin m), Summable (initialTerm i j)) ∧
  Matrix.det initial ≠ 0 ∧
  ∀ (r : Fin m) (a : ℕ → ℕ),
    (∀ n, n < m → a n = (if n = r.val then 1 else 0)) →
    (∀ n, a (n + m) = Finset.sum (Finset.range (n + 1))
      (fun k => Nat.choose n k * m ^ (n - k) * a k)) →
    ∀ x : ℝ, HasSum (fun n : ℕ => (a n : ℝ) * x ^ n / (Nat.factorial n : ℝ))
      (Finset.sum Finset.univ (fun j : Fin m => weight r j * basis j x))
