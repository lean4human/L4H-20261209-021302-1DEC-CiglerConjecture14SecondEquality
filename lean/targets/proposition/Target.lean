import Mathlib.Algebra.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open scoped Polynomial

/-- The Motzkin path weight sum from (1.1), with a zero contribution from below height zero. -/
noncomputable def ciglerMotzkinMoment : ℕ → ℕ → ℤ[X]
  | 0, k => if k = 0 then 1 else 0
  | r + 1, k =>
      (if k = 0 then 0 else ciglerMotzkinMoment r (k - 1)) +
        Polynomial.X * ciglerMotzkinMoment r k + ciglerMotzkinMoment r (k + 1)

/-- The shift-two Hankel determinant from (1.4). The size-zero determinant is one. -/
noncomputable def ciglerShiftTwoHankel (k size : ℕ) : ℤ[X] :=
  (Matrix.of fun i j : Fin size => ciglerMotzkinMoment (2 + i.val + j.val) k).det

/-- The Lucas polynomials in (1.16). -/
noncomputable def ciglerLucas : ℕ → ℤ[X]
  | 0 => 2
  | 1 => Polynomial.X
  | r + 2 => Polynomial.X * ciglerLucas (r + 1) - ciglerLucas r

/-- The generalized Fibonacci polynomials in (1.24), using its value at index −1
to start the recurrence at index 1. -/
noncomputable def ciglerFibonacci (k : ℕ) : ℕ → ℤ[X]
  | 0 => 1
  | 1 => ciglerLucas (k + 1)
  | n + 2 => ciglerLucas (k + 1) * ciglerFibonacci k (n + 1) - ciglerFibonacci k n

/-- Cigler's Conjecture 1.4, second equality of (1.33). -/
def wishpool_target_prop : Prop :=
  ∀ k n : ℕ, 0 < k →
    (-1 : ℤ[X]) ^ ((k + 1).choose 2 * n + (k - 1).choose 2) *
        ciglerShiftTwoHankel k ((k + 1) * n + k - 1) =
      ciglerFibonacci k n ^ 2
