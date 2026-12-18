import Mathlib

/-!
# Growth of increasing integer sequences commuting with f(n) = (n^2 + n + 4) / 2

Source: https://mathoverflow.net/questions/449289

For f(n) = (n^2 + n + 4) / 2 on positive integers, the question asks for strictly
increasing integer sequences g growing faster than linearly such that g(f(n)) = f(g(n)),
f(n) + 1 < g(n) < f(f(n)) - 1, and g(n) != n for all n >= 1, proposing the initial values
5, 9, 17, 29, 47, 73, 109, 155 and asking about their existence, non-uniqueness, and growth.

This replaces the previous finite-prefix-only statement (which only checked n <= 8) with
the full infinite-sequence statement:
1. Fixing the proposed 8-term prefix (with unused zeroth term 0), there are continuum many
   valid extensions satisfying 4 * g(n) <= n^3 for all n >= 17 and continuum many valid
   extensions with unbounded g(n) / n^3.
2. Even without fixing the prefix, every commuting sequence satisfying the bounds at n = 1
   oscillates both above and below n^(p/q) along orbits for one of four explicit rational
   exponents p/q in {41/14, 3/1, 33/10, 27/8}, ruling out any Theta(n^alpha) power law.
-/

namespace OMA.S_mo_449289

/-- Quadratic map f(n) = (n^2 + n + 4) / 2. -/
def f (n : ℕ) : ℕ := (n ^ 2 + n + 4) / 2

/-- Full infinite-sequence conditions together with the proposed 8-term prefix (zeroth term 0). -/
def Solution (u : ℕ → ℕ) : Prop :=
  u 0 = 0 ∧ StrictMono u ∧
  (∀ n : ℕ, 1 ≤ n → u (f n) = f (u n) ∧ f n + 1 < u n ∧
    u n + 1 < f (f n) ∧ u n ≠ n) ∧
  (∀ c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c * n < u n) ∧
  (∀ n : ℕ, n ≤ 8 → u n = [0, 5, 9, 17, 29, 47, 73, 109, 155].getD n 0)

/-- Commutation with f on all positive integers. -/
def Commutes (u : ℕ → ℕ) : Prop := ∀ i ≥ 1, u (f i) = f (u i)

/-- Ratio u(n)^q / n^p is unbounded above along one sequence and arbitrarily small along another. -/
def Crosses (u : ℕ → ℕ) (p q : ℕ) : Prop :=
  ∀ C N : ℕ, (∃ x ≥ N, C * x ^ p < u x ^ q) ∧ (∃ y ≥ N, C * u y ^ q < y ^ p)

theorem main :
    (∃ U V : (ℕ → Bool) → ℕ → ℕ, Function.Injective U ∧ Function.Injective V ∧
      (∀ b, Solution (U b) ∧ ∀ n ≥ 17, 4 * U b n ≤ n ^ 3) ∧
      (∀ b, Solution (V b) ∧ ∀ C N : ℕ, ∃ n ≥ N, C * n ^ 3 < V b n)) ∧
    (∀ u : ℕ → ℕ, Commutes u → f 1 + 1 < u 1 → u 1 + 1 < f (f 1) →
      Crosses u 41 14 ∨ Crosses u 3 1 ∨ Crosses u 33 10 ∨ Crosses u 27 8) := by
  sorry

end OMA.S_mo_449289
