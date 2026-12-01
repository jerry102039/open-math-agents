import OMAReductions.R_Erdos396_erdos_396_R18

/-!
Erdős Problem 396, step `R18.H1`.

*Part 1.* Sorting the factors of `(2 * n)!` into even and odd ones gives
`(2 * n)! = 2 ^ n * n ! * ∏_{j < n} (2 * j + 1)`: the `n` even factors contribute `2 ^ n * n !`, the
odd ones are exactly the factors of the product. Gauss's identity
`centralBinom n * n ! * n ! = (2 * n)!` then turns this into
`centralBinom n * n ! * n ! = 2 ^ n * n ! * ∏_{j < n} (2 * j + 1)`, and cancelling the positive
factor `n !` leaves `n ! * centralBinom n = 2 ^ n * ∏_{j < n} (2 * j + 1)`.

*Part 2.* Mathlib's `Nat.succ_dvd_centralBinom` says `n + 1 ∣ centralBinom n`, so any power of two
dividing `n + 1` divides `centralBinom n` by transitivity.
-/

namespace OMA.R_Erdos396_erdos_396_R18

open Finset Nat
open scoped BigOperators

/-- `(2 * n)!` with its factors sorted into evens (`2 ^ n * n !`) and odds. -/
private lemma factorial_two_mul_eq (n : ℕ) :
    (2 * n).factorial = 2 ^ n * n.factorial * ∏ j ∈ Finset.range n, (2 * j + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ, Nat.factorial_succ,
      Finset.prod_range_succ, ih]
    ring

/-- Gauss's identity for the central binomial coefficient. -/
private lemma centralBinom_mul_factorial_mul_factorial (n : ℕ) :
    n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega : n ≤ 2 * n)
  rw [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
  exact h

private lemma centralBinom_mul_factorial (n : ℕ) :
    n.centralBinom * n.factorial = 2 ^ n * ∏ j ∈ Finset.range n, (2 * j + 1) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n)
  rw [centralBinom_mul_factorial_mul_factorial n, factorial_two_mul_eq n]
  ring

private lemma partA (n : ℕ) :
    n.factorial * n.centralBinom = 2 ^ n * ∏ j ∈ Finset.range n, (2 * j + 1) := by
  rw [mul_comm, centralBinom_mul_factorial]

private lemma partB : ∀ B n : ℕ, 2 ^ B ∣ n + 1 → 2 ^ B ∣ n.centralBinom :=
  fun _B n h => h.trans (Nat.succ_dvd_centralBinom n)

end OMA.R_Erdos396_erdos_396_R18

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R18.H1 :=
  ⟨OMA.R_Erdos396_erdos_396_R18.partA, OMA.R_Erdos396_erdos_396_R18.partB⟩
