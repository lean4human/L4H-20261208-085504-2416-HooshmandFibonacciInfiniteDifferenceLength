import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Set.Lattice.Indexed

/-- The paper starts the Fibonacci sequence at index one. -/
def hooshmandFibonacci : Set ℤ :=
  Set.range (fun n : ℕ => (Nat.fib (n + 1) : ℤ))

/-- The zeroth stage is the input set. Each successor takes all pairwise differences. -/
def hooshmandIteratedDifference (A : Set ℤ) : ℕ → Set ℤ
  | 0 => A
  | n + 1 =>
      {z | ∃ a ∈ hooshmandIteratedDifference A n,
           ∃ b ∈ hooshmandIteratedDifference A n, b - a = z}

/-- The union uses the positive iterates, as in Section 1. -/
def hooshmandDifferenceUnion (A : Set ℤ) : Set ℤ :=
  ⋃ n : ℕ, hooshmandIteratedDifference A (n + 1)

/-- Conjecture II, including generation of the integers with infinite difference length. -/
def wishpool_target_prop : Prop :=
  (∀ n : ℕ, hooshmandIteratedDifference hooshmandFibonacci n ≠
    hooshmandIteratedDifference hooshmandFibonacci (n + 1)) ∧
  hooshmandDifferenceUnion (insert 0 hooshmandFibonacci) = Set.univ ∧
  (∀ n : ℕ, hooshmandIteratedDifference (insert 0 hooshmandFibonacci) n ≠
    hooshmandIteratedDifference (insert 0 hooshmandFibonacci) (n + 1))
