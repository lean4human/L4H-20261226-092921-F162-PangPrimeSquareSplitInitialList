import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Prime.Defs

def pangSplitPrime (p : ℕ) : Prop :=
  Nat.Prime p ∧ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ^ 2 ≠ b ^ 2 ∧
    p ^ 2 = a ^ 2 * 10 ^ (Nat.digits 10 (b ^ 2)).length + b ^ 2

def wishpool_target_prop : Prop :=
  ∀ p : ℕ, p ≤ 109860000049 →
    (pangSplitPrime p ↔ p ∈ [7, 13, 19, 41, 223, 487, 1201, 1301, 18493, 32009,
      110237, 282001, 1039681, 2380531, 96799849, 1012639687, 4999900001,
      19976430247, 20544050201, 109860000049])
