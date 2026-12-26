import Target
import Mathlib
namespace Pang
def bound : ℕ := 109860000049
def table : List ℕ := [7, 13, 19, 41, 223, 487, 1201, 1301, 18493, 32009, 110237, 282001, 1039681, 2380531, 96799849, 1012639687, 4999900001, 19976430247, 20544050201, 109860000049]
def factors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 37, 41, 53, 139, 149, 223, 389, 491, 607, 613, 1597, 8663]
def ok (p : ℕ) : Bool := decide (bound < p) || table.contains p ||
    factors.any fun q => decide (1 < q ∧ q < p ∧ q ∣ p)

lemma accept {p : ℕ} (hp : p.Prime) (h : p ≤ bound) (a : ok p = true) : p ∈ table := by
  simp only [ok,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem,List.any_eq_true] at a
  rcases a with (b|b)|⟨q,_,l,u,d⟩
  · omega
  · exact b
  rcases (Nat.dvd_prime hp).mp d with rfl|rfl <;> omega

def run (b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,p,_ => decide (bound < p)
  | t+1,p,y => (decide (y = 0 ∨ (9 < b^2 ∧ (b^2 < 100 ∨ y%10 ≠ 0))) || ok p) &&
    run b t (19*p+60*y) (6*p+19*y)

lemma run_step (b t p y : ℕ) (h : run b (t+1) p y = true) :
    run b t (19*p+60*y) (6*p+19*y) = true := by
  rw [run,Bool.and_eq_true] at h
  exact h.2

def seed (b y : ℕ) : Bool :=
  let p := Nat.sqrt (10*y^2+b^2)
  decide (p^2 ≠ 10*y^2+b^2) || run b 10 p y

lemma seeds : ∀ b : Fin 32, 0 < b.val → ∀ y : Fin (6*b.val), seed b.val y.val = true := by
  decide +kernel
end Pang
