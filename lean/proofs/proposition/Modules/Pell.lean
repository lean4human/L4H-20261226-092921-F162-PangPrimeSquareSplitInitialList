import Test
namespace Pang

lemma orbit (b : ℕ) (hb : 0 < b) (u : b < 32) (p y : ℕ)
    (eq : p^2 = 10*y^2 + b^2) (lim : p ≤ bound) :
    ∃ t : ℕ, run b t p y = true := by
  induction p using Nat.strong_induction_on generalizing y with
  | h p ih =>
    by_cases small : y < 6*b
    · have s : seed b y = true := seeds ⟨b,u⟩ hb ⟨y,small⟩
      simp only [seed,← eq,Nat.sqrt_eq',ne_eq,not_true_eq_false,decide_false,Bool.false_or] at s
      exact ⟨10,s⟩
    have a : 60*y ≤ 19*p := by
      by_contra! q
      nlinarith [show (19*p)^2 < (60*y)^2 from Nat.pow_lt_pow_left q (by decide)]
    have d : 6*p ≤ 19*y := by
      by_contra! q
      nlinarith [show (19*y)^2 < (6*p)^2 from Nat.pow_lt_pow_left q (by decide),
        show (6*b)^2 ≤ y^2 from Nat.pow_le_pow_left (by omega) 2]
    let r := 19*p-60*y
    let z := 19*y-6*p
    have e : r+60*y=19*p := Nat.sub_add_cancel a
    have f : z+6*p=19*y := Nat.sub_add_cancel d
    have l : r < p := by omega
    have er : r^2=10*z^2+b^2 := by
      have e' : (r:ℤ) = 19*p-60*y := by omega
      have f' : (z:ℤ) = 19*y-6*p := by omega
      have t : (p:ℤ)^2=10*(y:ℤ)^2+(b:ℤ)^2 := by exact_mod_cast eq
      suffices (r:ℤ)^2=10*(z:ℤ)^2+(b:ℤ)^2 by exact_mod_cast this
      rw [e',f']
      linear_combination t
    obtain ⟨t,h⟩ := ih r l z er (by omega)
    cases t with
    | zero =>
      rw [run,decide_eq_true_eq] at h
      omega
    | succ t =>
      have g := run_step _ _ _ _ h
      rw [show 19*r+60*z=p by omega,show 6*r+19*z=y by omega] at g
      exact ⟨t,g⟩

lemma oddSmall {p b y : ℕ} (hp : p.Prime) (h : p ≤ bound)
    (hb : 0 < b) (l : b < 32) (hy : 0 < y) (eq : p^2 = 10*y^2+b^2)
    (s : b^2 ≤ 9 ∨ (100 ≤ b^2 ∧ y%10 = 0)) : p ∈ table := by
  obtain ⟨t,a⟩ := orbit b hb l p y eq h
  cases t with
  | zero =>
    rw [run,decide_eq_true_eq] at a
    omega
  | succ t =>
    rw [run,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at a
    exact accept hp h (a.1.resolve_left (by omega))
end Pang
