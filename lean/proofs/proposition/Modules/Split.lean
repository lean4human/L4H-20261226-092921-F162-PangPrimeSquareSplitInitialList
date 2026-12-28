import Target
import Mathlib
namespace Pang

lemma splitSq {x y a c e : ℕ} (h : x.Coprime y)
    (u : c ∣ x) (v : e ∣ y) (hc : 0 < c) (he : 0 < e)
    (eq : x*y=c*e*a^2) : ∃ z w : ℕ, x=c*z^2 ∧ y=e*w^2 := by
  obtain ⟨m,rfl⟩ := u
  obtain ⟨n,rfl⟩ := v
  have mn : m*n=a^2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hc he)
    rw [← eq]
    ring
  have g : m.Coprime n := (h.of_dvd_left (dvd_mul_left m c)).of_dvd_right (dvd_mul_left n e)
  have un : IsUnit (gcd m n) := by
    change IsUnit (Nat.gcd m n)
    rw [g.gcd_eq_one]
    exact isUnit_one
  have un' : IsUnit (gcd n m) := by rw [gcd_comm];exact un
  obtain ⟨z,d⟩ := exists_eq_pow_of_mul_eq_pow un mn
  obtain ⟨w,f⟩ := exists_eq_pow_of_mul_eq_pow un' ((mul_comm n m).trans mn)
  exact ⟨z,w,by rw [d],by rw [f]⟩

lemma concentrate {p x y d : ℕ} (h : x.Coprime y) (hp : p.Prime)
    (dv : p^d ∣ x*y) : p^d ∣ x ∨ p^d ∣ y := by
  by_cases v : p ∣ x
  · have u : ¬p ∣ y := by
      intro e
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt v e h
    exact Or.inl (((hp.coprime_iff_not_dvd.mpr u).pow_left d).dvd_of_dvd_mul_right dv)
  exact Or.inr (((hp.coprime_iff_not_dvd.mpr v).pow_left d).dvd_of_dvd_mul_left dv)

lemma halves {p a b d : ℕ} (hp : p.Prime) (ha : 0 < a) (hb : 0 < b)
    (hd : 2 ≤ d) (eq : p^2 = a^2*10^d+b^2) :
    ∃ x y : ℕ, p=x+y ∧ b+x=y ∧ x.Coprime y ∧ 0 < x ∧ x*y=5^d*2^(d-2)*a^2 := by
  have r : b < p := by
    by_contra! z
    have := Nat.pow_le_pow_left z 2
    have : 0 < a^2*10^d := by positivity
    omega
  have e : 10^d = 4*(5^d*2^(d-2)) := by
    rw [show 10=5*2 by decide,mul_pow]
    have f : 2^d = 2^2*2^(d-2) := by rw [← pow_add,Nat.add_sub_of_le hd]
    rw [f]
    ring
  rw [e] at eq
  have even : p%2 = b%2 := by
    have g (t : ℕ) : t^2%2=t%2 := by
      rw [sq,Nat.mul_mod]
      have := Nat.mod_lt t (by decide : 0 < 2)
      interval_cases t%2 <;> decide
    rw [← g p,← g b,eq]
    have z : 2 ∣ a^2*(4*(5^d*2^(d-2))) := by exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide) _) _
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd z,zero_add,Nat.mod_mod]
  let x := (p-b)/2
  let y := (p+b)/2
  have s : p=x+y := by unfold x y;omega
  have t : b+x=y := by unfold x y;omega
  have pos : 0 < x := by omega
  have u : x.Coprime y := by
    rw [← Nat.coprime_add_self_right,add_comm y x,← s,Nat.coprime_comm,hp.coprime_iff_not_dvd]
    exact fun g => (not_le.mpr (by omega : x < p)) (Nat.le_of_dvd pos g)
  refine ⟨x,y,s,t,u,pos,?_⟩
  rw [s,← t] at eq
  have k : 4*(x*y) = 4*(5^d*2^(d-2)*a^2) := by
    rw [← t]
    nlinarith only [eq]
  omega
end Pang
