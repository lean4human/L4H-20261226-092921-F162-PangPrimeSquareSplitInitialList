import Long
namespace Pang
lemma applyScan {p a b c e : ℕ} (hp : p.Prime) (lim : p ≤ bound)
    (hc : 0 < c) (he : 0 < e) (l : (4*c*e)/10 ≤ b^2) (u : b^2 < 4*c*e)
    (a0 : scan c e) {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (s : p=x+y) (eq : x+b=y ∨ y+b=x) (g : x.Coprime y)
    (m : x*y=c*e*a^2) (dx : c ∣ x) (dy : e ∣ y) : p ∈ table := by
  obtain ⟨z,w,hz,hw⟩ := splitSq g dx dy hc he m
  have z0 : 0 < z := Nat.pos_of_ne_zero (fun f => by simp [f] at hz;omega)
  have w0 : 0 < w := Nat.pos_of_ne_zero (fun f => by simp [f] at hw;omega)
  rw [hz,hw] at s eq
  exact swept hp lim hc he z0 w0 s eq l u a0

lemma longCase {p a b d : ℕ} (hp : p.Prime) (lim : p ≤ bound)
    (ha : 0 < a) (hb : 0 < b) (hd : 2 ≤ d)
    (eq : p^2 = a^2*10^d+b^2)
    (l : 10^d/10 ≤ b^2) (u : b^2 < 10^d)
    (A : scan (5^d) (2^(d-2))) (B : scan (5^d*2^(d-2)) 1) :
    p ∈ table := by
  obtain ⟨x,y,s,t,g,hx,m⟩ := halves hp ha hb hd eq
  have hy : 0 < y := by omega
  let c := 5^d
  let e := 2^(d-2)
  have hc : 0 < c := by unfold c;positivity
  have he : 0 < e := by unfold e;positivity
  have ce : 10^d=4*c*e := by
    unfold c e
    rw [show 10=5*2 by decide,mul_pow]
    have f : 2^d = 2^2*2^(d-2) := by rw [← pow_add,Nat.add_sub_of_le hd]
    rw [f]
    ring
  rw [ce] at l u
  have l' : 4*(c*e)*1/10 ≤ b^2 := by rwa [mul_one,← mul_assoc]
  have u' : b^2 < 4*(c*e)*1 := by rwa [mul_one,← mul_assoc]
  have dc : c ∣ x*y := by rw [m];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have de : e ∣ x*y := by rw [m];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have cp : c.Coprime e := ((show Nat.Coprime 5 2 by decide).pow_left _).pow_right _
  have t' : x+b=y := by omega
  have s' : p=y+x := by omega
  have m' : y*x=c*e*a^2 := by rw [mul_comm y x];exact m
  rcases concentrate g (by decide : Nat.Prime 5) dc with i|i <;>
    rcases concentrate g Nat.prime_two de with j|j
  · exact applyScan hp lim (Nat.mul_pos hc he) (by decide) l' u' B hx hy s (Or.inl t') g
      (by rw [mul_one];exact m : x*y=c*e*1*a^2) (cp.mul_dvd_of_dvd_of_dvd i j) (one_dvd _)
  · exact applyScan hp lim hc he l u A hx hy s (Or.inl t') g m i j
  · exact applyScan hp lim hc he l u A hy hx s' (Or.inr t') g.symm m' i j
  · exact applyScan hp lim (Nat.mul_pos hc he) (by decide) l' u' B hy hx s' (Or.inr t') g.symm
      (by rw [mul_one];exact m' : y*x=c*e*1*a^2) (cp.mul_dvd_of_dvd_of_dvd i j) (one_dvd _)
end Pang
