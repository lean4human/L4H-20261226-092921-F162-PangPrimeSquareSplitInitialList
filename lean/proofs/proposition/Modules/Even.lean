import Test
namespace Pang

def evenProbe (k b t : ℕ) : Bool :=
  let q := (b^2/t+t)/2
  decide (t=0 ∨ b^2%t ≠ 0 ∨ q^2 ≤ b^2 ∨ (q^2-b^2)%(k^2) ≠ 0 ∨
    (Nat.sqrt ((q^2-b^2)/(k^2)))^2 ≠ (q^2-b^2)/(k^2) ∨ b^2 < k^2/10) || ok q

lemma evenData : ∀ i : Fin 2, ∀ b : Fin (10^(i.val+1)), ∀ t : Fin b.val,
    evenProbe (10^(i.val+1)) b.val t.val = true := by decide +kernel

lemma evenSmall {p a b : ℕ} (hp : p.Prime) (lim : p ≤ bound)
    (ha : 0 < a) (hb : 0 < b) (i : Fin 2)
    (eq : p^2 = a^2*(10^(i.val+1))^2+b^2)
    (l : (10^(i.val+1))^2/10 ≤ b^2) (u : b^2 < (10^(i.val+1))^2) :
    p ∈ table := by
  let k := 10^(i.val+1)
  let x := a*k
  have kp : 0 < k := by unfold k;positivity
  have h : p^2=x^2+b^2 := by unfold x;rw [mul_pow];exact eq
  have xp : 0 < x := Nat.mul_pos ha kp
  have px : x < p := by nlinarith
  have ub : p < x+b := by nlinarith
  let t := p-x
  have et : t+x=p := Nat.sub_add_cancel px.le
  have tp : 0 < t := by unfold t;omega
  have f : b^2 = (p+x)*t := by rw [← et] at h ⊢;nlinarith
  have g : b < k := by change b^2 < k^2 at u;nlinarith
  have d : evenProbe k b t = true := evenData i ⟨b,g⟩ ⟨t,show t < b by omega⟩
  have div : b^2/t=p+x := by rw [f,Nat.mul_div_cancel _ tp]
  have m : b^2%t=0 := Nat.mod_eq_zero_of_dvd ⟨p+x,by rw [mul_comm t];exact f⟩
  have r : (b^2/t+t)/2=p := by omega
  have w : p^2-b^2=a^2*k^2 := by rw [eq,Nat.add_sub_cancel]
  have mod : (p^2-b^2)%(k^2) = 0 := Nat.mod_eq_zero_of_dvd ⟨a^2,by rw [mul_comm (k^2)];exact w⟩
  have j : (p^2-b^2)/(k^2) = a^2 := by rw [w,Nat.mul_div_cancel _ (by positivity)]
  simp only [evenProbe,r,m,mod,j,Nat.sqrt_eq',Bool.or_eq_true,decide_eq_true_eq] at d
  change k^2/10 ≤ b^2 at l
  have : 0 < x^2 := by positivity
  exact accept hp lim (d.resolve_left (by omega))
end Pang
