import Positive
import Pell
import Even
import Cases
open Pang
lemma short1 {p a b : ℕ} (hp : p.Prime) (lim : p ≤ bound) (ha : 0 < a) (hb : 0 < b)
    (eq : p^2=a^2*10^1+b^2) (_l : 10^1/10 ≤ b^2) (u : b^2 < 10^1) : p ∈ table := by
  refine oddSmall (y:=a) hp lim hb ?_ ha ?_ ?_
  · norm_num at u; nlinarith
  · rw [eq];ring
  · left;norm_num at u;omega

lemma short2 {p a b : ℕ} (hp : p.Prime) (lim : p ≤ bound) (ha : 0 < a) (hb : 0 < b)
    (eq : p^2=a^2*10^2+b^2) (l : 10^2/10 ≤ b^2) (u : b^2 < 10^2) : p ∈ table := by
  exact evenSmall hp lim ha hb ⟨0,by decide⟩ eq l u

lemma short3 {p a b : ℕ} (hp : p.Prime) (lim : p ≤ bound) (ha : 0 < a) (hb : 0 < b)
    (eq : p^2=a^2*10^3+b^2) (l : 10^3/10 ≤ b^2) (u : b^2 < 10^3) : p ∈ table := by
  refine oddSmall (y:=10*a) hp lim hb ?_ (by positivity) ?_ ?_
  · norm_num at u; nlinarith
  · rw [eq];ring
  · right
    exact ⟨by norm_num at l;omega,by simp⟩

lemma short4 {p a b : ℕ} (hp : p.Prime) (lim : p ≤ bound) (ha : 0 < a) (hb : 0 < b)
    (eq : p^2=a^2*10^4+b^2) (l : 10^4/10 ≤ b^2) (u : b^2 < 10^4) : p ∈ table := by
  have E : 10^4 = (10^((⟨1,by decide⟩ : Fin 2).val+1))^2 := by decide
  rw [E] at eq l u
  exact evenSmall hp lim ha hb ⟨1,by decide⟩ eq l u

lemma assemble (proofs : ∀ d : ℕ, 5 ≤ d → d ≤ 22 → scan (5^d) (2^(d-2)) ∧ scan (5^d*2^(d-2)) 1) : ∀ p : ℕ, p ≤ 109860000049 → (pangSplitPrime p ↔ p ∈ table) := by
  intro p lim
  constructor
  · rintro ⟨hp,a,b,ha,hb,_,eq⟩
    generalize hd : (Nat.digits 10 (b^2)).length = d at eq
    have u : b^2 < 10^d := by rw [← hd]; exact Nat.lt_base_pow_length_digits (by decide : 1 < 10)
    have v : 10^d ≤ 10*b^2 := by rw [← hd]; exact Nat.base_pow_length_digits_le _ _ (by decide) (by positivity)
    have l : 10^d/10 ≤ b^2 := by omega
    have t : 0 < d := by
      by_contra! h
      have g : 0 < b^2 := by positivity
      rw [show d=0 by omega,pow_zero] at u
      omega
    clear hd
    have hi : d ≤ 22 := by
      by_contra! k
      have e : 10^23 ≤ 10^d := Nat.pow_le_pow_right (by decide) k
      have f : 10^d ≤ a^2*10^d := Nat.le_mul_of_pos_left _ (by positivity)
      have j := Nat.pow_le_pow_left lim 2
      omega
    by_cases low : d < 5
    · interval_cases d
      · exact short1 hp lim ha hb eq l u
      · exact short2 hp lim ha hb eq l u
      · exact short3 hp lim ha hb eq l u
      · exact short4 hp lim ha hb eq l u
    have data := proofs d (by omega) hi
    exact longCase hp lim ha hb (by omega) eq l u data.1 data.2
  exact OrbitCert.positive p
