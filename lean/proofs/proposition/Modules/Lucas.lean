import Mathlib
namespace OrbitCert

def powM (m b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, n =>
    let x := powM m b f (n/2)
    (x*x*b^(n%2)) % m

lemma powM_spec (m b f n : ℕ) (h : n < 2^f) :
    (powM m b f n : ZMod m) = (b : ZMod m)^n := by
  induction f generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    simp [this,powM]
  | succ f ih =>
    rw [pow_succ] at h
    simp only [powM,ZMod.natCast_mod, Nat.cast_mul,Nat.cast_pow,ih (n/2) (by omega),
      ← pow_add]
    congr 1
    omega

lemma certificate (p b : ℕ) (h : p < 2^40) (l : 1 < p)
    (a : powM p b 40 (p-1) = 1)
    (d : ∀ q, Nat.Prime q → q ∣ p-1 → powM p b 40 ((p-1)/q) % p ≠ 1) : p.Prime := by
  apply lucas_primality p (b : ZMod p)
  · rw [← powM_spec p b 40 (p-1) (by omega),a,Nat.cast_one]
  intro q hq hd e
  have lt : (p-1)/q < 2^40 := lt_of_le_of_lt (Nat.div_le_self _ q) (by omega)
  rw [← powM_spec p b 40 _ lt] at e
  have : NeZero p := ⟨by omega⟩
  have t := congrArg ZMod.val e
  rw [ZMod.val_natCast,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt l] at t
  exact d q hq hd t
end OrbitCert
