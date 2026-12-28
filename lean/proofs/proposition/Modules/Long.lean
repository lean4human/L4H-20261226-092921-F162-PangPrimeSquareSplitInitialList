import Split
import Test
namespace Pang

def probe (c e z w : ℕ) : Bool :=
  let x := c*z^2
  let y := e*w^2
  let b := x-y+(y-x)
  decide (b^2 < (4*c*e)/10 ∨ 4*c*e ≤ b^2 ∨ w=0) || ok (x+y)

def sweep (c e z : ℕ) : Bool :=
  let r := Nat.sqrt (c*z^2/e)
  (List.range 6).all fun i => probe c e z (r+i-2)

lemma close {c e z w b : ℕ} (_hc : 0 < c) (he : 0 < e) (hz : 0 < z)
    (s : c*z^2 + b = e*w^2 ∨ e*w^2 + b = c*z^2)
    (l : b^2 < 4*c*e) :
    ∃ i < 6, w=Nat.sqrt (c*z^2/e)+i-2 := by
  let r := Nat.sqrt (c*z^2/e)
  have h : b^2 < 4*(c*z^2)*e := by
    apply lt_of_lt_of_le l
    have d : 1 ≤ z^2 := by exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    have f : c ≤ c*z^2 := by simpa using Nat.mul_le_mul_left c d
    gcongr
  have v : e*r^2 ≤ c*z^2 := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le he).mp (Nat.sqrt_le' _)
  have u : c*z^2 < e*(r+1)^2 := by
    rw [mul_comm e]
    exact (Nat.div_lt_iff_lt_mul he).mp (Nat.lt_succ_sqrt' _)
  have small : r ≤ w+2 := by
    by_contra! bad
    have a : e*(w+2)^2 ≤ e*r^2 := by gcongr
    have g : e*(w+2)^2 ≤ e*w^2+b := by omega
    have t : 4*e*(w+1) ≤ b := by nlinarith only [g]
    have m : 4*(c*z^2)*e ≤ 4*(e*w^2+b)*e := by gcongr;omega
    have j : 4*e*w ≤ b := by nlinarith only [t,Nat.zero_le e]
    have v1 := Nat.mul_le_mul_left b t
    have v2 := Nat.mul_le_mul_left (4*e*w) j
    nlinarith only [h,m,v1,v2,Nat.zero_le (e^2*w^2)]
  have large : w ≤ r+3 := by
    by_contra! bad
    have a : e*(r+3)^2 ≤ e*w^2 := by gcongr
    have g : e*(r+3)^2 ≤ e*(r+1)^2+b := by omega
    have t : 2*e*(r+1) ≤ b := by nlinarith only [g,Nat.zero_le e,Nat.zero_le (e*r)]
    have q := Nat.pow_le_pow_left t 2
    have m : 4*(c*z^2)*e ≤ 4*(e*(r+1)^2)*e := by gcongr
    nlinarith only [q,h,m]
  exact ⟨w+2-r,by omega,by change w=r+(w+2-r)-2;omega⟩

def scan (c e : ℕ) : Prop :=
  ∀ i : Fin (Nat.sqrt (bound/c)), sweep c e (i.val+1) = true
instance (c e : ℕ) : Decidable (scan c e) := by unfold scan;infer_instance

lemma swept {p b c e z w : ℕ} (hp : p.Prime) (lim : p ≤ bound)
    (hc : 0 < c) (he : 0 < e) (hz : 0 < z) (hw : 0 < w)
    (eq : p = c*z^2+e*w^2) (s : c*z^2+b=e*w^2 ∨ e*w^2+b=c*z^2)
    (l : (4*c*e)/10 ≤ b^2) (u : b^2 < 4*c*e) (a : scan c e) : p ∈ table := by
  have h : z ≤ Nat.sqrt (bound/c) := by
    rw [Nat.le_sqrt',Nat.le_div_iff_mul_le hc,mul_comm]
    omega
  have g : sweep c e z = true := by
    have t : sweep c e (z-1+1) = true := a ⟨z-1,by omega⟩
    rwa [Nat.sub_add_cancel hz] at t
  obtain ⟨i,k,r⟩ := close hc he hz s u
  simp only [sweep] at g
  rw [List.all_eq_true] at g
  have m := g i (List.mem_range.mpr k)
  rw [← r] at m
  have diff : c*z^2-e*w^2+(e*w^2-c*z^2) = b := by omega
  simp only [probe,diff,← eq,Bool.or_eq_true,decide_eq_true_eq] at m
  exact accept hp lim (m.resolve_left (by omega))
end Pang
