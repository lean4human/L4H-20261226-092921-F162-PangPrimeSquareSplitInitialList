import Long
namespace Pang
lemma seg0_0 : ∀ i : Fin 1200, sweep 3125 8 (i.val+0+1) = true := by decide +kernel
lemma seg0_1200 : ∀ i : Fin 1200, sweep 3125 8 (i.val+1200+1) = true := by decide +kernel
lemma seg0_2400 : ∀ i : Fin 1200, sweep 3125 8 (i.val+2400+1) = true := by decide +kernel
lemma seg0_3600 : ∀ i : Fin 1200, sweep 3125 8 (i.val+3600+1) = true := by decide +kernel
lemma seg0_4800 : ∀ i : Fin 1129, sweep 3125 8 (i.val+4800+1) = true := by decide +kernel
lemma seg1_0 : ∀ i : Fin 1200, sweep 25000 1 (i.val+0+1) = true := by decide +kernel
lemma seg1_1200 : ∀ i : Fin 896, sweep 25000 1 (i.val+1200+1) = true := by decide +kernel
lemma test5 : scan (5^5) (2^(5-2)) ∧ scan (5^5*2^(5-2)) 1 := by
  constructor
  · intro i
    have h : i.val < 5929 := lt_of_lt_of_eq i.isLt (by decide +kernel)
    by_cases e0 : i.val < 1200
    · have t := seg0_0 ⟨i.val-0,by omega⟩
      change sweep 3125 8 (i.val-0+0+1) = true at t
      rw [show i.val-0+0=i.val by omega] at t
      exact t
    by_cases e1200 : i.val < 2400
    · have t := seg0_1200 ⟨i.val-1200,by omega⟩
      change sweep 3125 8 (i.val-1200+1200+1) = true at t
      rw [show i.val-1200+1200=i.val by omega] at t
      exact t
    by_cases e2400 : i.val < 3600
    · have t := seg0_2400 ⟨i.val-2400,by omega⟩
      change sweep 3125 8 (i.val-2400+2400+1) = true at t
      rw [show i.val-2400+2400=i.val by omega] at t
      exact t
    by_cases e3600 : i.val < 4800
    · have t := seg0_3600 ⟨i.val-3600,by omega⟩
      change sweep 3125 8 (i.val-3600+3600+1) = true at t
      rw [show i.val-3600+3600=i.val by omega] at t
      exact t
    have t := seg0_4800 ⟨i.val-4800,by omega⟩
    change sweep 3125 8 (i.val-4800+4800+1) = true at t
    rw [show i.val-4800+4800=i.val by omega] at t
    exact t
  · intro i
    have h : i.val < 2096 := lt_of_lt_of_eq i.isLt (by decide +kernel)
    by_cases e0 : i.val < 1200
    · have t := seg1_0 ⟨i.val-0,by omega⟩
      change sweep 25000 1 (i.val-0+0+1) = true at t
      rw [show i.val-0+0=i.val by omega] at t
      exact t
    have t := seg1_1200 ⟨i.val-1200,by omega⟩
    change sweep 25000 1 (i.val-1200+1200+1) = true at t
    rw [show i.val-1200+1200=i.val by omega] at t
    exact t
end Pang
