import Long
namespace Pang
lemma test20 : scan (5^20) (2^(20-2)) ∧ scan (5^20*2^(20-2)) 1 := by
  decide +kernel
end Pang
