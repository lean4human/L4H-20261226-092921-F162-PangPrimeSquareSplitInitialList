import Long
namespace Pang
lemma test9 : scan (5^9) (2^(9-2)) ∧ scan (5^9*2^(9-2)) 1 := by
  decide +kernel
end Pang
