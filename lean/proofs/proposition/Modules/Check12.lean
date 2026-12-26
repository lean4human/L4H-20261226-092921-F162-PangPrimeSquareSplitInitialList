import Long
namespace Pang
lemma test12 : scan (5^12) (2^(12-2)) ∧ scan (5^12*2^(12-2)) 1 := by
  decide +kernel
end Pang
