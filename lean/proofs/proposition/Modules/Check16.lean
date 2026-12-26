import Long
namespace Pang
lemma test16 : scan (5^16) (2^(16-2)) ∧ scan (5^16*2^(16-2)) 1 := by
  decide +kernel
end Pang
