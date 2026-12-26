import Long
namespace Pang
lemma test21 : scan (5^21) (2^(21-2)) ∧ scan (5^21*2^(21-2)) 1 := by
  decide +kernel
end Pang
