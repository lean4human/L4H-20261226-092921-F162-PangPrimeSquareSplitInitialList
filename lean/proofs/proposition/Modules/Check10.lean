import Long
namespace Pang
lemma test10 : scan (5^10) (2^(10-2)) ∧ scan (5^10*2^(10-2)) 1 := by
  decide +kernel
end Pang
