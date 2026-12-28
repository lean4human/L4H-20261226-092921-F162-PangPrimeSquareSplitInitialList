import Long
namespace Pang
lemma test7 : scan (5^7) (2^(7-2)) ∧ scan (5^7*2^(7-2)) 1 := by
  decide +kernel
end Pang
