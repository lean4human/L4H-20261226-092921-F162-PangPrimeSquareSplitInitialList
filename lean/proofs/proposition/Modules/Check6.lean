import Long
namespace Pang
lemma test6 : scan (5^6) (2^(6-2)) ∧ scan (5^6*2^(6-2)) 1 := by
  decide +kernel
end Pang
