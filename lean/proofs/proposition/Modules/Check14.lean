import Long
namespace Pang
lemma test14 : scan (5^14) (2^(14-2)) ∧ scan (5^14*2^(14-2)) 1 := by
  decide +kernel
end Pang
