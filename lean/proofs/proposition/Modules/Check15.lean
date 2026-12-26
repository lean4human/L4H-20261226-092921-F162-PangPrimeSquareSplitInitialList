import Long
namespace Pang
lemma test15 : scan (5^15) (2^(15-2)) ∧ scan (5^15*2^(15-2)) 1 := by
  decide +kernel
end Pang
