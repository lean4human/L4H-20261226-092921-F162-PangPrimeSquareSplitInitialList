import Long
namespace Pang
lemma test8 : scan (5^8) (2^(8-2)) ∧ scan (5^8*2^(8-2)) 1 := by
  decide +kernel
end Pang
