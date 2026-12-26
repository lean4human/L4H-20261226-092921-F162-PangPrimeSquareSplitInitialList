import Long
namespace Pang
lemma test13 : scan (5^13) (2^(13-2)) ∧ scan (5^13*2^(13-2)) 1 := by
  decide +kernel
end Pang
