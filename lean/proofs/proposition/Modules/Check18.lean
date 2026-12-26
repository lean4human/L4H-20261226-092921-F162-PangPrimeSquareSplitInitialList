import Long
namespace Pang
lemma test18 : scan (5^18) (2^(18-2)) ∧ scan (5^18*2^(18-2)) 1 := by
  decide +kernel
end Pang
