import Long
namespace Pang
lemma test17 : scan (5^17) (2^(17-2)) ∧ scan (5^17*2^(17-2)) 1 := by
  decide +kernel
end Pang
