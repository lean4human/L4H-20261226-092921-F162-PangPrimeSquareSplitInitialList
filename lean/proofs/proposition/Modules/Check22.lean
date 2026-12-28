import Long
namespace Pang
lemma test22 : scan (5^22) (2^(22-2)) ∧ scan (5^22*2^(22-2)) 1 := by
  decide +kernel
end Pang
