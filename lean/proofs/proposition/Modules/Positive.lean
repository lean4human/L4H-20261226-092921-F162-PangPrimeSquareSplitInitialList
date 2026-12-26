import Lucas
import Target
namespace OrbitCert
lemma prime7 : Nat.Prime 7 := by decide +kernel
lemma good7 : pangSplitPrime 7 := ⟨prime7,2,3,by decide,by decide,by decide,by decide +kernel⟩
lemma prime13 : Nat.Prime 13 := by decide +kernel
lemma good13 : pangSplitPrime 13 := ⟨prime13,4,3,by decide,by decide,by decide,by decide +kernel⟩
lemma prime19 : Nat.Prime 19 := by decide +kernel
lemma good19 : pangSplitPrime 19 := ⟨prime19,6,1,by decide,by decide,by decide,by decide +kernel⟩
lemma prime41 : Nat.Prime 41 := by decide +kernel
lemma good41 : pangSplitPrime 41 := ⟨prime41,4,9,by decide,by decide,by decide,by decide +kernel⟩
lemma prime223 : Nat.Prime 223 := by decide +kernel
lemma good223 : pangSplitPrime 223 := ⟨prime223,7,27,by decide,by decide,by decide,by decide +kernel⟩
lemma prime487 : Nat.Prime 487 := by decide +kernel
lemma good487 : pangSplitPrime 487 := ⟨prime487,154,3,by decide,by decide,by decide,by decide +kernel⟩
lemma prime2 : Nat.Prime 2 := by decide +kernel
lemma prime3 : Nat.Prime 3 := by decide +kernel
lemma prime5 : Nat.Prime 5 := by decide +kernel
lemma prime1201 : Nat.Prime 1201 := by
  apply certificate 1201 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 1201-1 = 2^4 * 3^1 * 5^2 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
lemma good1201 : pangSplitPrime 1201 := ⟨prime1201,12,49,by decide,by decide,by decide,by decide +kernel⟩
lemma prime1301 : Nat.Prime 1301 := by
  apply certificate 1301 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 1301-1 = 2^2 * 5^2 * 13^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
lemma good1301 : pangSplitPrime 1301 := ⟨prime1301,13,51,by decide,by decide,by decide,by decide +kernel⟩
lemma prime23 : Nat.Prime 23 := by decide +kernel
lemma prime67 : Nat.Prime 67 := by decide +kernel
lemma prime18493 : Nat.Prime 18493 := by
  apply certificate 18493 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 18493-1 = 2^2 * 3^1 * 23^1 * 67^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime23 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime67 h
    subst q
    decide +kernel
lemma good18493 : pangSplitPrime 18493 := ⟨prime18493,5848,3,by decide,by decide,by decide,by decide +kernel⟩
lemma prime4001 : Nat.Prime 4001 := by
  apply certificate 4001 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 4001-1 = 2^5 * 5^3 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
lemma prime32009 : Nat.Prime 32009 := by
  apply certificate 32009 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 32009-1 = 2^3 * 4001^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime4001 h
    subst q
    decide +kernel
lemma good32009 : pangSplitPrime 32009 := ⟨prime32009,32,759,by decide,by decide,by decide,by decide +kernel⟩
lemma prime31 : Nat.Prime 31 := by decide +kernel
lemma prime127 : Nat.Prime 127 := by decide +kernel
lemma prime110237 : Nat.Prime 110237 := by
  apply certificate 110237 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 110237-1 = 2^2 * 7^1 * 31^1 * 127^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime31 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime127 h
    subst q
    decide +kernel
lemma good110237 : pangSplitPrime 110237 := ⟨prime110237,3486,13,by decide,by decide,by decide,by decide +kernel⟩
lemma prime47 : Nat.Prime 47 := by decide +kernel
lemma prime282001 : Nat.Prime 282001 := by
  apply certificate 282001 17 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 282001-1 = 2^4 * 3^1 * 5^3 * 47^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime47 h
    subst q
    decide +kernel
lemma good282001 : pangSplitPrime 282001 := ⟨prime282001,282,751,by decide,by decide,by decide,by decide +kernel⟩
lemma prime1039681 : Nat.Prime 1039681 := by
  apply certificate 1039681 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 1039681-1 = 2^6 * 3^2 * 5^1 * 19^2 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime19 h
    subst q
    decide +kernel
lemma good1039681 : pangSplitPrime 1039681 := ⟨prime1039681,328776,1,by decide,by decide,by decide,by decide +kernel⟩
lemma prime73 : Nat.Prime 73 := by decide +kernel
lemma prime181 : Nat.Prime 181 := by decide +kernel
lemma prime1087 : Nat.Prime 1087 := by
  apply certificate 1087 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 1087-1 = 2^1 * 3^1 * 181^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime181 h
    subst q
    decide +kernel
lemma prime2380531 : Nat.Prime 2380531 := by
  apply certificate 2380531 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 2380531-1 = 2^1 * 3^1 * 5^1 * 73^1 * 1087^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime73 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime1087 h
    subst q
    decide +kernel
lemma good2380531 : pangSplitPrime 2380531 := ⟨prime2380531,75279,31,by decide,by decide,by decide,by decide +kernel⟩
lemma prime109 : Nat.Prime 109 := by decide +kernel
lemma prime11 : Nat.Prime 11 := by decide +kernel
lemma prime881 : Nat.Prime 881 := by
  apply certificate 881 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 881-1 = 2^4 * 5^1 * 11^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime11 h
    subst q
    decide +kernel
lemma prime37003 : Nat.Prime 37003 := by
  apply certificate 37003 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 37003-1 = 2^1 * 3^1 * 7^1 * 881^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime7 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime881 h
    subst q
    decide +kernel
lemma prime96799849 : Nat.Prime 96799849 := by
  apply certificate 96799849 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 96799849-1 = 2^3 * 3^1 * 109^1 * 37003^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime109 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime37003 h
    subst q
    decide +kernel
lemma good96799849 : pangSplitPrime 96799849 := ⟨prime96799849,306108,151,by decide,by decide,by decide,by decide +kernel⟩
lemma prime89 : Nat.Prime 89 := by decide +kernel
lemma prime401 : Nat.Prime 401 := by decide +kernel
lemma prime197 : Nat.Prime 197 := by decide +kernel
lemma prime4729 : Nat.Prime 4729 := by
  apply certificate 4729 17 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 4729-1 = 2^3 * 3^1 * 197^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime197 h
    subst q
    decide +kernel
lemma prime1012639687 : Nat.Prime 1012639687 := by
  apply certificate 1012639687 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 1012639687-1 = 2^1 * 3^1 * 89^1 * 401^1 * 4729^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime89 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime401 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime4729 h
    subst q
    decide +kernel
lemma good1012639687 : pangSplitPrime 1012639687 := ⟨prime1012639687,320224786,3,by decide,by decide,by decide,by decide +kernel⟩
lemma prime641 : Nat.Prime 641 := by
  apply certificate 641 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 641-1 = 2^7 * 5^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
lemma prime49999 : Nat.Prime 49999 := by
  apply certificate 49999 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 49999-1 = 2^1 * 3^1 * 13^1 * 641^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime13 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime641 h
    subst q
    decide +kernel
lemma prime4999900001 : Nat.Prime 4999900001 := by
  apply certificate 4999900001 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 4999900001-1 = 2^5 * 5^5 * 49999^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime49999 h
    subst q
    decide +kernel
lemma good4999900001 : pangSplitPrime 4999900001 := ⟨prime4999900001,49999,99999,by decide,by decide,by decide,by decide +kernel⟩
lemma prime443 : Nat.Prime 443 := by decide +kernel
lemma prime137 : Nat.Prime 137 := by decide +kernel
lemma prime183307 : Nat.Prime 183307 := by
  apply certificate 183307 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 183307-1 = 2^1 * 3^1 * 137^1 * 223^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime137 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime223 h
    subst q
    decide +kernel
lemma prime19976430247 : Nat.Prime 19976430247 := by
  apply certificate 19976430247 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 19976430247-1 = 2^1 * 3^1 * 41^1 * 443^1 * 183307^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime41 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime443 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime183307 h
    subst q
    decide +kernel
lemma good19976430247 : pangSplitPrime 19976430247 := ⟨prime19976430247,6317101910,3,by decide,by decide,by decide,by decide +kernel⟩
lemma prime37 : Nat.Prime 37 := by decide +kernel
lemma prime761 : Nat.Prime 761 := by
  apply certificate 761 6 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 761-1 = 2^3 * 5^1 * 19^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime19 h
    subst q
    decide +kernel
lemma prime36529 : Nat.Prime 36529 := by
  apply certificate 36529 7 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 36529-1 = 2^4 * 3^1 * 761^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime761 h
    subst q
    decide +kernel
lemma prime146117 : Nat.Prime 146117 := by
  apply certificate 146117 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 146117-1 = 2^2 * 36529^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime36529 h
    subst q
    decide +kernel
lemma prime20544050201 : Nat.Prime 20544050201 := by
  apply certificate 20544050201 3 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 20544050201-1 = 2^3 * 5^2 * 19^1 * 37^1 * 146117^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime5 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime19 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime37 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime146117 h
    subst q
    decide +kernel
lemma good20544050201 : pangSplitPrime 20544050201 := ⟨prime20544050201,64965991,201,by decide,by decide,by decide,by decide +kernel⟩
lemma prime17 : Nat.Prime 17 := by decide +kernel
lemma prime79 : Nat.Prime 79 := by decide +kernel
lemma prime61 : Nat.Prime 61 := by decide +kernel
lemma prime97 : Nat.Prime 97 := by decide +kernel
lemma prime23669 : Nat.Prime 23669 := by
  apply certificate 23669 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 23669-1 = 2^2 * 61^1 * 97^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime61 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime97 h
    subst q
    decide +kernel
lemma prime47339 : Nat.Prime 47339 := by
  apply certificate 47339 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 47339-1 = 2^1 * 23669^1 by decide] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime23669 h
    subst q
    decide +kernel
lemma prime568069 : Nat.Prime 568069 := by
  apply certificate 568069 2 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 568069-1 = 2^2 * 3^1 * 47339^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime47339 h
    subst q
    decide +kernel
lemma prime109860000049 : Nat.Prime 109860000049 := by
  apply certificate 109860000049 11 (by decide) (by decide) (by decide +kernel)
  intro q hq hd
  rw [show 109860000049-1 = 2^4 * 3^2 * 17^1 * 79^1 * 568069^1 by decide] at hd
  simp only [mul_assoc,hq.dvd_mul] at hd
  rcases hd with h|h|h|h|h
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime2 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime3 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime17 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime79 h
    subst q
    decide +kernel
  · have eq := Nat.prime_eq_prime_of_dvd_pow hq prime568069 h
    subst q
    decide +kernel
lemma good109860000049 : pangSplitPrime 109860000049 := ⟨prime109860000049,10986,3281201,by decide,by decide,by decide,by decide +kernel⟩
theorem positive (p : ℕ) (h : p ∈ [7, 13, 19, 41, 223, 487, 1201, 1301, 18493, 32009, 110237, 282001, 1039681, 2380531, 96799849, 1012639687, 4999900001, 19976430247, 20544050201, 109860000049]) : pangSplitPrime p := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact good7
  · exact good13
  · exact good19
  · exact good41
  · exact good223
  · exact good487
  · exact good1201
  · exact good1301
  · exact good18493
  · exact good32009
  · exact good110237
  · exact good282001
  · exact good1039681
  · exact good2380531
  · exact good96799849
  · exact good1012639687
  · exact good4999900001
  · exact good19976430247
  · exact good20544050201
  · exact good109860000049
end OrbitCert
