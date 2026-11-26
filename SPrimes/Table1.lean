import SPrimes.Table2

namespace SPrimes

theorem table1_phi5_1145 :
    2 * 464 * 5 ^ (1145 + 1) + 1 ∣ Phi 5 (2 ^ 5 ^ 1145) 1 ∧ 1 < 2 * 464 * 5 ^ (1145 + 1) + 1 ∧
      2 * 464 * 5 ^ (1145 + 1) + 1 < Phi 5 (2 ^ 5 ^ 1145) 1 :=
  chkPhi_sound (by norm_num) (by norm_num) (by decide +kernel)

end SPrimes
