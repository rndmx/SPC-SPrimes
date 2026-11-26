import SPrimes.TableCheck

namespace SPrimes

open Finset

def chkTwo (x y n k : ℕ) : Bool :=
  (sqIter (x % (k * 2 ^ (n + 1) + 1)) (k * 2 ^ (n + 1) + 1) n +
      sqIter (y % (k * 2 ^ (n + 1) + 1)) (k * 2 ^ (n + 1) + 1) n) % (k * 2 ^ (n + 1) + 1) == 0 &&
    decide (1 ≤ k) && decide (Nat.log2 (k * 2 ^ (n + 1) + 1) + 1 ≤ 2 ^ n)

lemma chkTwo_sound {x y n k : ℕ} (hx : 2 ≤ x ∨ 2 ≤ y) (h : chkTwo x y n k = true) :
    k * 2 ^ (n + 1) + 1 ∣ x ^ 2 ^ n + y ^ 2 ^ n ∧ 1 < k * 2 ^ (n + 1) + 1 ∧
      k * 2 ^ (n + 1) + 1 < x ^ 2 ^ n + y ^ 2 ^ n := by
  simp only [chkTwo, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h1, hk⟩, hlog⟩ := h
  have hD1 : 1 < k * 2 ^ (n + 1) + 1 := by
    have : 0 < 2 ^ (n + 1) := by positivity
    nlinarith
  refine ⟨dvd_of_sqIter h1, hD1, ?_⟩
  have hD := Nat.lt_log2_self (n := k * 2 ^ (n + 1) + 1)
  have h2 : 2 ^ (Nat.log2 (k * 2 ^ (n + 1) + 1) + 1) ≤ 2 ^ 2 ^ n :=
    Nat.pow_le_pow_right (by norm_num) hlog
  rcases hx with hx | hx
  · have : 2 ^ 2 ^ n ≤ x ^ 2 ^ n := Nat.pow_le_pow_left hx _
    omega
  · have : 2 ^ 2 ^ n ≤ y ^ 2 ^ n := Nat.pow_le_pow_left hx _
    omega

def phiSum (r y : ℕ) : ℕ := ((List.range r).map (y ^ ·)).sum

lemma Phi_one_eq_phiSum (r X : ℕ) : Phi r X 1 = phiSum r X := by
  induction r with
  | zero => simp [Phi, phiSum]
  | succ r ih =>
    rw [phiSum, List.range_succ, List.map_append, List.sum_append, ← phiSum, ← ih]
    simp [Phi, Finset.sum_range_succ]

lemma phiSum_mod (r X D : ℕ) : phiSum r X % D = phiSum r (X % D) % D := by
  induction r with
  | zero => simp [phiSum]
  | succ r ih =>
    simp only [phiSum, List.range_succ, List.map_append, List.sum_append] at ih ⊢
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [Nat.add_mod, ih, Nat.pow_mod X, ← Nat.add_mod]

def chkPhi (r b n k : ℕ) : Bool :=
  phiSum r (rIter r (b % (2 * k * r ^ (n + 1) + 1)) (2 * k * r ^ (n + 1) + 1) n) %
      (2 * k * r ^ (n + 1) + 1) == 0 &&
    decide (1 ≤ k) && decide (Nat.log2 (2 * k * r ^ (n + 1) + 1) + 1 ≤ r ^ n)

lemma chkPhi_sound {r b n k : ℕ} (hr : 2 ≤ r) (hb : 2 ≤ b) (h : chkPhi r b n k = true) :
    2 * k * r ^ (n + 1) + 1 ∣ Phi r (b ^ r ^ n) 1 ∧ 1 < 2 * k * r ^ (n + 1) + 1 ∧
      2 * k * r ^ (n + 1) + 1 < Phi r (b ^ r ^ n) 1 := by
  simp only [chkPhi, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h1, hk⟩, hlog⟩ := h
  rw [rIter_eq] at h1
  rw [← phiSum_mod, ← Phi_one_eq_phiSum] at h1
  have hD1 : 1 < 2 * k * r ^ (n + 1) + 1 := by
    have : 0 < r ^ (n + 1) := by positivity
    nlinarith
  refine ⟨Nat.dvd_of_mod_eq_zero h1, hD1, ?_⟩
  have hD := Nat.lt_log2_self (n := 2 * k * r ^ (n + 1) + 1)
  have h2 : 2 ^ (Nat.log2 (2 * k * r ^ (n + 1) + 1) + 1) ≤ 2 ^ r ^ n :=
    Nat.pow_le_pow_right (by norm_num) hlog
  have h3 : 2 ^ r ^ n ≤ b ^ r ^ n := Nat.pow_le_pow_left hb _
  have h4 : b ^ r ^ n ≤ Phi r (b ^ r ^ n) 1 := by
    rw [Phi]
    have := Finset.single_le_sum (f := fun i => (b ^ r ^ n) ^ i * 1 ^ (r - 1 - i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (show 1 < r by omega))
    simpa using this
  omega

def list_u : List (ℕ × ℕ) := [(5, 4), (6, 2), (9, 148), (11, 388), (15, 1), (17, 3), (19, 13), (27, 111), (28, 386), (34, 6), (35, 3), (38, 54), (39, 6), (49, 27), (64, 9), (65, 3), (83, 10), (125, 10), (126, 11), (144, 68), (172, 14), (185, 52), (208, 3), (333, 63), (379, 297), (405, 169), (406, 6), (413, 177), (437, 3), (532, 6), (734, 329), (1070, 537), (1203, 250), (1365, 145), (1476, 186), (1484, 51), (1765, 79), (1802, 14), (1803, 37), (2037, 19), (2253, 28), (2424, 83), (2812, 24), (2815, 93)]

theorem table2_u : ∀ n k : ℕ, (n, k) ∈ list_u →
    k * 2 ^ (n + 1) + 1 ∣ (4 * n + 2) ^ 2 ^ n + 1 ∧ 1 < k * 2 ^ (n + 1) + 1 ∧ k * 2 ^ (n + 1) + 1 < (4 * n + 2) ^ 2 ^ n + 1 := by
  have hall : list_u.all (fun e => chkTwo (4 * e.1 + 2) 1 e.1 e.2) = true := by decide +kernel
  have hpos : list_u.all (fun e => decide (1 ≤ e.1)) = true := by decide +kernel
  intro n k he
  have h := List.all_eq_true.mp hall (n, k) he
  have hn := List.all_eq_true.mp hpos (n, k) he
  dsimp only at h hn
  simp only [decide_eq_true_eq] at hn
  have := chkTwo_sound (x := (4 * n + 2)) (y := 1) (n := n) (k := k) (Or.inl (by omega)) h
  simpa only [one_pow] using this

def list_v : List (ℕ × ℕ) := [(6, 2), (7, 1), (8, 38), (11, 3), (14, 399), (16, 44), (20, 53), (21, 40), (26, 71), (29, 3), (40, 120), (45, 19), (50, 17), (74, 5), (91, 27), (151, 490), (177, 363), (179, 7), (186, 51), (189, 525), (203, 36), (303, 208), (315, 13), (363, 36), (367, 156), (390, 29), (431, 7), (483, 181), (533, 3), (653, 15), (657, 288), (688, 318), (746, 50), (999, 13), (1803, 37), (2205, 12), (2255, 7), (2815, 3), (2874, 15), (3188, 3), (3306, 266), (3308, 159), (3321, 27), (3520, 293), (3636, 170), (3910, 6), (4383, 76)]

theorem table2_v : ∀ n k : ℕ, (n, k) ∈ list_v →
    k * 2 ^ (n + 1) + 1 ∣ (n ^ 2 + n) ^ 2 ^ n + 1 ∧ 1 < k * 2 ^ (n + 1) + 1 ∧ k * 2 ^ (n + 1) + 1 < (n ^ 2 + n) ^ 2 ^ n + 1 := by
  have hall : list_v.all (fun e => chkTwo (e.1 ^ 2 + e.1) 1 e.1 e.2) = true := by decide +kernel
  have hpos : list_v.all (fun e => decide (1 ≤ e.1)) = true := by decide +kernel
  intro n k he
  have h := List.all_eq_true.mp hall (n, k) he
  have hn := List.all_eq_true.mp hpos (n, k) he
  dsimp only at h hn
  simp only [decide_eq_true_eq] at hn
  have := chkTwo_sound (x := (n ^ 2 + n)) (y := 1) (n := n) (k := k) (Or.inl (Nat.add_le_add (Nat.one_le_pow _ _ hn) hn)) h
  simpa only [one_pow] using this

def list_w : List (ℕ × ℕ) := [(5, 3), (7, 1), (12, 20), (22, 254), (25, 132), (28, 6), (41, 93), (45, 19), (47, 28), (62, 24), (65, 3), (75, 60), (155, 172), (179, 7), (250, 86), (260, 155), (306, 285), (352, 3), (377, 82), (406, 39), (437, 3), (601, 87), (662, 35), (780, 18), (781, 9), (805, 462), (829, 7), (1304, 9), (1365, 67), (1431, 231), (1575, 513), (2032, 218), (2296, 9), (2681, 472), (2812, 24), (2813, 12), (2823, 36), (2873, 30), (3071, 528)]

theorem table2_w : ∀ n k : ℕ, (n, k) ∈ list_w →
    k * 2 ^ (n + 1) + 1 ∣ n ^ 2 ^ n + (n + 1) ^ 2 ^ n ∧ 1 < k * 2 ^ (n + 1) + 1 ∧ k * 2 ^ (n + 1) + 1 < n ^ 2 ^ n + (n + 1) ^ 2 ^ n := by
  have hall : list_w.all (fun e => chkTwo e.1 (e.1 + 1) e.1 e.2) = true := by decide +kernel
  have hpos : list_w.all (fun e => decide (1 ≤ e.1)) = true := by decide +kernel
  intro n k he
  have h := List.all_eq_true.mp hall (n, k) he
  have hn := List.all_eq_true.mp hpos (n, k) he
  dsimp only at h hn
  simp only [decide_eq_true_eq] at hn
  exact chkTwo_sound (x := n) (y := (n + 1)) (n := n) (k := k) (Or.inr (by omega)) h

def list_h : List (ℕ × ℕ) := [(6, 39), (7, 1), (10, 395), (11, 3), (13, 4), (15, 1), (16, 125), (21, 445), (23, 10), (27, 12), (33, 175), (37, 10), (40, 44), (43, 27), (45, 54), (49, 7), (51, 102), (96, 114), (110, 326), (128, 65), (153, 445), (173, 7), (186, 56), (200, 3), (201, 135), (266, 81), (273, 12), (318, 14), (319, 7), (412, 105), (502, 519), (548, 563), (829, 7), (1244, 38), (1304, 9), (1629, 130), (2205, 12), (2255, 7), (2457, 85), (2734, 422), (2813, 12), (2815, 93), (3911, 3), (3937, 25)]

theorem table2_h : ∀ n k : ℕ, (n, k) ∈ list_h →
    k * 2 ^ (n + 1) + 1 ∣ (2 + 2 ^ n) ^ 2 ^ n + 1 ∧ 1 < k * 2 ^ (n + 1) + 1 ∧ k * 2 ^ (n + 1) + 1 < (2 + 2 ^ n) ^ 2 ^ n + 1 := by
  have hall : list_h.all (fun e => chkTwo (2 + 2 ^ e.1) 1 e.1 e.2) = true := by decide +kernel
  have hpos : list_h.all (fun e => decide (1 ≤ e.1)) = true := by decide +kernel
  intro n k he
  have h := List.all_eq_true.mp hall (n, k) he
  have hn := List.all_eq_true.mp hpos (n, k) he
  dsimp only at h hn
  simp only [decide_eq_true_eq] at hn
  have := chkTwo_sound (x := (2 + 2 ^ n)) (y := 1) (n := n) (k := k) (Or.inl (Nat.le_add_right 2 _)) h
  simpa only [one_pow] using this

def list_gf6 : List (ℕ × ℕ) := [(5, 43), (7, 1), (8, 36), (9, 79), (15, 1), (19, 13), (25, 37), (27, 193), (35, 96), (36, 336), (40, 191), (57, 300), (63, 18), (64, 36), (126, 5), (166, 191), (187, 13), (203, 96), (261, 55), (298, 534), (319, 7), (380, 210), (389, 7), (431, 7), (829, 7), (2294, 36), (2973, 43), (2992, 185)]

theorem table2_gf6 : ∀ n k : ℕ, (n, k) ∈ list_gf6 →
    k * 2 ^ (n + 1) + 1 ∣ 6 ^ 2 ^ n + 1 ∧ 1 < k * 2 ^ (n + 1) + 1 ∧ k * 2 ^ (n + 1) + 1 < 6 ^ 2 ^ n + 1 := by
  have hall : list_gf6.all (fun e => chkTwo 6 1 e.1 e.2) = true := by decide +kernel
  have hpos : list_gf6.all (fun e => decide (1 ≤ e.1)) = true := by decide +kernel
  intro n k he
  have h := List.all_eq_true.mp hall (n, k) he
  have hn := List.all_eq_true.mp hpos (n, k) he
  dsimp only at h hn
  simp only [decide_eq_true_eq] at hn
  have := chkTwo_sound (x := 6) (y := 1) (n := n) (k := k) (Or.inl (by norm_num)) h
  simpa only [one_pow] using this

def list_s23 : List (ℕ × ℕ) := [(5, 18), (6, 6), (7, 1), (12, 35), (14, 84), (15, 1), (19, 7), (20, 11), (37, 24), (38, 84), (64, 36), (76, 515), (77, 25), (83, 270), (114, 354), (126, 5), (144, 323), (164, 131), (204, 348), (206, 12), (208, 11), (275, 145), (289, 37), (290, 59), (319, 7), (332, 126), (350, 12), (465, 517), (470, 17), (634, 275), (648, 23), (1091, 133), (1409, 18), (1705, 37), (2472, 113), (2731, 42), (2812, 24), (2849, 234), (3125, 60)]

theorem table2_s23 : ∀ n k : ℕ, (n, k) ∈ list_s23 →
    k * 2 ^ (n + 1) + 1 ∣ 2 ^ 2 ^ n + 3 ^ 2 ^ n ∧ 1 < k * 2 ^ (n + 1) + 1 ∧ k * 2 ^ (n + 1) + 1 < 2 ^ 2 ^ n + 3 ^ 2 ^ n := by
  have hall : list_s23.all (fun e => chkTwo 2 3 e.1 e.2) = true := by decide +kernel
  have hpos : list_s23.all (fun e => decide (1 ≤ e.1)) = true := by decide +kernel
  intro n k he
  have h := List.all_eq_true.mp hall (n, k) he
  have hn := List.all_eq_true.mp hpos (n, k) he
  dsimp only at h hn
  simp only [decide_eq_true_eq] at hn
  exact chkTwo_sound (x := 2) (y := 3) (n := n) (k := k) (Or.inl le_rfl) h

def list_p32 : List (ℕ × ℕ) := [(3, 16), (4, 1), (5, 55), (6, 9), (7, 16), (9, 4), (11, 83), (14, 9), (16, 13), (19, 95), (21, 4), (23, 63), (30, 149), (33, 144), (39, 64), (42, 44), (55, 3), (64, 1), (76, 13), (94, 13), (95, 11), (120, 177), (129, 4), (161, 35), (227, 96), (288, 5), (329, 12), (363, 16), (571, 16), (630, 25), (653, 112), (761, 15), (780, 16), (895, 3), (1000, 17), (1068, 13), (1206, 48), (1280, 12), (1654, 4), (1734, 89), (2120, 13)]

theorem table2_p32 : ∀ n k : ℕ, (n, k) ∈ list_p32 →
    2 * k * 3 ^ (n + 1) + 1 ∣ Phi 3 (2 ^ 3 ^ n) 1 ∧ 1 < 2 * k * 3 ^ (n + 1) + 1 ∧
      2 * k * 3 ^ (n + 1) + 1 < Phi 3 (2 ^ 3 ^ n) 1 := by
  have hall : list_p32.all (fun e => chkPhi 3 2 e.1 e.2) = true := by decide +kernel
  intro n k he
  have h := List.all_eq_true.mp hall (n, k) he
  dsimp only at h
  exact chkPhi_sound (by norm_num) (by norm_num) h

def list_p33 : List (ℕ × ℕ) := [(3, 24), (4, 146), (5, 12), (6, 12), (7, 130), (9, 22), (13, 6), (18, 10), (21, 26), (23, 544), (37, 6), (50, 12), (66, 384), (101, 504), (105, 402), (193, 24), (198, 18), (202, 20), (203, 16), (245, 54), (295, 24), (341, 384), (382, 328), (494, 14), (739, 246), (764, 22), (883, 6), (1003, 6), (1037, 282), (1057, 104), (1232, 288), (1633, 6), (1991, 138), (2259, 10)]

theorem table2_p33 : ∀ n k : ℕ, (n, k) ∈ list_p33 →
    2 * k * 3 ^ (n + 1) + 1 ∣ Phi 3 (3 ^ 3 ^ n) 1 ∧ 1 < 2 * k * 3 ^ (n + 1) + 1 ∧
      2 * k * 3 ^ (n + 1) + 1 < Phi 3 (3 ^ 3 ^ n) 1 := by
  have hall : list_p33.all (fun e => chkPhi 3 3 e.1 e.2) = true := by decide +kernel
  intro n k he
  have h := List.all_eq_true.mp hall (n, k) he
  dsimp only at h
  exact chkPhi_sound (by norm_num) (by norm_num) h

def list_p52 : List (ℕ × ℕ) := [(13, 596), (26, 3), (32, 3), (37, 120), (39, 23), (46, 12), (147, 447), (152, 283), (157, 3), (193, 11), (221, 83), (256, 88), (350, 3), (888, 552), (1145, 464)]

theorem table2_p52 : ∀ n k : ℕ, (n, k) ∈ list_p52 →
    2 * k * 5 ^ (n + 1) + 1 ∣ Phi 5 (2 ^ 5 ^ n) 1 ∧ 1 < 2 * k * 5 ^ (n + 1) + 1 ∧
      2 * k * 5 ^ (n + 1) + 1 < Phi 5 (2 ^ 5 ^ n) 1 := by
  have hall : list_p52.all (fun e => chkPhi 5 2 e.1 e.2) = true := by decide +kernel
  intro n k he
  have h := List.all_eq_true.mp hall (n, k) he
  dsimp only at h
  exact chkPhi_sound (by norm_num) (by norm_num) h

end SPrimes
