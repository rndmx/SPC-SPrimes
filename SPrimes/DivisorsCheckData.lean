import Mathlib.Data.Nat.Init

/-!
# Section 11 (paper-v65): the finite search of Theorem `thm:thick` (d), kernel-checked

The search runs over `e = v₂(k) ∈ [1, 15]`, odd `C` with `3 ≤ C` and `3C < 4 * 2^e`,
`j = v₂(C² - 1) + e - 1`, `D = (2^j - 1) / C` when `C ∣ 2^j - 1` and `D ≥ 3`, and even
`k = 2^e * m` with `m` odd, `6 ≤ k ≤ 40000`, `3D < 4k`; for each such candidate it checks that
`C^(k-1) + D` is not a power of `2` (its residue `r` modulo `2^64` is nonzero and does not divide `2^64`).
Only kernel-accelerated `Nat` operations are used (`+ - * / % ^ ==`, `≤`).
-/

namespace SPrimes.ThickCheck

/-- `allBelow p n = true` iff `p i = true` for all `i < n`. -/
def allBelow (p : ℕ → Bool) (n : ℕ) : Bool := Nat.rec true (fun i acc => p i && acc) n

/-- `v2f fuel x` is the `2`-adic valuation of `x ≠ 0` when it is `< fuel`. -/
def v2f (fuel x : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ ih y => if (y % 2 == 0 && y != 0) = true then ih (y / 2) + 1 else 0) fuel x

/-- `notPow2 x = true` implies that `x` is not a power of `2`: a power `2^G` is `0` modulo `2^64`
if `G ≥ 64`, and otherwise it is `< 2^64` and divides `2^64`. -/
def notPow2 (x : ℕ) : Bool := x % 2 ^ 64 != 0 && 2 ^ 64 % (x % 2 ^ 64) != 0

def kOK (e C D m : ℕ) : Bool :=
  !(m % 2 == 1 && decide (6 ≤ 2 ^ e * m) && decide (2 ^ e * m ≤ 40000) &&
      decide (3 * D < 4 * (2 ^ e * m))) ||
    notPow2 (C ^ (2 ^ e * m - 1) + D)

def cOK (e C : ℕ) : Bool :=
  !(C % 2 == 1 && decide (3 ≤ C) && decide (3 * C < 4 * 2 ^ e)) ||
    !((2 ^ (v2f 64 (C * C - 1) + e - 1) - 1) % C == 0) ||
    !decide (3 ≤ (2 ^ (v2f 64 (C * C - 1) + e - 1) - 1) / C) ||
    allBelow (kOK e C ((2 ^ (v2f 64 (C * C - 1) + e - 1) - 1) / C)) (40000 / 2 ^ e + 1)

def eOK (e : ℕ) : Bool := allBelow (cOK e) (4 * 2 ^ e / 3 + 1)

theorem eOK_1 : eOK 1 = true := by decide +kernel
theorem eOK_2 : eOK 2 = true := by decide +kernel
theorem eOK_3 : eOK 3 = true := by decide +kernel
theorem eOK_4 : eOK 4 = true := by decide +kernel
theorem eOK_5 : eOK 5 = true := by decide +kernel
theorem eOK_6 : eOK 6 = true := by decide +kernel
theorem eOK_7 : eOK 7 = true := by decide +kernel
theorem eOK_8 : eOK 8 = true := by decide +kernel
theorem eOK_9 : eOK 9 = true := by decide +kernel
theorem eOK_10 : eOK 10 = true := by decide +kernel
theorem eOK_11 : eOK 11 = true := by decide +kernel
theorem eOK_12 : eOK 12 = true := by decide +kernel
theorem eOK_13 : eOK 13 = true := by decide +kernel
theorem eOK_14 : eOK 14 = true := by decide +kernel
theorem eOK_15 : eOK 15 = true := by decide +kernel

end SPrimes.ThickCheck
