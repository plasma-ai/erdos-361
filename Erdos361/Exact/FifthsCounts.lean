module

public import Erdos361.Exact.SevenMore

/-! # The three counts near two fifths -/

@[expose] public section

namespace Erdos361.Reciprocal

def fifthsBandLow (N n : ℕ) : ℕ :=
  if N + 2 ≥ 2 * n / 5 then n / 10 + 2
  else if N + 3 = 2 * n / 5 then n / 10 + 1
  else n / 10 + 5 - (2 * n / 5 - N)

def fifthsBandHigh (N n : ℕ) : ℕ :=
  n / 2 - max N (2 * n / 5) + n / 10 + 1

def fifthsLow (N n : ℕ) : ℕ :=
  max (fifthsBandLow N n) (max (if 4 ∣ n then 0 else N / 4 + 2)
    (if 7 ∣ n then 0 else sevenMoreCount N n + 2))

def fifthsHigh (N n : ℕ) : ℕ :=
  max (fifthsBandHigh N n) (max (if 4 ∣ n then 0 else n / 2 - N + N / 4)
    (if 7 ∣ n then 0 else n / 2 - N + sevenMoreCount N n + 1))

end Erdos361.Reciprocal
