module

public import Erdos361.Exact.BandHighLow

/-! # A gap above the order-six plateau -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Five distinct terms from the dense interval complete any term
sufficiently far between n / 6 and 2n / 7. -/
theorem fifth_plateau_gap {n H B W : ℕ} {A : Finset ℕ} (hd : 420 ∣ n)
    (ha : Avoids A n) (hH : H = (Finset.Ioc (n / 7) (n / 6) \ A).card)
    (hB : B = 6 * (6 * (H + 6) + 2)) (hW : W + 2 * B ≤ 2 * (n / 7)) :
    ∀ y ∈ Finset.Ico (n / 6 + B) W, y ∉ A := by
  have hh : H = n / 6 - n / 7 - (A ∩ Finset.Ioc (n / 7) (n / 6)).card := by
    have hcount := Finset.card_sdiff_add_card_inter (Finset.Ioc (n / 7) (n / 6)) A
    rw [Nat.card_Ioc, Finset.inter_comm] at hcount
    omega
  exact band_high_gap (k := 6) (z := 0) (by decide) (by omega) (by omega) ha hh hB W hW

end Erdos361.Reciprocal
