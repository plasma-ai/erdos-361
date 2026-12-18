module

public import Erdos361.UpperBound.Rows.Row0.ChargedWindow
public import Mathlib.Data.Rat.Cast.Order
import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-! # Checked pure-window caps on a closed scale interval -/

@[expose] public section

namespace Erdos361.Row0

/-- Data for a slot whose word fits throughout the scale interval. -/
structure PureWindowCell where
  lo : ℚ
  hi : ℚ
  index : ℕ
  arity : ℕ
  cap : ℚ

/-- The projected support allows a charge on the zero class at this arity. -/
def PureWindowCell.ray (c : PureWindowCell) (e : ℕ) : Prop :=
  windowCharge c.arity e

/-- The window width cannot exceed either the period or the positive prefix. -/
def PureWindowCell.width (c : PureWindowCell) : ℚ :=
  min c.hi (7 / 30 - ((c.index : ℚ) + 1) * c.lo)

/-- The rank allowance beyond the order, using reflection at even arity. -/
def PureWindowCell.extra (c : PureWindowCell) : ℕ :=
  c.arity - 2 - (if Even c.arity then 1 else 0)

/-- The cost of a forced word when the window exceeds the proposed cap. -/
def PureWindowCell.endHeight (c : PureWindowCell) (e r H : ℕ) (fee b : ℚ) : Prop :=
  (H : ℚ) * (7 / 30 + ((r : ℚ) - 1 - c.index - fee) * b - (e : ℚ) * c.cap) ≤ 1

/-- The selected pair in an omitted word of length one more than the arity
charges the total holes only once for its two slots. -/
def PureWindowCell.pairHeight (c : PureWindowCell) (e r : ℕ) (b : ℚ) : ℚ :=
  ((c.arity : ℚ) + 1) * (7 / 30 - ((c.index : ℚ) + 1) * b) +
    c.arity * ((r : ℚ) * b - e * c.cap)

/-- A bounded order passes by packing, the zero charge or a forced word. -/
def PureWindowCell.boundedOrder (c : PureWindowCell) (e r : ℕ) : Prop :=
  (r : ℚ) * c.width ≤ (e : ℚ) * c.cap ∨
  (c.ray e ∧ ((r : ℚ) - 1 / 2) * c.hi ≤ (e : ℚ) * c.cap) ∨
  (e < r + c.arity * (r - 1) ∧ ((r : ℚ) - 1) * c.hi ≤ e * c.cap ∧
    c.pairHeight e r c.lo ≤ 1 ∧ c.pairHeight e r c.hi ≤ 1) ∨
  let H := (e - 2) / (r - 1) + 1
  let k := H / 2
  let l := H - k
  1 ≤ k ∧ k ≤ c.arity ∧ 1 ≤ l ∧ l ≤ c.arity ∧ e < 2 + (k + l) * (r - 1) ∧
    ((((r : ℚ) - 1 / 2) * c.hi ≤ (e : ℚ) * c.cap ∧
        c.endHeight e r (k + l) 0 c.lo ∧ c.endHeight e r (k + l) 0 c.hi) ∨
      (c.ray e ∧ ((r : ℚ) - 1) * c.hi ≤ (e : ℚ) * c.cap ∧
        c.endHeight e r (k + l) (1 / 2) c.lo ∧ c.endHeight e r (k + l) (1 / 2) c.hi))

/-- Check the common large-order cap and the single rank above `e / h`
that can occur at each small order. -/
def PureWindowCell.capValid (c : PureWindowCell) : Prop :=
  3 ≤ c.arity ∧ c.hi * (1 + (c.extra : ℚ) / 512) / c.arity ≤ c.cap ∧
  ∀ e : Fin 512, 0 < (e : ℕ) → ¬ (e : ℕ) ∣ 60060 →
    let r := (e : ℕ) / c.arity + 1
    c.arity * (r - 1) + 2 ≤ e →
    (Even c.arity → c.arity * (r - 1) + 2 + (2 - (e : ℕ) % 2) ≤ e) →
    c.boundedOrder e r

instance (c : PureWindowCell) : Decidable c.capValid := by
  unfold PureWindowCell.capValid PureWindowCell.boundedOrder PureWindowCell.ray PureWindowCell.endHeight
  infer_instance

open Filter

private theorem endHeight_le {c : PureWindowCell} {a : ℝ} {e r H : ℕ} {fee : ℚ}
    (hlo : (c.lo : ℝ) ≤ a) (hhi : a ≤ (c.hi : ℝ))
    (h₀ : c.endHeight e r H fee c.lo) (h₁ : c.endHeight e r H fee c.hi) :
    (H : ℝ) * (7 / 30 + ((r : ℝ) - 1 - c.index - (fee : ℝ)) * a -
      (e : ℝ) * (c.cap : ℝ)) ≤ 1 := by
  unfold PureWindowCell.endHeight at h₀ h₁
  have h₀' := Rat.cast_le (K := ℝ).mpr h₀
  have h₁' := Rat.cast_le (K := ℝ).mpr h₁
  push_cast at h₀' h₁'
  let d : ℝ := (r : ℝ) - 1 - c.index - (fee : ℝ)
  change (H : ℝ) * (7 / 30 + d * (c.lo : ℝ) - (e : ℝ) * (c.cap : ℝ)) ≤ 1 at h₀'
  change (H : ℝ) * (7 / 30 + d * (c.hi : ℝ) - (e : ℝ) * (c.cap : ℝ)) ≤ 1 at h₁'
  change (H : ℝ) * (7 / 30 + d * a - (e : ℝ) * (c.cap : ℝ)) ≤ 1
  rcases le_or_gt 0 d with hd | hd
  · exact (mul_le_mul_of_nonneg_left (by linarith only [mul_le_mul_of_nonneg_left hhi hd])
      (Nat.cast_nonneg H)).trans h₁'
  · exact (mul_le_mul_of_nonneg_left (by linarith only [mul_le_mul_of_nonpos_left hlo hd.le])
      (Nat.cast_nonneg H)).trans h₀'

private theorem large_order_le {c : PureWindowCell} {a z : ℝ} {e r : ℕ}
    (ha : 0 ≤ a) (hhi : a ≤ (c.hi : ℝ)) (he : 512 ≤ e) (hc : c.capValid)
    (hs : PureWindowBounds a (7 / 30 - (c.index : ℝ) * a) z c.arity e r c.ray) :
    z ≤ (c.cap : ℝ) := by
  have hmul : c.arity * (r - 1) + c.arity = c.arity * r := by
    simpa only [Nat.mul_add, Nat.mul_one] using congrArg (c.arity * ·) (Nat.sub_add_cancel hs.rank_pos)
  have hcost : c.arity * r ≤ e + c.extra := by
    by_cases hev : Even c.arity
    · have hp := hs.rank_even hev
      have hmod := Nat.mod_lt e (by decide : 0 < 2)
      have hh := hc.1
      simp only [PureWindowCell.extra, ite_eq_left hev]
      omega
    · have hp := hs.rank_le
      simp only [PureWindowCell.extra, ite_eq_right hev, Nat.sub_zero]
      omega
  have hcostR : (c.arity : ℝ) * r ≤ e + c.extra := by exact_mod_cast hcost
  have heR : (512 : ℝ) ≤ e := by exact_mod_cast he
  have he₀ : (0 : ℝ) < e := by linarith
  have hh : (0 : ℝ) < c.arity := by exact_mod_cast (show 0 < c.arity by have := hc.1; omega)
  let w := (1 + (c.extra : ℝ) / 512) / (c.arity : ℝ)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hrw : (r : ℝ) ≤ e * w := by
    dsimp [w]
    rw [← mul_div_assoc, le_div_iff₀ hh]
    have hm := mul_le_mul_of_nonneg_right heR (show 0 ≤ (c.extra : ℝ) / 512 by positivity)
    nlinarith only [hcostR, hm]
  have hcap := Rat.cast_le (K := ℝ).mpr hc.2.1
  push_cast at hcap
  have hbase : w * (c.hi : ℝ) ≤ (c.cap : ℝ) := by
    calc w * (c.hi : ℝ) = (c.hi : ℝ) * (1 + (c.extra : ℝ) / 512) / c.arity := by
          dsimp [w]
          ring
      _ ≤ _ := hcap
  calc
    z ≤ w * a := by
      apply le_of_mul_le_mul_left _ he₀
      calc (e : ℝ) * z ≤ r * min a (7 / 30 - (c.index : ℝ) * a - a) := hs.packing
        _ ≤ r * a := mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg r)
        _ ≤ e * (w * a) := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hrw ha
    _ ≤ (c.cap : ℝ) := (mul_le_mul_of_nonneg_left hhi hw).trans hbase

/-- A checked cap also applies to an earlier cutoff whose pure word fits. -/
theorem PureWindowCell.window_le_at {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} {c : PureWindowCell} (hP : StandingProfile U S P a)
    (hdiv : ∀ᶠ n in U, 60060 ∣ n) (ha : 0 < a) (hlo : (c.lo : ℝ) ≤ a)
    (hhi : a ≤ (c.hi : ℝ)) (ht : a ≤ t)
    (htop : t ≤ 7 / 30 - (c.index : ℝ) * a)
    (hbudget : (c.arity : ℝ) * t ≤ 1 + a)
    (hc : c.capValid)
    (hex : 1 / 30 < P (7 / 30)) (ha₁ : 11 / 1000 ≤ a) (ha₂ : a ≤ 2 / 45)
    (hprefix : ∀ᶠ n in U, leastPositive (S n) ≤ ⌊(7 / 30 : ℝ) * n⌋₊) :
    windowMass P a t ≤ (c.cap : ℝ) := by
  have hhN : 0 < c.arity := by have := hc.1; omega
  have hh : (0 : ℝ) < c.arity := Nat.cast_pos.mpr hhN
  have hcap := Rat.cast_le (K := ℝ).mpr hc.2.1
  push_cast at hcap
  have hbase : a / (c.arity : ℝ) ≤ (c.cap : ℝ) := by
    apply le_trans _ hcap
    apply div_le_div_of_nonneg_right _ hh.le
    linarith [mul_nonneg (ha.le.trans hhi)
      (show (0 : ℝ) ≤ (c.extra : ℝ) / 512 by positivity)]
  by_contra! hz
  obtain ⟨e, r, hshort⟩ := exists_charged_window (g := 1) hP hdiv hex ha₁ ha₂ (by decide)
    (fun n => (one_mul _).symm) (leastPositive_actualPeriod hP ha) le_rfl hprefix ht hhN hbudget
    (hbase.trans_lt hz)
  have hs : PureWindowBounds a (7 / 30 - (c.index : ℝ) * a) (windowMass P a t)
      c.arity e r c.ray := {
    hshort with
    packing := hshort.packing.trans (mul_le_mul_of_nonneg_left
      (min_le_min_left a (sub_le_sub_right htop a)) (Nat.cast_nonneg r))
    low_six := fun he hr hgap => (hshort.low_six he hr hgap).trans (by linarith only [htop])
    paired := fun hroom hd => (hshort.paired hroom hd).trans (add_le_add
      (mul_le_mul_of_nonneg_left (sub_le_sub_right htop a)
        (show 0 ≤ (c.arity : ℝ) + 1 by positivity)) le_rfl)
    forced := fun k l hk hl hm hn hhit hd => (hshort.forced k l hk hl hm hn hhit hd).trans
      (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg (k + l)))
    forced_zero := fun hr k l hk hl hm hn hhit hd =>
      (hshort.forced_zero hr k l hk hl hm hn hhit hd).trans
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg (k + l)))
  }
  rcases lt_or_ge e 512 with he | he
  swap
  · exact hz.not_ge (large_order_le ha.le hhi he hc hs)
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr hs.order_pos
  have hr₁ := (Nat.le_div_iff_mul_le hhN).mpr
    (show (r - 1) * c.arity ≤ e by rw [mul_comm]; have := hs.rank_le; omega)
  have hr : r = e / c.arity + 1 := by
    by_contra! hne
    have hr' : r ≤ e / c.arity := by omega
    have hmul : (r : ℝ) * c.arity ≤ e := by
      exact_mod_cast (Nat.le_div_iff_mul_le hhN).mp hr'
    have hrate : (r : ℝ) ≤ e / (c.arity : ℝ) := (le_div_iff₀ hh).mpr hmul
    have hpack := hs.packing.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg r))
    have hbound := mul_le_mul_of_nonneg_right hrate ha.le
    have hm := mul_le_mul_of_nonneg_left hbase heR.le
    rw [div_mul_eq_mul_div, mul_div_assoc] at hbound
    linarith only [hpack, hbound, hm, mul_lt_mul_of_pos_left hz heR]
  have hcase : c.boundedOrder e r := by
    rw [hr]
    exact hc.2.2 ⟨e, he⟩ hs.order_pos hs.order_omits (hr ▸ hs.rank_le) (hr ▸ hs.rank_even)
  have hz' := mul_lt_mul_of_pos_left hz heR
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hs.rank_pos
  rcases hcase with hp | ⟨hRay, hp⟩ | ⟨hroom, hplain, h₀, h₁⟩ | hforce
  · have hp' := Rat.cast_le (K := ℝ).mpr hp
    have hwidth : min a (7 / 30 - (c.index : ℝ) * a - a) ≤ (c.width : ℝ) := by
      rw [PureWindowCell.width, Rat.cast_min]
      push_cast
      exact min_le_min hhi (by nlinarith only
        [mul_le_mul_of_nonneg_left hlo (show 0 ≤ (c.index : ℝ) + 1 by positivity)])
    push_cast at hp'
    exact (hs.packing.trans ((mul_le_mul_of_nonneg_left hwidth (Nat.cast_nonneg r)).trans hp')).not_gt hz'
  · have hp' := Rat.cast_le (K := ℝ).mpr hp
    push_cast at hp'
    nlinarith only [hp', hz', hs.half_zero hRay, mul_le_mul_of_nonneg_left hhi
      (by linarith : (0 : ℝ) ≤ r - 1 / 2)]
  · have hp := (Rat.cast_le (K := ℝ)).mpr hplain
    have hlo' := (Rat.cast_le (K := ℝ)).mpr h₀
    have hhi' := (Rat.cast_le (K := ℝ)).mpr h₁
    unfold PureWindowCell.pairHeight at hlo' hhi'
    push_cast at hp hlo' hhi'
    have hD : (r : ℝ) * a - (e : ℝ) * windowMass P a t < a := by
      nlinarith only [hp, hz', mul_le_mul_of_nonneg_left hhi (by linarith : (0 : ℝ) ≤ r - 1)]
    have hcost := hs.paired hroom hD
    let d : ℝ := c.arity * (r : ℝ) - ((c.arity : ℝ) + 1) * ((c.index : ℝ) + 1)
    have hstrict := mul_lt_mul_of_pos_left hz' hh
    rcases le_or_gt 0 d with hd | hd
    · have hext := mul_le_mul_of_nonneg_left hhi hd
      dsimp [d] at hext
      nlinarith only [hcost, hstrict, hhi', hext]
    · have hext := mul_le_mul_of_nonpos_left hlo hd.le
      dsimp [d] at hext
      nlinarith only [hcost, hstrict, hlo', hext]
  · obtain ⟨hk₀, hk₁, hl₀, hl₁, hhit, hforce⟩ := hforce
    let k := ((e - 2) / (r - 1) + 1) / 2
    let l := (e - 2) / (r - 1) + 1 - k
    have hH : (0 : ℝ) < ((k + l : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + l)
    rcases hforce with ⟨hp, h₀, h₁⟩ | ⟨hRay, hp, h₀, h₁⟩
    · have hp' := Rat.cast_le (K := ℝ).mpr hp
      push_cast at hp'
      have hd : 2 * ((r : ℝ) * a - (e : ℝ) * windowMass P a t) < a := by
        nlinarith only [hp', hz', mul_le_mul_of_nonneg_left hhi (by linarith : (0 : ℝ) ≤ r - 1 / 2)]
      have hw := hs.forced k l hk₀ hk₁ hl₀ hl₁ hhit hd
      have hcost := endHeight_le hlo hhi h₀ h₁
      simp only [Rat.cast_zero, sub_zero] at hcost
      nlinarith only [hw, hcost, mul_lt_mul_of_pos_left hz' hH]
    · have hp' := Rat.cast_le (K := ℝ).mpr hp
      push_cast at hp'
      have hd : (r : ℝ) * a - (e : ℝ) * windowMass P a t < a := by
        nlinarith only [hp', hz', mul_le_mul_of_nonneg_left hhi (by linarith : (0 : ℝ) ≤ r - 1)]
      have hw := hs.forced_zero hRay k l hk₀ hk₁ hl₀ hl₁ hhit hd
      have hcost := endHeight_le hlo hhi h₀ h₁
      simp only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at hcost
      nlinarith only [hw, hcost, mul_lt_mul_of_pos_left hz' hH]

end Erdos361.Row0
