module

public import Erdos361.Certificates.T7Windows.Rows
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.Certificates.T7Windows.Cover
import Erdos361.UpperBound.Anchors.A2.Elementary
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T7.Cap420
import Erdos361.UpperBound.Rows.T7.LevPrefix
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The window cells of anchor A2

`T7Windows` checks the linear inequalities on window masses. On multiples of `420` with
`P(23/60) > 1/12` and least scale `a ≥ 1/24`, the masses of a cell are the shell
`P(max(s, τ)) - P(τ)` above its offset `τ`, the windows `Z_a(h_i)` at the heights
`h_i = τ - i a`, the residual prefix `P(h_{M+1})` and the window `Z_a(s)` at the cutoff
`s = 23/60`. They satisfy every row of `Row.Holds`: `T7.cap420` gives the pair caps at the least
scale and the block caps at the periods `k x_n`, and `T7.levPrefix_le_of_excess` gives the Lev
prefix rows. So `P(23/60) ≤ 1/12` on the five window pieces of `[1/24, 1/12]`. -/

@[expose] public section

open Filter

namespace Erdos361.A2

open Shared Certificates.T7Windows

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The masses of a window cell: the shell, the window at the cutoff, the residual prefix and
the windows at the heights of the cell. -/
noncomputable def cellMasses (P : ℝ → ℝ) (a : ℝ) (c : Cell) : ℕ → ℝ
  | 0 => P (max (23 / 60) (c.offset a)) - P (c.offset a)
  | 1 => windowMass P a (23 / 60)
  | 2 => P (c.height a (c.M + 1))
  | i + 3 => windowMass P a (c.height a i)

/-- Consecutive heights differ by the scale. -/
private theorem height_add (c : Cell) (a : ℝ) (i l : ℕ) :
    c.height a (i + l) = c.height a i - l * a := by
  unfold Cell.height
  push_cast
  ring

/-- `k` consecutive windows from `p` form the window of the period `k a`. -/
private theorem run_cellMasses (c : Cell) (p k : ℕ) :
    run (cellMasses P a c) (p + 3) k = windowMass P (k * a) (c.height a p) := by
  rw [run, windowMass, ← sum_windowMass_range]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show p + 3 + l = p + l + 3 by omega, cellMasses, height_add]

/-- The windows from `k` and the residual prefix telescope to `P(h_k)`. -/
private theorem tail_cellMasses (c : Cell) {k : ℕ} (hk : k ≤ c.M + 1) :
    cellMasses P a c 2 + run (cellMasses P a c) (k + 3) (c.M + 1 - k) = P (c.height a k) := by
  have h : c.height a k - ((c.M + 1 - k : ℕ) : ℝ) * a = c.height a (c.M + 1) := by
    rw [← height_add, Nat.add_sub_cancel' hk]
  rw [run_cellMasses, windowMass, h]
  change P (c.height a (c.M + 1)) + _ = _
  ring

/-- `P(t) ≤ (t - a)₊`: the profile vanishes below the least scale and is `1`-Lipschitz. -/
private theorem profile_le_pos (hP : StandingProfile U S P a) (t : ℝ) :
    P t ≤ max (t - a) 0 := by
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  rcases le_total t a with h | h
  · rw [hz t h]
    exact le_max_right _ _
  · have := profile_sub_le hP.toIsProfile h
    rw [hz a le_rfl] at this
    exact le_max_of_le_left (by linarith)

/-- The physical masses satisfy the window rows from the Lev bound and the two pair caps. -/
theorem admissible_cellMasses_of_bounds (hP : StandingProfile U S P a) (ha : 0 < a)
    (hlev : ∀ t > 0, P t ≤ T7.levPrefix (7 / 20) (7 / 20) (2 / 15) t)
    (hfull : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 2 * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v ≤ (7 / 13) * a)
    (htrunc : ∀ (y : ℕ → ℕ) (Y : ℝ), IsActualPeriod U S y Y → ∀ (j : ℕ) (u v : ℝ),
      0 ≤ u → 0 ≤ v → 2 * (u + v) ≤ 1 + Y → j < 8 → capScale j ≤ a →
      u + v ≤ capCeiling j + 3 * Y / 2 → windowMass P Y u + windowMass P Y v ≤ Y / 2)
    (c : Cell) :
    Admissible c a (P (23 / 60)) (cellMasses P a c) := by
  have hy := leastPositive_actualPeriod hP ha
  have hmono := (windowMassBounds U S P _ a hP.toIsProfile hy).1
  have hPmono := profile_monotone hP.toIsProfile
  have hcap (cap : Cap) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 2 * (u + v) ≤ 1 + a)
      (hc : cap.Gate a u v) : windowMass P a u + windowMass P a v ≤ cap.rate * a := by
    cases cap with
    | trunc j =>
      obtain ⟨hj, hl, hC⟩ := hc
      have h := htrunc _ _ hy j u v hu hv hb hj hl hC
      unfold Cap.rate
      linarith
    | full7 => exact hfull u v hu hv hb
  have hwin (t : ℝ) : 0 ≤ windowMass P a t :=
    sub_nonneg.mpr (hPmono (by linarith))
  refine ⟨fun t => ?_, fun r => ?_, ?_⟩
  · match t with
    | 0 => exact sub_nonneg.mpr (hPmono (le_max_right _ _))
    | 1 => exact hwin _
    | 2 => exact profile_nonneg hP.toIsProfile _
    | i + 3 => exact hwin _
  · cases r with
    | shell =>
      change P (max (23 / 60) (c.offset a)) - P (c.offset a) ≤ max (23 / 60 - c.offset a) 0
      rcases le_total (23 / 60) (c.offset a) with h | h
      · rw [max_eq_right h, sub_self]
        exact le_max_right _ _
      · rw [max_eq_left h]
        exact le_max_of_le_left (profile_sub_le hP.toIsProfile h)
    | pos i =>
      change windowMass P a (c.height a i) ≤ max (c.height a (i + 1)) 0
      have h := profile_le_pos hP (c.height a i)
      rw [height_add c a i 1, Nat.cast_one, one_mul]
      unfold windowMass
      linarith [profile_nonneg hP.toIsProfile (c.height a i - a)]
    | posP k =>
      intro hk
      rw [tail_cellMasses c hk, height_add c a k 1, Nat.cast_one, one_mul]
      exact profile_le_pos hP _
    | lev k =>
      intro hk hpos
      rw [tail_cellMasses c hk]
      exact hlev _ hpos
    | mono p =>
      intro hp
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      change windowMass P a (c.height a (q + 1)) ≤ windowMass P a (c.height a q)
      exact hmono (by rw [height_add]; push_cast; linarith)
    | monoTop =>
      intro h
      change windowMass P a (c.height a 0) ≤ windowMass P a (23 / 60)
      exact hmono (by unfold Cell.height; push_cast; linarith)
    | pair i j cap =>
      intro hi hj hb hc
      change windowMass P a (c.height a i) + windowMass P a (c.height a j) ≤ cap.rate * a
      exact hcap cap _ _ hi hj hb hc
    | pairTop i cap =>
      intro hi hb hc
      change windowMass P a (c.height a i) + windowMass P a (23 / 60) ≤ cap.rate * a
      exact hcap cap _ _ hi (by norm_num) hb hc
    | blk k p q j =>
      intro hk _ hp hq hb hj hl hC
      rw [run_cellMasses, run_cellMasses]
      have hk₀ : 0 < k := by omega
      have hper : IsActualPeriod U S (fun n => k * leastPositive (S n)) ((k : ℝ) * a) :=
        ⟨hy.mem.mono fun n hn => by simpa [nsmul_eq_mul] using (S n).nsmul_mem hn k,
          by simpa only [Nat.cast_mul, mul_div_assoc] using hy.tendsto.const_mul (k : ℝ),
          mul_pos (Nat.cast_pos.mpr hk₀) ha⟩
      exact htrunc _ _ hper j _ _ hp hq hb hj hl hC
  · have htel := sum_windowMass_range P a (c.offset a) (c.M + 1)
    have hsum : run (cellMasses P a c) 3 (c.M + 1) =
        ∑ i ∈ Finset.range (c.M + 1), windowMass P a (c.offset a - (i : ℝ) * a) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show 3 + i = i + 3 by omega]
      rfl
    have hR : cellMasses P a c 2 = P (c.offset a - ((c.M + 1 : ℕ) : ℝ) * a) := rfl
    have h0 : cellMasses P a c 0 = P (max (23 / 60) (c.offset a)) - P (c.offset a) := rfl
    rw [hsum, htel, hR, h0]
    linarith [hPmono (le_max_left (23 / 60 : ℝ) (c.offset a))]

/-- **Admissible masses of every cell.** On multiples of `420` with `P(23/60) > 1/12` and least
scale `a ≥ 1/24`, the masses of every cell satisfy every row and total at least `P(23/60)`. -/
theorem admissible_cellMasses (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hH : 1 / 12 < P (23 / 60)) (ha : 1 / 24 ≤ a) (c : Cell) :
    Admissible c a (P (23 / 60)) (cellMasses P a c) := by
  apply admissible_cellMasses_of_bounds hP (by linarith)
    (fun _ ht => T7.levPrefix_le_of_excess hP h420 hH ha ht) _ _ c
  · intro u v hu hv hb
    have h := windowPairCap_least hP h420 hH ha u v hu hv hb
    linarith
  · intro y Y hy j u v hu hv hb hj hl hC
    have h := T7.cap420 U S P a y Y hP h420 hH ha hy u v hu hv
    rw [max_eq_left (by linarith), add_zero] at h
    exact h

/-- **The window cells of anchor A2.** On multiples of `420` with least scale in
`[1/24, 9/200]`, `[47/1000, 527/10000]`, `[547/10000, 1/18]`, `[29/500, 1/15]` or
`[3/40, 1/12]`, `P(23/60) ≤ 1/12`. -/
theorem windowCells (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 1 / 24 ≤ a ∧ a ≤ 9 / 200 ∨ 47 / 1000 ≤ a ∧ a ≤ 527 / 10000 ∨
      547 / 10000 ≤ a ∧ a ≤ 1 / 18 ∨ 29 / 500 ≤ a ∧ a ≤ 1 / 15 ∨ 3 / 40 ≤ a ∧ a ≤ 1 / 12) :
    P (23 / 60) ≤ 1 / 12 := by
  by_contra! hH
  have ha' : 1 / 24 ≤ a := by rcases ha with h | h | h | h | h <;> linarith [h.1]
  exact absurd (windows_bound ha fun c =>
    ⟨_, admissible_cellMasses hP h420 hH ha' c⟩) (not_le.mpr hH)

end Erdos361.A2
