module

public import Erdos361.Exact.EighthPlateauData
import Erdos361.Exact.EighthPlateauSmallProject
import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Excluding minimum scales from one nineteenth to one eighteenth -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- For powers of order at least ten the quotient occupies at most
two thirteenths of the available sites. Order twelve is excluded by
divisibility of the target. -/
private theorem eighth_plateau_nineteen_project (D : EighthPlateauData U S P a s)
    {t : ℝ} (h : ℕ) (hh : 10 ≤ h) (ht : a ≤ t) (hu : t ≤ 2 * a)
    (hb : h * t ≤ 1 + a) : P t ≤ max (a / h) (2 / 13 * (t - a)) := by
  apply eighth_plateau_one D h (by omega) ht hu hb
  intro e r he hd hr
  have h12 : e ≠ 12 := by rintro rfl; exact hd (by decide)
  have h₁ := Nat.mul_le_mul_right (r - 1) hh
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one] at h₁
  have h₂ : (13 : ℝ) * r ≤ 2 * e := by exact_mod_cast (show 13 * r ≤ 2 * e by omega)
  linarith

/-- Pair five windows of the new period from the highest permissible
top. The remaining prefix fits in one minimum period, so its mass is
bounded by projecting ten, twelve or fourteen copies. -/
private theorem eighth_plateau_nineteen_five (D : EighthPlateauData U S P a s)
    (hl : 4 / 75 ≤ a) (hu : a ≤ 23 / 420) {Y : ℝ} (hc : WindowPairCap P Y)
    (hlo : 1 / 9 ≤ a + Y) (hhi : Y ≤ 23 / 60 - 6 * a) : False := by
  have hrev {t : ℝ} (ht : t ≤ 23 / 60) (ht' : 4 * t ≤ 1 + 9 * Y) :
      1 / 12 - (23 / 60 - t) - 5 * Y / 4 ≤ P (t - 5 * Y) := by
    have hw := reverseWindows D.hP.toIsProfile (by linarith : 0 ≤ Y) hc t 5
      (by linarith) (by push_cast; linarith)
    rw [sum_windowMass_range] at hw
    push_cast at hw
    linarith [D.hm, profile_monotone D.hP.toIsProfile D.hu.le,
      profile_sub_le D.hP.toIsProfile ht]
  rcases le_total Y (8 / 135) with h | h
  · have hm := hrev (by linarith : (1 + 9 * Y) / 4 ≤ 23 / 60) (by linarith)
    have hp := eighth_plateau_nineteen_project (t := (1 + 9 * Y) / 4 - 5 * Y) D 10
      (by decide) (by linarith) (by linarith) (by push_cast; linarith)
    push_cast at hp
    rcases le_max_iff.mp hp with hp | hp <;> linarith
  have hm := hrev le_rfl (by linarith)
  rcases le_total Y (1 / 16) with h' | h'
  · have hp := eighth_plateau_nineteen_project (t := 23 / 60 - 5 * Y) D 12
      (by decide) (by linarith) (by linarith) (by push_cast; linarith)
    push_cast at hp
    rcases le_max_iff.mp hp with hp | hp <;> linarith
  have hp := eighth_plateau_nineteen_project (t := 23 / 60 - 5 * Y) D 14
    (by decide) (by linarith) (by linarith) (by push_cast; linarith)
  push_cast at hp
  rcases le_max_iff.mp hp with hp | hp <;> linarith

/-- Six windows leave a positive prefix with greatest member of
scale Y. If a + Y is below one ninth, three windows of that period
leave more mass than sites. Otherwise five windows of period Y
contradict the projection bound. -/
theorem eighth_plateau_nineteen_low (D : EighthPlateauData U S P a s)
    (hl : 1 / 19 ≤ a) (hu : a < 1 / 18) (hc : LongThirdCap U S P) : False := by
  have hx := leastPositive_actualPeriod D.hP D.ha
  have hm := eighth_plateau_fixed D (hc hx) 6 le_rfl (by push_cast; linarith)
  push_cast at hm
  have hp : 0 < P (23 / 60 - 6 * a) := by linarith
  obtain ⟨y, Y, hay, hY, he, hy, _, hev⟩ := exists_prefixTop D.hP (by linarith) hp
  have ha : 4 / 75 ≤ a := by
    by_contra! ha
    rcases le_total a (53 / 1000) with h | h
    · have hq := eighth_plateau_nineteen_project (t := 23 / 60 - 6 * a) D 15
        (by decide) (by linarith) (by linarith) (by push_cast; linarith)
      push_cast at hq
      rcases le_max_iff.mp hq with hq | hq <;> linarith
    have hq := eighth_plateau_nineteen_project (t := 23 / 60 - 6 * a) D 16
      (by decide) (by linarith) (by linarith) (by push_cast; linarith)
    push_cast at hq
    rcases le_max_iff.mp hq with hq | hq <;> linarith
  have hy' : IsActualPeriod U S y Y :=
    ⟨hev.mono fun _ hn => (mem_prefixMembers.mp hn.2.1).2, hy, by linarith⟩
  rcases le_or_gt (1 / 9) (a + Y) with h | h
  · exact eighth_plateau_nineteen_five D ha (by linarith) (hc hy') h hY
  have hxy : IsActualPeriod U S (fun n => leastPositive (S n) + y n) (a + Y) := by
    refine ⟨(hx.mem.and hy'.mem).mono fun n hn => (S n).add_mem hn.1 hn.2, ?_, by linarith⟩
    simpa only [Nat.cast_add, add_div] using hx.tendsto.add hy
  have hr := eighth_plateau_reverse D (hc hxy) hxy.pos.le 3 le_rfl (by
    push_cast
    linarith [D.hu])
  push_cast at hr
  have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
  have hcut : a ≤ s - 3 * (a + Y) := by
    by_contra! hlt
    linarith [hz _ hlt.le]
  linarith [D.hu, hz a le_rfl, profile_sub_le D.hP.toIsProfile hay,
    profile_sub_le D.hP.toIsProfile hcut]

end Erdos361.Reciprocal
