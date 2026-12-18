module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.PrimeConductorCertificate
import Erdos361.UpperBound.Rows.Row22.CeilingDuals
import Erdos361.UpperBound.Rows.T7.Ceilings
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Zero-label ceilings on the row 22 ramp -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row22

open Shared

/-- The prime conductor test on the row 22 ramp, with the benchmark at the moving cutoff. -/
private theorem primeTail_excluded {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s C : ℝ} {p : ℕ} [Fact p.Prime] (hp : p = 11 ∨ p = 13)
    (hP : StandingProfile U S P a) (hs₁ : 91 / 240 ≤ s) (hex : (4 * s - 3 / 5) / 11 < P s)
    (hC : 0 ≤ C) (hC₂ : C ≤ 1 - 2 * s)
    (hcheck : ∀ J ≤ p - 1, let L := (primeConductorRankBound p J : ℝ)
      max (((J : ℝ) + 1) * s - L) (((J : ℝ) + 1) * s - L + (L - 1) * C) ≤
        (p : ℝ) * ((4 * s - 3 / 5) / 11)) : ¬ LabelTail U S p 0 C := by
  intro htail
  let _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨b, hb⟩ := eventually_targetLabel U p
  have hb₀ : b ≠ 0 := by
    rintro rfl
    linarith [one_le_of_labelTail_target hP hb htail]
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := s) (by linarith) p
  exact hex.not_ge (profile_le_of_primeConductorRanks Shared.sumsetGrowth hP hL (by linarith) hb
    hb₀ hC (by linarith) hC₂ htail (primeConductorRankBound p)
    (fun _ hJ => primeRankLower_certified hp hJ) hcheck)

/-- On the ramp, an excess excludes a zero-label tail modulo 11 from 1 - 2s. -/
theorem not_labelTail_eleven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70) (hex : (4 * s - 3 / 5) / 11 < P s) :
    ¬ LabelTail U S 11 0 (1 - 2 * s) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  refine primeTail_excluded (Or.inl rfl) hP hs₁ hex (by linarith) le_rfl ?_
  intro J hJ
  dsimp only
  refine max_le ?_ ?_ <;> interval_cases J <;> norm_num [primeConductorRankBound] <;> linarith

/-- On the ramp, an excess excludes a zero-label tail modulo 13 from 1/5. -/
theorem not_labelTail_thirteen {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70) (hex : (4 * s - 3 / 5) / 11 < P s) :
    ¬ LabelTail U S 13 0 (1 / 5) := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  refine primeTail_excluded (Or.inr rfl) hP hs₁ hex (by norm_num) (by linarith) ?_
  intro J hJ
  dsimp only
  refine max_le ?_ ?_ <;> interval_cases J <;> norm_num [primeConductorRankBound] <;> linarith

/-- The order-thirteen ceiling interpolates from 7/30 to 1/5 on the ramp. -/
noncomputable def ceilingThirteen (s : ℝ) : ℝ := 7 / 30 - 56 / 11 * (s - 91 / 240)

/-- The affine order-thirteen ceiling is excluded throughout the ramp. -/
theorem not_labelTail_thirteen_affine {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70) (hex : (4 * s - 3 / 5) / 11 < P s) :
    ¬ LabelTail U S 13 0 (ceilingThirteen s) := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  refine primeTail_excluded (Or.inr rfl) hP hs₁ hex
    (by unfold ceilingThirteen; linarith) (by unfold ceilingThirteen; linarith) ?_
  intro J hJ
  dsimp only
  refine max_le ?_ ?_ <;> interval_cases J <;>
    norm_num [primeConductorRankBound, ceilingThirteen] <;> linarith

/-- On multiples of 420, an excess excludes a zero-label tail from 7/20 at orders 8 and 9. -/
theorem not_labelTail_eight_nine {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {e : ℕ} (he : e = 8 ∨ e = 9) (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70)
    (ha : 0 ≤ a) (hex : (4 * s - 3 / 5) / 11 < P s) : ¬ LabelTail U S e 0 (7 / 20) := by
  intro htail
  have he0 : 0 < e := by rcases he with rfl | rfl <;> norm_num
  let _ : NeZero e := ⟨he0.ne'⟩
  obtain ⟨b, hb⟩ := eventually_targetLabel U e
  have hb0 : b ≠ 0 := by
    rintro rfl
    linarith [one_le_of_labelTail_target hP hb htail]
  have hmul (d : ℕ) (hd : d ∣ 420) : ∃ x : ZMod e, b = d * x := by
    obtain ⟨n, hn, hbn⟩ := (h420.and hb).exists
    obtain ⟨m, rfl⟩ := hd.trans hn
    exact ⟨m, by rw [← hbn]; push_cast; ring⟩
  obtain ⟨u, u', huu, bn, hbn, hub⟩ := T7.exists_ceilingUnit (C := 7 / 20)
    (he.elim (fun h => Or.inl ⟨h, rfl⟩) (fun h => Or.inr (Or.inl ⟨h, rfl⟩)))
    hb0 (hmul 3 (by norm_num)) (hmul 4 (by norm_num))
  have has : a ≤ s := by
    by_contra! h
    have := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale s h.le
    linarith
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := s) (by linarith) e
  have hrowsε (ε : ℝ) (hε : 0 < ε) (hεs : 7 / 20 + ε < s) := pairCapRows U S P a s
    (7 / 20 + ε) e b {0} (fun _ => 0) μ hP he0 (by linarith) (by linarith) (by linarith) has
    (Finset.mem_singleton_self 0) (by simp) hb
    ((htail ε hε).mono fun n hn z hz hzh => hn z (Finset.mem_singleton.mp hz) (by simpa using hzh))
    hL.mass
  have hrows : TopRows e b μ := by
    obtain ⟨hempty, hpack, -, hzero, -⟩ := hrowsε ((s - 7 / 20) / 2) (by linarith) (by linarith)
    refine ⟨by simpa using hempty 0 (Finset.mem_singleton_self 0),
      fun r => (hpack r).trans (by linarith), fun k w hk hw hwb => ?_, fun k w hk hw hwb => ?_⟩
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨-, -, htl, -, -⟩ := hrowsε (min ε ((s - 7 / 20) / 2)) (lt_min hε (by linarith))
        (by linarith [min_le_right ε ((s - 7 / 20) / 2)])
      have h := htl k w hk hw (by rw [hwb, sub_self]; exact Finset.mem_singleton_self 0)
      have hks := mul_le_mul_of_nonneg_left hs₂ (show (0 : ℝ) ≤ k by positivity)
      linarith [min_le_left ε ((s - 7 / 20) / 2)]
    · have h := hzero k w hk hw hwb
      have hm : max 0 (7 / 20 + (s - 7 / 20) / 2 - s) = 0 := max_eq_left (by linarith)
      have hks := mul_le_mul_of_nonneg_left hs₂ (show (0 : ℝ) ≤ k by positivity)
      rw [hm, add_zero] at h
      exact h.trans (add_le_add hs₂ (max_le_max_left _ (sub_le_sub_right hks 1)))
  have hcancel (x : ZMod e) : u' * (u * x) = x := by
    rw [← mul_assoc, mul_comm u' u, huu, one_mul]
  have hword {k : ℕ} (w : Fin k → ZMod e) (hw : ∀ i, w i ≠ 0 ∧ 0 < μ (u' * w i)) (i : Fin k) :
      u' * w i ≠ 0 ∧ 0 < μ (u' * w i) :=
    ⟨fun h => (hw i).1 (by rw [← one_mul (w i), ← huu, mul_assoc, h, mul_zero]), (hw i).2⟩
  have hsum {k : ℕ} (w : Fin k → ZMod e) (hw : ∑ i, w i = u * b) : ∑ i, u' * w i = b := by
    rw [← Finset.mul_sum, hw, hcancel]
  have hunit : TopRows e (u * b) (fun x => μ (u' * x)) := by
    refine ⟨by simpa only [hcancel] using hrows.empty, fun r => hrows.pack _,
      fun k w hk hw hwb => hrows.tail k (fun i => u' * w i) hk (hword w hw) (hsum w hwb),
      fun k w hk hw hwb => ?_⟩
    simpa only [mul_zero] using hrows.zero k (fun i => u' * w i) hk (hword w hw) (hsum w hwb)
  rw [hub] at hunit
  have hcert : ∑ x, μ (u' * x) ≤ e / 12 := by
    rcases hbn with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩
    · exact top_bound_eight (fun _ => labelMass_nonneg hL _) hunit
    · exact top_bound_nine (fun _ => labelMass_nonneg hL _) hunit
    · omega
    · omega
  have hperm : ∑ x, μ (u' * x) = ∑ r, μ r := by
    refine Fintype.sum_bijective (fun x => u' * x) ⟨fun x y h => ?_, fun y => ⟨u * y, hcancel y⟩⟩
      _ _ fun _ => rfl
    have h' := congrArg (u * ·) h
    simp only [← mul_assoc, huu, one_mul] at h'
    exact h'
  rw [hperm, sum_labelMass hP.toIsProfile hL] at hcert
  have he' : (0 : ℝ) < e := by exact_mod_cast he0
  have hPcap : P s ≤ 1 / 12 := (mul_le_mul_iff_right₀ he').mp (by linarith only [hcert])
  linarith only [hex, hPcap, hs₁]

end Erdos361.Row22
