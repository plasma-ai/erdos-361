module

public import Erdos361.Exact.FifthProfileResidualData
import Erdos361.Exact.FifthProfileResidualHigh
import Erdos361.Exact.FifthProfileResidualDonor
import Erdos361.Exact.FifthProfileResidualRows
import Erdos361.Exact.FifthProfileResidualCert
import Erdos361.UpperBound.Outer.LowBands.Physical
import Mathlib.Tactic.NormNum

/-! # Strict residual exclusion at the fifth-band join -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.LowBandsDense (Support)

/-- The two donor ranges and the single-row range are excluded
directly. On all other scales the corrected row sums stay uniformly
below one forty-second, including after the limiting correction. -/
theorem fifth_profile_residual {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (D : FifthProfileData U S P a s) (ha : a ≤ 5 / 42)
    (hlarge : FifthLargeTop U S) : False := by
  rcases lt_or_ge a (2 / 21) with hu | hu
  case inr => exact fifth_profile_residual_high D hlarge hu ha
  rcases lt_or_ge a (5 / 63) with hl | hl
  case inr => exact fifth_profile_residual_donor D hlarge (Or.inr ⟨hl, hu.le⟩)
  have hout : ∀ᶠ n in U, ¬ (5 / 84 ≤ (leastPositive (S n) : ℝ) / n ∧
      (leastPositive (S n) : ℝ) / n ≤ 1 / 16) := by
    rcases lt_or_ge a (5 / 84) with h | h
    · filter_upwards [D.hP.scale.eventually (gt_mem_nhds h)] with n hn
      exact fun h' => hn.not_ge h'.1
    rcases le_or_gt a (1 / 16) with h' | h'
    · exact (fifth_profile_residual_donor D hlarge (Or.inl ⟨h, h'⟩)).elim
    filter_upwards [D.hP.scale.eventually (lt_mem_nhds h')] with n hn
    exact fun h'' => hn.not_ge h''.2
  have htop : ∀ᶠ n : ℕ in U, ∃ d, 52 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      Support d 5 (rowResidues (S n) d ⌊bandJoin 5 * n⌋₊) := by
    rw [show bandJoin 5 = 4 / 21 by norm_num [bandJoin, bandBaseline]]
    filter_upwards [hlarge.1] with n hn
    obtain ⟨d, hd, hdx, hdn, hsup, _⟩ := hn
    exact ⟨d, hd, hdx, hdn, hsup⟩
  have hsparse := fifth_donor_sparse D hlarge
  rw [← show bandJoin 5 = 4 / 21 by norm_num [bandJoin, bandBaseline]] at hsparse
  apply fifth_residual_limit D (K := 100000000) (q := 238095 / 10000000) (by norm_num)
  filter_upwards [D.hP.omits, D.hP.le_atTop (eventually_gt_atTop 0), D.hd, D.hx, htop,
    hsparse, D.hP.scale.eventually (gt_mem_nhds hl), hout]
    with n hm hn hd hx ⟨d, hd₀, hdx, hdn, hsup⟩ hf hs ho
  have hmin (y : ℕ) (hy : y ∈ S n) (hy₀ : 0 < y) : leastPositive (S n) ≤ y :=
    Nat.sInf_le ⟨hy₀, hy⟩
  rcases lt_or_ge d 100000000 with h | h
  · exact fifth_residual_rows true hn hx (leastPositive_mem hx) hmin hm (by decide) hd hf
      hd₀ hdx hsup hdn h hs ho (fifth_residual_cover true)
  · exact fifth_residual_rows false hn hx (leastPositive_mem hx) hmin hm (by decide) hd hf
      hd₀ hdx hsup hdn h hs ho (fifth_residual_cover false)

end Erdos361.Reciprocal
