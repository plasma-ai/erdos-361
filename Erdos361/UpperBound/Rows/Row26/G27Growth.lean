module

public import Erdos361.UpperBound.Rows.Row26.G27Shell
public import Erdos361.Certificates.T5bSevenfold.Checker
public import Erdos361.UpperBound.Rows.Row26.Basic

import Erdos361.UpperBound.Anchors.A1.SixIndex
import Erdos361.UpperBound.Rows.Row19.PrimeRanks
import Erdos361.UpperBound.Rows.Row26.G27GrowthData
import Erdos361.UpperBound.Rows.Row26.G27ShellGates
import Erdos361.UpperBound.Rows.Row3.DoubleGrowth
import Erdos361.UpperBound.Rows.Row3.Doubling
import Erdos361.UpperBound.Rows.T5b.Sevenfold
import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The fixed-order growth comparison of the G27 order-thirteen range

A fixed quotient gives `ρ = j/e` and `η = 1/e`. The fourth physical prefix costs at most
`ρ (s - 4a)`, while the second window costs at most `a/4` and
`(1/2 - 2ρ + η) a`. Maximizing these bounds over `ρ) suffices from order 20.
Below order 20 the same bounds close every rank except `(13, 2)` after checking the affine
corners. At that rank the scalar bound works through `597/10000`. The unshortened
physical tails in the two-label quotient account for the rest on two cutoff slabs. -/

@[expose] public section

open Filter
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.G27

open Shared Certificates Certificates.T5bSevenfold A1

private def growthCoeff (e j : ℕ) : ℚ :=
  1 / 2 + min (1 / 4) (1 / 2 - (2 * ((j : ℚ) / e) - 1 / e)) - 4 * ((j : ℚ) / e)

private theorem fixed_growth_corners :
    ∀ e j : Fin 20, ¬ e.val ∣ 4620 → 1 ≤ j.val → j.val ≤ e.val →
      ¬ (e.val = 13 ∧ j.val = 2) →
      let x := (j.val : ℚ) / e.val - 4 / 13
      let y := growthCoeff e.val j.val
      x * (7 / 23) + y * (59 / 1050) ≤ -1 / 26 ∧
      x * (7 / 23) + y * (631 / 10000) ≤ -1 / 26 ∧
      x * (11 / 36) + y * (59 / 1050) ≤ -1 / 26 ∧
      x * (11 / 36) + y * (631 / 10000) ≤ -1 / 26 := by
  decide +kernel

private theorem fixed_growth_le {s a : ℝ} {e j : ℕ} (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36)
    (ha₀ : 59 / 1050 ≤ a) (ha₁ : a ≤ 631 / 10000) (hD : ¬ e ∣ 4620)
    (hj₀ : 1 ≤ j) (hj₁ : j ≤ e) (hex : ¬ (e = 13 ∧ j = 2)) :
    a / 2 + min (1 / 4) (1 / 2 - (2 * ((j : ℝ) / e) - 1 / e)) * a +
      ((j : ℝ) / e) * (s - 4 * a) ≤ Row26.bound s := by
  set ρ : ℝ := j / (e : ℝ)
  set η : ℝ := 1 / (e : ℝ)
  have hW : 0 ≤ s - 4 * a := by linarith
  rcases le_or_gt 20 e with he₂₀ | he₂₀
  · have hη : η ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast he₂₀)
    set θ : ℝ := 1 / 8 + η / 2 with hθ
    have hlarge : 3 * a / 4 + θ * (s - 4 * a) ≤ Row26.bound s := by
      have hmul := mul_le_mul_of_nonneg_right (show θ ≤ 3 / 20 by rw [hθ]; linarith) hW
      unfold Row26.bound
      linarith
    rcases le_total ρ θ with h | h
    · have hmin := mul_le_mul_of_nonneg_right
        (min_le_left (1 / 4 : ℝ) (1 / 2 - (2 * ρ - η))) (by linarith : 0 ≤ a)
      have hmul := mul_le_mul_of_nonneg_right h hW
      linarith
    · have hmin := mul_le_mul_of_nonneg_right
        (min_le_right (1 / 4 : ℝ) (1 / 2 - (2 * ρ - η))) (by linarith : 0 ≤ a)
      have hmul := mul_le_mul_of_nonneg_right h (show 0 ≤ 2 * a - (s - 4 * a) by linarith)
      have hθ' : 2 * θ * a = a / 4 + η * a := by rw [hθ]; ring
      linarith
  · obtain ⟨h00, h01, h10, h11⟩ := fixed_growth_corners ⟨e, he₂₀⟩ ⟨j, hj₁.trans_lt he₂₀⟩
      hD hj₀ hj₁ hex
    let α := ρ - 4 / 13
    let β := 1 / 2 + min (1 / 4) (1 / 2 - (2 * ρ - η)) - 4 * ρ
    have cast_corner {v b : ℚ}
        (h : ((j : ℚ) / e - 4 / 13) * v + growthCoeff e j * b ≤ -1 / 26) :
        α * (v : ℝ) + β * (b : ℝ) ≤ -1 / 26 := by
      have hR : ((((j : ℚ) / e - 4 / 13) * v + growthCoeff e j * b : ℚ) : ℝ) ≤
          ((-1 / 26 : ℚ) : ℝ) := by exact_mod_cast h
      simpa [α, β, ρ, η, growthCoeff, Rat.cast_min] using hR
    have h := Row19.le_of_corners (α := α) (β := β) (γ := -1 / 26) hs₀ hs₁ ha₀ ha₁
      (by simpa using cast_corner h00) (by simpa using cast_corner h01)
      (by simpa using cast_corner h10) (by simpa using cast_corner h11)
    dsimp [α, β] at h
    unfold Row26.bound
    linarith

/-- A two-label quotient at order thirteen is bounded by the certified unshortened tails
on a cutoff slab. -/
theorem growth13_of_slab {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} {G : Spec} {cases : List (ℕ × ℕ × List ℕ × List A15Powers.Choice)}
    {B : Finset (ZMod 13)} (hP : StandingProfile U S P a)
    (hD : ∀ᶠ n in U, G.modulus ∣ n) (ha : 0 < a)
    (ha₀ : (G.low.val : ℝ) ≤ a) (hq : a ≤ s - 3 * a) (hq₇ : 7 * (s - 3 * a) < 1)
    (hcut : s ≤ G.cutoff.val) (hlow : (G.low.val : ℝ) ≤ G.cutoff.val)
    (hcap : s - 3 * a ≤ G.cap.val) (hbench : (G.bench.val : ℝ) ≤ Row26.bound s)
    (hcard : B.card = 2) (hB₀ : 0 ∈ B) (hok : G.exactOK cases 13 2 = true)
    (hpair : G.pair 13 2 = NQ.ofFrac 26 26)
    (htail : ∀ H, 2 * (s - 3 * a) - a < H →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod 13) ∈ B + B → H * n ≤ z → z ∈ S n)
    (hrep : ∀ᶠ n in U, ∀ r ∈ B, ∃ z ∈ S n, (z : ℝ) ≤ (s - 3 * a) * n ∧ (z : ZMod 13) = r) :
    P s ≤ Row26.bound s := by
  obtain ⟨b, hb⟩ := exists_eventually_eq_of_finite U (fun n => (n : ZMod 13))
  have hmiss : b ∉ sumFinset (fun _ : Fin 7 => B) := by
    intro hmem
    have ht := Row3.nsmul_tail ha.le (by linarith) htail hrep 5 1 (by norm_num; linarith)
    obtain ⟨n, hn, hbn, hnS⟩ := (ht.and (hb.and hP.omits)).exists
    rw [sumFinset_const, ← hbn] at hmem
    exact hnS (hn n hmem (by simp))
  have hok' : G.exactOK cases 13 B.card = true := by rw [hcard]; exact hok
  refine (profile_monotone hP.toIsProfile hcut).trans
    ((T5b.exact_profile_le hP (by norm_num) hB₀ hmiss hb hD hok' ?_ ha₀ hlow).trans hbench)
  intro _ h hh r hr ε hε
  have hheight : ((A15Powers.height (G.gate 13 0 B.card) h).val : ℝ) = h * G.cap.val := by
    rw [T5b.Spec.gate_height, hcard, hpair]
    have hzero : NQ.tsub (NQ.nsmul 2 (NQ.ofFrac 26 26)) (NQ.ofNat 2) = NQ.ofFrac 0 26 := rfl
    have htest : NQ.le (NQ.ofNat 1) (NQ.nsmul (h.div 2) (NQ.ofFrac 0 26)) = false := by
      simp [NQ.le, NQ.nsmul, NQ.ofNat, NQ.ofFrac, NQ.den]
      decide
    rw [hzero, htest, ite_eq_right Bool.false_ne_true]
  rw [sumFinset_const] at hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hh
  have hkm : (2 + k : ℕ) = k + 2 := Nat.add_comm _ _
  rw [hkm] at hheight hr
  have hH : ((k + 2 : ℕ) : ℝ) * (s - 3 * a) - a <
      ((k + 2 : ℕ) : ℝ) * (G.cap.val : ℝ) + ε := by
    push_cast
    have hmul := mul_le_mul_of_nonneg_left hcap (show (0 : ℝ) ≤ (k : ℝ) + 2 by positivity)
    linarith
  have htails := Row3.nsmul_tail ha.le (by linarith) htail hrep k
    (((k + 2 : ℕ) : ℝ) * G.cap.val + ε) (by push_cast at hH ⊢; linarith only [hH])
  filter_upwards [htails] with n hn z hz hZ
  rw [one_mul] at hz
  rw [hkm, hheight] at hZ
  exact hn z (hz.symm ▸ hr) hZ

private theorem growth13 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {s a : ℝ}
    {B : Finset (ZMod 13)} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 4620 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36) (ha₀ : 597 / 10000 ≤ a) (ha₁ : a ≤ 631 / 10000)
    (hcard : B.card = 2) (hB₀ : 0 ∈ B)
    (htail : ∀ H, 2 * (s - 3 * a) - a < H →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod 13) ∈ B + B → H * n ≤ z → z ∈ S n)
    (hrep : ∀ᶠ n in U, ∀ r ∈ B, ∃ z ∈ S n, (z : ℝ) ≤ (s - 3 * a) * n ∧ (z : ZMod 13) = r) :
    P s ≤ Row26.bound s := by
  rcases le_total s (505 / 1656) with hs | hs
  · refine growth13_of_slab (G := g27GrowthLeft) hP hD (by linarith) ?_ (by linarith)
      (by linarith) ?_ ?_ ?_ ?_ hcard hB₀ g27GrowthLeft_ok rfl htail hrep
    all_goals norm_num [g27GrowthLeft, NQ.val_ofFrac, Row26.bound]
    all_goals linarith
  · refine growth13_of_slab (G := g27GrowthRight) hP hD (by linarith) ?_ (by linarith)
      (by linarith) ?_ ?_ ?_ ?_ hcard hB₀ g27GrowthRight_ok rfl htail hrep
    all_goals norm_num [g27GrowthRight, NQ.val_ofFrac, Row26.bound]
    all_goals linarith

/-- The order-thirteen growth comparison follows from the doubled window cap. -/
theorem thirteen_growth {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 4620 ∣ n) (hs₀ : 7 / 23 ≤ s)
    (hs₁ : s ≤ 11 / 36) (ha₀ : 59 / 1050 ≤ a) (ha₁ : a ≤ 631 / 10000)
    (hscore : a ≤ 8 * Row26.bound s / 7) (hpair : WindowPairCapUpTo P a s) :
    P s ≤ Row26.bound s := by
  have ha : 0 < a := by linarith
  rcases Row3.doubled_dichotomy (q := s - 3 * a) hP ha hD (by linarith) (by linarith) with
    hgrow | ⟨e, B, he, heD, hB₀, hw, hprefix, -, htail, -, hrep⟩
  · exact thirteen_growth_diverging hP hD hs₀ hs₁ ha₀ ha₁ hscore hpair hgrow
  have hepos : (0 : ℝ) < e := by exact_mod_cast he
  have hj : 1 ≤ B.card := Finset.card_pos.mpr ⟨0, hB₀⟩
  have hj' : B.card ≤ e := by
    have : NeZero e := ⟨he.ne'⟩
    simpa using Finset.card_le_univ B
  have h02 := hpair s (s - 2 * a) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
  have h11 := hpair (s - a) (s - a) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have h1w := hpair (s - a) (2 * (s - 3 * a)) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have hp := hprefix (s - 3 * a) (by linarith) le_rfl
  set ρ : ℝ := (B.card : ℝ) / e with hρ
  set η : ℝ := (1 : ℝ) / e with hη
  have hp' : P (s - 3 * a) ≤ ρ * (s - 4 * a) := by
    rw [hρ, div_mul_eq_mul_div, le_div_iff₀ hepos]
    linarith
  have hw' : (2 * ρ - η) * a ≤ windowMass P a (2 * (s - 3 * a)) := by
    have hjcast : ((2 * B.card - 1 : ℕ) : ℝ) = 2 * B.card - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have heq : (2 * ρ - η) * a = (2 * B.card - 1) * a / e := by
      rw [hρ, hη]
      field_simp
    rw [hjcast, mul_comm (e : ℝ)] at hw
    rw [heq, div_le_iff₀ hepos]
    exact hw
  have hsum : P s ≤ a / 2 + windowMass P a (s - a) + P (s - 3 * a) := by
    simp only [windowMass] at h02 ⊢
    rw [show s - 2 * a - a = s - 3 * a by ring] at h02
    rw [show s - a - a = s - 2 * a by ring]
    linarith
  by_cases hex : e = 13 ∧ B.card = 2
  · obtain ⟨rfl, hB⟩ := hex
    rcases le_total a (597 / 10000) with ha' | ha'
    · rw [hρ, hB] at hp'
      norm_num at hp'
      linarith [show 3 * a / 4 + (2 / 13) * (s - 4 * a) ≤ Row26.bound s by
        unfold Row26.bound; linarith]
    · exact growth13 hP hD hs₀ hs₁ ha' ha₁ hB hB₀ htail hrep
  have hz : windowMass P a (s - a) ≤ min (1 / 4) (1 / 2 - (2 * ρ - η)) * a := by
    rw [min_mul_of_nonneg _ _ ha.le]
    exact le_min (by linarith) (by linarith)
  exact (show P s ≤ _ by linarith).trans (fixed_growth_le hs₀ hs₁ ha₀ ha₁ heD hj hj' hex)

/-- The order-thirteen shell and growth scales follow from the doubled window estimate. -/
theorem thirteen {s : ℝ} (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36)
    (hdoubled : ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
      StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n) → (4 * s - 1) / 5 ≤ a →
      a ≤ min (631 / 10000) (8 * Row26.bound s / 7) → Row26.bound s < P s → WindowPairCapUpTo P a s) :
    ScaledPrefixBound 4620 s (Row26.bound s) ((4 * s - 1) / 5)
      (min (631 / 10000) (8 * Row26.bound s / 7)) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ ha₀ ha₁ hex => ?_
  have hD := hclass.mono fun _ hn => hn.1
  have hpair := hdoubled U S P a hP hD ha₀ ha₁ hex
  refine hex.not_ge ?_
  rcases le_total a (107 / 2000) with ha | ha
  · exact thirteen_shell_six hP hD hs₀ hs₁ ha₀ ha hpair
      (thirteen_sixfold hP hclass hs₀ hs₁ ha₀ ha hex)
  rcases le_total a (59 / 1050) with ha' | ha'
  · exact thirteen_shell_seven hP hD hs₀ hs₁ ha₀ ha ha' hpair
      (thirteen_sevenfold hP hclass hs₀ hs₁ ha ha' hex)
  exact thirteen_growth hP hD hs₀ hs₁ ha' (ha₁.trans (min_le_left _ _))
    (ha₁.trans (min_le_right _ _)) hpair

end Erdos361.G27
