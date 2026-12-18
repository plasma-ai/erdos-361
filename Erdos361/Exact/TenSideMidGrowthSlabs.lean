module

public import Erdos361.Exact.TenSideMidData
import Erdos361.Certificates.Row26Left.GrowthThirteen
import Erdos361.UpperBound.Anchors.A1.SixIndex
import Erdos361.UpperBound.Rows.Row26.G27GrowthData
import Erdos361.UpperBound.Rows.Row3.DoubleGrowth
import Erdos361.UpperBound.Rows.T5b.Sevenfold
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict widths for a two-label support of order thirteen

The width witnesses on the four slabs pass with smaller rational
benchmarks. This gives strict bounds even at the left endpoints.
-/

@[expose] public section

open Filter
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Reciprocal

open Shared Certificates Certificates.Row26Left Certificates.T5bSevenfold A1

private def slab0 : Spec := { growthFirst with bench := NQ.ofFrac 5430 100000 }

private theorem slab0_ok : slab0.exactOK growthFirstCases 13 2 = true := by
  decide +kernel

private def slab1 : Spec := { growthSecond with bench := NQ.ofFrac 5480 100000 }

private theorem slab1_ok : slab1.exactOK growthSecondCases 13 2 = true := by
  decide +kernel

private def slab2 : Spec := { g27GrowthLeft with bench := NQ.ofFrac 5510 100000 }

private theorem slab2_ok : slab2.exactOK g27GrowthLeftCases 13 2 = true := by
  decide +kernel

private def slab3 : Spec := { g27GrowthRight with bench := NQ.ofFrac 5532 100000 }

private theorem slab3_ok : slab3.exactOK g27GrowthRightCases 13 2 = true := by
  decide +kernel

/-- A two-label quotient at order thirteen is bounded by the certified unshortened tails
on a cutoff slab. -/
private theorem growth13_of_slab {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} {G : Spec} {cases : List (ℕ × ℕ × List ℕ × List A15Powers.Choice)}
    {B : Finset (ZMod 13)} (hP : StandingProfile U S P a)
    (hD : ∀ᶠ n in U, G.modulus ∣ n) (ha : 0 < a)
    (ha₀ : (G.low.val : ℝ) ≤ a) (hq : a ≤ s - 3 * a) (hq₇ : 7 * (s - 3 * a) < 1)
    (hcut : s ≤ G.cutoff.val) (hlow : (G.low.val : ℝ) ≤ G.cutoff.val)
    (hcap : s - 3 * a ≤ G.cap.val) (hbench : (G.bench.val : ℝ) < (4 * s - 1 / 2) / 13)
    (hcard : B.card = 2) (hB₀ : 0 ∈ B) (hok : G.exactOK cases 13 2 = true)
    (hpair : G.pair 13 2 = NQ.ofFrac 26 26)
    (htail : ∀ H, 2 * (s - 3 * a) - a < H →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod 13) ∈ B + B → H * n ≤ z → z ∈ S n)
    (hrep : ∀ᶠ n in U, ∀ r ∈ B, ∃ z ∈ S n, (z : ℝ) ≤ (s - 3 * a) * n ∧ (z : ZMod 13) = r) :
    P s < (4 * s - 1 / 2) / 13 := by
  obtain ⟨b, hb⟩ := exists_eventually_eq_of_finite U (fun n => (n : ZMod 13))
  have hmiss : b ∉ sumFinset (fun _ : Fin 7 => B) := by
    intro hmem
    have ht := Row3.nsmul_tail ha.le (by linarith) htail hrep 5 1 (by norm_num; linarith)
    obtain ⟨n, hn, hbn, hnS⟩ := (ht.and (hb.and hP.omits)).exists
    rw [sumFinset_const, ← hbn] at hmem
    exact hnS (hn n hmem (by simp))
  have hok' : G.exactOK cases 13 B.card = true := by rw [hcard]; exact hok
  refine lt_of_le_of_lt ((profile_monotone hP.toIsProfile hcut).trans
    (T5b.exact_profile_le hP (by norm_num) hB₀ hmiss hb hD hok' ?_ ha₀ hlow)) hbench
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

/-- A two-label quotient at order thirteen cannot attain equality
after the scalar width bound stops applying. -/
theorem ten_side_mid_growth_thirteen {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {s a : ℝ} {B : Finset (ZMod 13)}
    (D : TenSideMidRamp U S P a s) (ha₀ : 597 / 10000 ≤ a) (ha₁ : a ≤ 63 / 1000)
    (hcard : B.card = 2) (hB₀ : 0 ∈ B)
    (htail : ∀ H, 2 * (s - 3 * a) - a < H →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod 13) ∈ B + B → H * n ≤ z → z ∈ S n)
    (hrep : ∀ᶠ n in U, ∀ r ∈ B, ∃ z ∈ S n, (z : ℝ) ≤ (s - 3 * a) * n ∧ (z : ZMod 13) = r) :
    False := by
  have hs₀ := D.hl
  have hs₁ := D.hu
  have hD := D.hS.mono fun _ hn => hn.1
  apply D.hm.not_lt
  rcases le_total s (6139 / 20240) with hs0 | hs0
  · refine growth13_of_slab (G := slab0) D.hP hD (by linarith) ?_ (by linarith)
      (by linarith) ?_ ?_ ?_ ?_ hcard hB₀ slab0_ok rfl htail hrep
    all_goals norm_num [slab0, growthFirst, NQ.val_ofFrac]
    all_goals linarith
  rcases le_total s (7 / 23) with hs1 | hs1
  · refine growth13_of_slab (G := slab1) D.hP hD (by linarith) ?_ (by linarith)
      (by linarith) ?_ ?_ ?_ ?_ hcard hB₀ slab1_ok rfl htail hrep
    all_goals norm_num [slab1, growthSecond, NQ.val_ofFrac]
    all_goals linarith
  rcases le_total s (505 / 1656) with hs2 | hs2
  · refine growth13_of_slab (G := slab2) D.hP hD (by linarith) ?_ (by linarith)
      (by linarith) ?_ ?_ ?_ ?_ hcard hB₀ slab2_ok rfl htail hrep
    all_goals norm_num [slab2, g27GrowthLeft, NQ.val_ofFrac]
    all_goals linarith
  · refine growth13_of_slab (G := slab3) D.hP hD (by linarith) ?_ (by linarith)
      (by linarith) ?_ ?_ ?_ ?_ hcard hB₀ slab3_ok rfl htail hrep
    all_goals norm_num [slab3, g27GrowthRight, NQ.val_ofFrac]
    all_goals linarith

end Erdos361.Reciprocal
