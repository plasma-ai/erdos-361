module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Exact.SevenEndDonorProjection
import Erdos361.UpperBound.Rows.T3.Gaps
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Rows.T3.Shell
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The exceptional minimum one tenth at eleven thirty-sixths

Reflection leaves only two intervals of positive mass below one fifth.
The triple projection forces members near the upper ends of both.
Their sum and seven terms from the full interval complete the target.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}

/-- All sums of at least two copies of the full first interval fill
the interior between the corresponding multiples of its endpoints. -/
private theorem eleven_tenth_fill (hP : StandingProfile U S P (1 / 10))
    (hf : P (19 / 180) = 1 / 180) (k : ℕ) (hk : 2 ≤ k) :
    ∀ lo hi : ℝ, k * (1 / 10) < lo → hi < k * (19 / 180) →
      ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod 1) = k * 0 →
        lo * n ≤ z → (z : ℝ) ≤ hi * n → z ∈ S n := by
  have hp : 0 < P (19 / 180) := by linarith
  obtain ⟨d, j, ρ, _, b, hd, hj, _, hbs, _, hpack, _, _, _, hfill⟩ :=
    T3.prefixLevBlock hP (by norm_num) hp
  have hdj : d * j ≤ 1 := by
    by_contra! h
    have h₂ : (2 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h₂ hp.le]
  have hd₁ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₁ := (Nat.le_mul_of_pos_left j hd).trans hdj
  obtain rfl : d = 1 := by omega
  obtain rfl : j = 1 := by omega
  norm_num at hpack
  have hb : b = 19 / 180 := by linarith
  subst b
  have hr : ρ = 0 := Subsingleton.elim _ _
  subst ρ
  intro lo hi hlo hhi
  apply hfill k hk lo hi <;> rw [hf] <;> push_cast <;> linarith

/-- Reflect a multiple of a proposed member in a filled sum interval. -/
private theorem eleven_tenth_flat (hP : StandingProfile U S P (1 / 10))
    (hf : P (19 / 180) = 1 / 180) (k i : ℕ) (hk : 2 ≤ k) (hi : 0 < i)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hl : 1 - k * (19 / 180) ≤ i * u) (hr : i * v ≤ 1 - k * (1 / 10)) :
    P v = P u := by
  have hgap := T3.gap_of_fill hP (h := i) (by positivity) (eleven_tenth_fill hP hf k hk)
    (Eventually.of_forall fun _ _ => Subsingleton.elim _ _)
  refine T3.profile_eq_of_gap hP hu huv fun lo top hlo htop => hgap lo top ?_ ?_
  · exact hl.trans_lt (mul_lt_mul_of_pos_left hlo (Nat.cast_pos.mpr hi))
  · exact (mul_lt_mul_of_pos_left htop (Nat.cast_pos.mpr hi)).trans_le hr

/-- Seven reflected intervals leave two separated pieces below one fifth. -/
private theorem eleven_tenth_gaps (hP : StandingProfile U S P (1 / 10))
    (hf : P (19 / 180) = 1 / 180) :
    P (3 / 20) = P (71 / 630) ∧ P (1 / 5) = P (7 / 45) := by
  constructor
  · calc
      P (3 / 20) = P (2 / 15) := by apply eleven_tenth_flat hP hf 7 2 <;> norm_num
      _ = P (1 / 8) := by apply eleven_tenth_flat hP hf 6 3 <;> norm_num
      _ = P (3 / 25) := by apply eleven_tenth_flat hP hf 5 4 <;> norm_num
      _ = P (7 / 60) := by apply eleven_tenth_flat hP hf 4 5 <;> norm_num
      _ = P (4 / 35) := by apply eleven_tenth_flat hP hf 3 6 <;> norm_num
      _ = P (71 / 630) := by apply eleven_tenth_flat hP hf 2 7 <;> norm_num
  · apply eleven_tenth_flat hP hf 8 1 <;> norm_num

/-- At one tenth the first interval and the terminal interval cannot
both be full at the prescribed mass. -/
theorem eleven_extend_tenth (hP : StandingProfile U S P (1 / 10))
    (hm : P (11 / 36) = 1 / 18)
    (htail : P (11 / 36) - P (67 / 220) = 11 / 36 - 67 / 220)
    (hf : P (19 / 180) = 1 / 180) : False := by
  have ht := seven_end_projection hP (by norm_num) (by norm_num) (by norm_num) htail
    (by decide : 2 ≤ 3) (fun _ => 11 / 36) 0 rfl (fun _ => by norm_num)
    (by norm_num [Fin.sum_univ_three])
  simp only [Fin.sum_univ_three, windowMass] at ht
  have hp : 1 / 45 ≤ P (11 / 36 - 1 / 10) := by linarith
  obtain ⟨hg, hg'⟩ := eleven_tenth_gaps hP hf
  have hsite := @Shared.profile_sub_le _ _ _ _ hP.toIsProfile
  have hz := Shared.profileZeroBelowScale U S P _ hP.toIsProfile hP.scale _ le_rfl
  have hbottom : 1 / 60 ≤ P (7 / 45) := by
    linarith [hsite (show (1 : ℝ) / 5 ≤ 11 / 36 - 1 / 10 by norm_num)]
  have h₁ : P (11 / 100) < P (71 / 630) := by
    linarith [hsite (show (3 : ℝ) / 20 ≤ 7 / 45 by norm_num),
      hsite (show (1 : ℝ) / 10 ≤ 11 / 100 by norm_num)]
  have h₂ : P (19 / 125) < P (7 / 45) := by
    linarith [hsite (show (1 : ℝ) / 10 ≤ 71 / 630 by norm_num),
      hsite (show (3 : ℝ) / 20 ≤ 19 / 125 by norm_num)]
  obtain ⟨x, X, hx, hx', hxS, hX⟩ := T3.exists_member_of_lt hP (by norm_num) (by norm_num) h₁
  obtain ⟨y, Y, hy, hy', hyS, hY⟩ := T3.exists_member_of_lt hP (by norm_num) (by norm_num) h₂
  have hxy : Tendsto (fun n => ((x n + y n : ℕ) : ℝ) / n) U (𝓝 (X + Y)) := by
    simpa only [Nat.cast_add, add_div] using hX.add hY
  have h := T3.word_le hP (eleven_tenth_fill hP hf 7 (by decide))
    ((hxS.and hyS).mono fun n hn => ⟨(S n).add_mem hn.1 hn.2, Subsingleton.elim _ _⟩)
    hxy (by linarith)
  push_cast at h
  rcases h with h | h <;> linarith

end Erdos361.Reciprocal
