module

public import Erdos361.UpperBound.Rows.Row19.Small
import Erdos361.Certificates.T4Exclusion.Cover
import Erdos361.UpperBound.Anchors.LiteralConductorChecked
import Erdos361.UpperBound.Rows.Row19.TopFeeLimit
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 19 at minimum scales `1/50` to `1/45`

The paired cap is `2/7`. Orders 8, 9, 11, 13, 17, 19, 23 and 31 leave less than one fiber of
holes and are guarded by the conductor comparison at `(1 + a)/4 - a ≤ 1/4`. Order 27 leaves
at most `2/7` of a fiber, so its filled tail starts by `1/4 - 41 a/28 ≤ 7/30`, where the
literal conductor bound applies. Ranks 5 at order 16 and 7 at order 24 are excluded
literally. -/

@[expose] public section

open Filter Set
open scoped Pointwise

namespace Erdos361.Row19

/-- **Literal exclusion.** No allowed pair of rank seven exists at order 24 for the doubled
half-word on multiples of `420`. -/
theorem not_halfWordPair_twentyFour : ¬ HalfWordPair 24 2 420 7 := by
  rintro ⟨n, hd, hen, U, V, h0, hUV, hmiss, -, -, hk⟩
  simp only [Fin.sum_univ_two] at hmiss
  have ht : (n : ZMod 24) = 12 := by
    have h : n % 24 = 12 := by omega
    rw [← ZMod.natCast_mod n 24, h]
    rfl
  rw [ht] at hmiss
  exact hmiss (Certificates.T4Exclusion.order24_hits h0 hUV hk)

/-- **Orders.** With two copies of each cutoff, an allowed pair fits the cap `2/7`, or
leaves less than one fiber of holes at a guarded order, or has rank at most eight at order 27,
where it leaves at most `2/7` of a fiber. -/
theorem cappedPair_cases {e k : ℕ} (h : HalfWordPair e 2 420 k) :
    7 * k ≤ 2 * e ∨ (7 * k ≤ 2 * e + 7 ∧ e ∈ ({8, 9, 11, 13, 17, 19, 23, 31} : Finset ℕ)) ∨
      (e = 27 ∧ k ≤ 8) := by
  obtain ⟨n, hd, hen, hk2, hb⟩ := h.bound
  have hf := one_le_fixedPointCorrection (e := e) hd
  by_cases he : 35 ≤ e
  · left
    omega
  by_cases h16 : e = 16
  · subst h16
    rcases (by omega : k ≤ 4 ∨ k = 5) with hk | rfl
    · left
      omega
    · exact absurd h not_halfWordPair_sixteen
  by_cases h24 : e = 24
  · subst h24
    rcases (by omega : k ≤ 6 ∨ k = 7) with hk | rfl
    · left
      omega
    · exact absurd h not_halfWordPair_twentyFour
  interval_cases e <;>
    first
    | (left; omega)
    | (right; left; exact ⟨by omega, by decide⟩)
    | (right; right; exact ⟨rfl, by omega⟩)

/-- **Paired cap.** Under the guards, the window masses at `t` and `(1 + a)/4 - t` are at
most `2a/7` together on `[η, (1 + a)/8]`. -/
theorem windowMass_le_capped {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s t : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 1 / 50 ≤ a)
    (ha' : a ≤ 1 / 45) (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80) (htη : quarterBudget a - s ≤ t)
    (htH : t ≤ quarterBudget a / 2)
    (hguard : ∀ e ∈ lowGuards, ∀ C : ℝ, C ≤ 1 / 4 → LabelTail U S e 0 C → False)
    (h27 : LabelTail U S 27 0 (7 / 30) → False) :
    windowMass P a t + windowMass P a (quarterBudget a - t) ≤ a * (2 / 7) := by
  have hb := smallEnvelope_budgets hs hs' (by linarith) (ha'.trans (by norm_num))
  unfold quarterBudget at hb htη htH ⊢
  exact windowMass_pair_le_of_filled (m := 2) (E := {8, 9, 11, 13, 17, 19, 23, 31})
    (F := {27}) (p := fun _ => 2) (q := fun _ => 7) hP (by linarith) h420 (by norm_num)
    (by linarith) (by linarith) (by push_cast; linarith) (by simp)
    (fun e k _ hpair _ => by
      rcases cappedPair_cases hpair with h | ⟨h, hE⟩ | ⟨rfl, h⟩
      · left
        have : (7 * k : ℝ) ≤ 2 * e := by exact_mod_cast h
        linarith
      · right
        left
        have : (7 * k : ℝ) ≤ 2 * e + 7 := by exact_mod_cast h
        exact ⟨by linarith, hE⟩
      · right
        right
        have : (k : ℝ) ≤ 8 := by exact_mod_cast h
        refine ⟨Finset.mem_singleton_self _, ?_⟩
        push_cast
        linarith)
    (fun e he htail => hguard e (by
      simp only [lowGuards, Finset.mem_insert, Finset.mem_singleton] at he ⊢
      omega) _ (by linarith) htail)
    (fun e he htail => by
      rw [Finset.mem_singleton] at he
      subst he
      exact h27 (labelTail_mono htail (by norm_num; linarith)))

/-- **At a scale.** Under the guards, the profile lies below the ramp. -/
theorem profile_le_pairedSmall {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 1 / 50 ≤ a)
    (ha' : a ≤ 1 / 45) (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80)
    (hguard : ∀ e ∈ lowGuards, ∀ C : ℝ, C ≤ 1 / 4 → LabelTail U S e 0 C → False)
    (h27 : LabelTail U S 27 0 (7 / 30) → False) : P s ≤ ramp s := by
  have ha₀ : 0 < a := by linarith
  have hfee := standingProfile_fourfoldPhaseFee hP ha₀ (by linarith) h420 (by linarith)
  have hint := integral_le_envelope (θ := 2 / 7) hP ha₀ (ha'.trans (by norm_num)) hs hs'
    (fun t ht => windowMass_le_strip hP h420 ha₀ (ha'.trans (by norm_num)) hs hs' (ha₀.le.trans ht.1) ht.2 hguard)
    (fun t ht => windowMass_le_capped hP h420 ha ha' hs hs' ht.1 ht.2 hguard h27)
  have henv := cappedEnvelope_le_ramp hs hs' ha'
  unfold shortEnvelope at henv
  linarith

/-- Row 19 at minimum scales `1/50` to `1/45`. -/
theorem scaled_pairedSmall {s : ℝ} (hs : 2 / 9 ≤ s) (hs' : s ≤ 19 / 80) :
    ScaledPrefixBound 420 s (ramp s) (1 / 50) (1 / 45) := by
  refine Shared.scaledPrefixBound_of_profiles fun U S P a hP hS _ ha ha' hexcess => ?_
  have h420 : ∀ᶠ n in U, 420 ∣ n := hS.mono fun _ h => h.1
  have hguard (e : ℕ) (he : e ∈ lowGuards) (C : ℝ) (hC : C ≤ 1 / 4)
      (htail : LabelTail U S e 0 C) : False :=
    (not_le.mpr hexcess) (profile_le_ramp_of_tail hP h420 hs hs' he hC htail)
  have h27 (htail : LabelTail U S 27 0 (7 / 30)) : False := by
    have hceil : Anchors.literalCeiling 27 = 7 / 30 := by
      unfold Anchors.literalCeiling Certificates.LiteralConductor.literalCeilingQ
      norm_num
    have h := Anchors.literalConductor_le_max (s := s) hP h420 (by decide) (hceil ▸ htail)
    refine (not_le.mpr hexcess) (h.trans (max_le ?_ ?_)) <;>
      · unfold ramp
        linarith
  linarith [profile_le_pairedSmall hP h420 ha ha' hs hs' hguard h27]

end Erdos361.Row19
