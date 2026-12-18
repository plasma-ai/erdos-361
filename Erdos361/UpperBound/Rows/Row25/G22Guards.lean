module

public import Erdos361.UpperBound.Rows.Row25.Assembly
public import Erdos361.UpperBound.Rows.Row25.Conductor
import Erdos361.Certificates.Row25G22Guards.Data
import Erdos361.UpperBound.Anchors.LiteralConductorChecked
import Erdos361.UpperBound.Rows.Row19.PrimeRanks
import Erdos361.UpperBound.Rows.Row19.Strips
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Guards of `G22` for row 25

On minimum scales from `1/200` the
conductor comparisons use the improved zero width `max (s - D/2) (D/2 - a)`, checked at the
corners of their rectangles by `Row25G22Guards`: orders 8, 9, 13 and 17 through tail height
`1/4`, 19 and 23 through `73/300`, 29 and 31 through `7/30`, and 43 and 47 through `11/50`.
Orders 18, 25 and 27 use the literal conductor at `7/30`. -/

@[expose] public section

namespace Erdos361.Row25

/-- **Guard corners.** At a guarded order with a checked corner list for heights through `d₁`,
the improved conductor bound lies below `e` times the row bound on `[41/180, 47/200]` for
scales from `1/200`. -/
private theorem conductor_le_bound_least {e k : ℕ} {D₁ : Certificates.NQ} {d₁ : ℚ}
    (hD₁ : D₁.val = d₁) (he : e ∈ Row19.lowGuards)
    (hcheck : Certificates.Row25G22Guards.cornersOK e ⟨1, 199⟩ ⟨41, 179⟩ ⟨47, 199⟩ D₁ = true)
    (hk : k ≤ Row19.conductorTop e) {a s D : ℝ} (ha : 1 / 200 ≤ a) (hs : 41 / 180 ≤ s)
    (hs' : s ≤ 47 / 200) (hD : 0 ≤ D) (hD' : D ≤ d₁) :
    max (s - D / 2) (D / 2 - a) + k * s - (1 - D) * Row19.conductorRank e k ≤ e * bound s := by
  have hcases := he
  simp only [Row19.lowGuards, Finset.mem_insert, Finset.mem_singleton] at hcases
  have htop : Certificates.T4Conductor.top e = Row19.conductorTop e := by
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have he2 : 2 ≤ e := by
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hk' := List.all_eq_true.mp hcheck k (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true] at hk'
  obtain ⟨⟨⟨c00, c01⟩, c10⟩, c11⟩ := hk'
  have v00 := Certificates.Row25G22Guards.cornerOK_sound c00
  have v01 := Certificates.Row25G22Guards.cornerOK_sound c01
  have v10 := Certificates.Row25G22Guards.cornerOK_sound c10
  have v11 := Certificates.Row25G22Guards.cornerOK_sound c11
  generalize hq : (Certificates.T4Conductor.rankQ e k).val = q at v00 v01 v10 v11
  have hrank : Row19.conductorRank e k = (q : ℝ) := by
    rw [← hq, Row19.conductorRank, Certificates.T4Conductor.rankQ_val e k he2]
    split_ifs <;> simp [primeConductorRankBound]
  rw [hD₁] at v01 v11
  norm_num [Certificates.NQ.val, Certificates.NQ.den, Certificates.NQ.ofNat] at v00 v01 v10 v11
  have cast {x y : ℚ} (h : x ≤ y) : (x : ℝ) ≤ y := by exact_mod_cast h
  rw [hrank]
  unfold bound
  have hb₁ := Row19.le_of_corners (α := 1 + k - 3 * e / 13) (β := (q : ℝ) - 1 / 2)
    (γ := q - e / 52) hs hs' hD hD'
    (by have := cast (show (1 + k - 3 * e / 13) * (41 / 180 : ℚ) + (q - 1 / 2) * 0 ≤
          q - e / 52 by linarith [v00.1]); push_cast at this; linarith)
    (by have := cast (show (1 + k - 3 * e / 13) * (41 / 180 : ℚ) + (q - 1 / 2) * d₁ ≤
          q - e / 52 by linarith [v01.1]); push_cast at this; linarith)
    (by have := cast (show (1 + k - 3 * e / 13) * (47 / 200 : ℚ) + (q - 1 / 2) * 0 ≤
          q - e / 52 by linarith [v10.1]); push_cast at this; linarith)
    (by have := cast (show (1 + k - 3 * e / 13) * (47 / 200 : ℚ) + (q - 1 / 2) * d₁ ≤
          q - e / 52 by linarith [v11.1]); push_cast at this; linarith)
  have hb₂ := Row19.le_of_corners (α := k - 3 * e / 13) (β := (q : ℝ) + 1 / 2)
    (γ := q - e / 52 + 1 / 200) hs hs' hD hD'
    (by have := cast (show (k - 3 * e / 13) * (41 / 180 : ℚ) + (q + 1 / 2) * 0 ≤
          q - e / 52 + 1 / 200 by linarith [v00.2]); push_cast at this; linarith)
    (by have := cast (show (k - 3 * e / 13) * (41 / 180 : ℚ) + (q + 1 / 2) * d₁ ≤
          q - e / 52 + 1 / 200 by linarith [v01.2]); push_cast at this; linarith)
    (by have := cast (show (k - 3 * e / 13) * (47 / 200 : ℚ) + (q + 1 / 2) * 0 ≤
          q - e / 52 + 1 / 200 by linarith [v10.2]); push_cast at this; linarith)
    (by have := cast (show (k - 3 * e / 13) * (47 / 200 : ℚ) + (q + 1 / 2) * d₁ ≤
          q - e / 52 + 1 / 200 by linarith [v11.2]); push_cast at this; linarith)
  rcases le_total (s - D / 2) (D / 2 - a) with h | h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    nlinarith

/-- The guarded orders of `G22` with their tail heights. -/
def G22Guarded (e : ℕ) (C : ℝ) : Prop :=
  (e ∈ ({8, 9, 13, 17} : Finset ℕ) ∧ C ≤ 1 / 4) ∨ (e ∈ ({19, 23} : Finset ℕ) ∧ C ≤ 73 / 300) ∨
    (e ∈ ({18, 25, 27, 29, 31} : Finset ℕ) ∧ C ≤ 7 / 30) ∨
    (e ∈ ({43, 47} : Finset ℕ) ∧ C ≤ 11 / 50)

/-- The guards of `G22`: a zero-label tail at a guarded order and height is
impossible. -/
def G22Guards (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) : Prop :=
  ∀ (e : ℕ) (C : ℝ), G22Guarded e C → LabelTail U S e 0 C → False

/-- **Guards** (`Row25G22Guards`, A12). At minimum scale at least `1/200`, a zero-label tail
at a guarded order and height caps the profile at `s` by the row bound. -/
theorem profile_le_bound_of_g22Tail_least {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s C : ℝ} {e : ℕ} (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (ha : 1 / 200 ≤ a) (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (he : G22Guarded e C) (htail : LabelTail U S e 0 C) : P s ≤ bound s := by
  rcases le_total a s with has | hsa
  swap
  · rw [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale s hsa, bound]
    linarith only [hs]
  have h420 : ∀ᶠ n in U, 420 ∣ n := h4620.mono fun _ h => (by norm_num : 420 ∣ 4620).trans h
  by_cases hlit : e ∈ ({18, 25, 27} : Finset ℕ)
  · have hC : C ≤ 7 / 30 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hlit
      rcases he with ⟨he, -⟩ | ⟨he, -⟩ | ⟨-, hC⟩ | ⟨he, -⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he
        omega
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he
        omega
      · exact hC
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he
        omega
    have hceil : Anchors.literalCeiling e = 7 / 30 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hlit
      unfold Anchors.literalCeiling Certificates.LiteralConductor.literalCeilingQ
      rcases hlit with rfl | rfl | rfl <;> norm_num
    have h := Anchors.literalConductor_le_max (s := s) hP h420
      (by simp only [Finset.mem_insert, Finset.mem_singleton] at hlit ⊢; omega)
      (hceil ▸ Row19.labelTail_mono htail hC)
    refine h.trans (max_le ?_ ?_) <;>
      · unfold bound
        linarith
  obtain ⟨h₁, h₂, h₃, h₄⟩ := Certificates.Row25G22Guards.corners_ok
  have hcorner : ∃ D₁ : Certificates.NQ, ∃ d₁ : ℚ, D₁.val = d₁ ∧ C ≤ d₁ ∧ (d₁ : ℝ) ≤ 1 / 4 ∧
      e ∈ Row19.lowGuards ∧
      Certificates.Row25G22Guards.cornersOK e ⟨1, 199⟩ ⟨41, 179⟩ ⟨47, 199⟩ D₁ = true := by
    rcases he with ⟨he, hC⟩ | ⟨he, hC⟩ | ⟨he, hC⟩ | ⟨he, hC⟩ <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at he hlit
    · refine ⟨⟨1, 3⟩, 1 / 4, by norm_num [Certificates.NQ.val, Certificates.NQ.den],
        by push_cast; linarith, by norm_num, ?_, List.all_eq_true.mp h₁ e ?_⟩ <;>
        rcases he with rfl | rfl | rfl | rfl <;> decide
    · refine ⟨⟨73, 299⟩, 73 / 300, by norm_num [Certificates.NQ.val, Certificates.NQ.den],
        by push_cast; linarith, by norm_num, ?_, List.all_eq_true.mp h₂ e ?_⟩ <;>
        rcases he with rfl | rfl <;> decide
    · have he' : e = 29 ∨ e = 31 := by omega
      refine ⟨⟨7, 29⟩, 7 / 30, by norm_num [Certificates.NQ.val, Certificates.NQ.den],
        by push_cast; linarith, by norm_num, ?_, List.all_eq_true.mp h₃ e ?_⟩ <;>
        rcases he' with rfl | rfl <;> decide
    · refine ⟨⟨11, 49⟩, 11 / 50, by norm_num [Certificates.NQ.val, Certificates.NQ.den],
        by push_cast; linarith, by norm_num, ?_, List.all_eq_true.mp h₄ e ?_⟩ <;>
        rcases he with rfl | rfl <;> decide
  obtain ⟨D₁, d₁, hD₁, hCd, hd₁', hguard, hcheck⟩ := hcorner
  obtain ⟨D, k, hD, hDC, hk, hbound⟩ := profile_le_of_conductor_least (s := s) hP h420
    (Row19.conductorOrder_of_mem hguard) (by linarith) has (le_max_left 0 C)
    (by linarith [max_le (show (0 : ℝ) ≤ 1 / 4 by norm_num) (hCd.trans hd₁')])
    (Row19.labelTail_mono htail (le_max_right 0 C))
  have he0 : (0 : ℝ) < e := by
    have h : 0 < e := by
      simp only [Row19.lowGuards, Finset.mem_insert, Finset.mem_singleton] at hguard
      omega
    exact_mod_cast h
  have hle := conductor_le_bound_least hD₁ hguard hcheck hk ha hs hs' hD
    (hDC.trans (max_le (by exact_mod_cast (show (0 : ℚ) ≤ d₁ by
      rw [← hD₁]; exact Certificates.NQ.val_nonneg _)) hCd))
  exact le_of_mul_le_mul_left (hbound.trans hle) he0

/-- The guard bound on the six scale bands of `G22`. -/
theorem profile_le_bound_of_g22Tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s C : ℝ} {e : ℕ} (hP : StandingProfile U S P a)
    (h4620 : ∀ᶠ n in U, 4620 ∣ n) (ha : 1 / 200 ≤ a) (_ha' : a ≤ 1 / 40)
    (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (he : G22Guarded e C) (htail : LabelTail U S e 0 C) : P s ≤ bound s :=
  profile_le_bound_of_g22Tail_least hP h4620 ha hs hs' he htail

end Erdos361.Row25
