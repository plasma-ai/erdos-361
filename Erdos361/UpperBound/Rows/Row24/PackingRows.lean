module

public import Erdos361.UpperBound.Rows.Row24.PackingDonor
public import Erdos361.UpperBound.Rows.Row6.O1Purity
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row6.O2DonorData
import Erdos361.UpperBound.Rows.T7.DenseWord
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 24: dense words for a unit donor

A donor that occupies at least half of its span has a strictly dense
interval below its top. Three slots reaching that interval suffice for
the shared dense-word bound.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row24

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a b : ℝ}

/-- A word with three slots through a half-dense prefix has mass at most one period. -/
theorem densePrefix_word_le (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 0 < a) (hab : a < b) (hp : b - a ≤ 2 * P b) {m : ℕ}
    (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) (hbud : ∑ i, v i ≤ 1 + a)
    {i j k : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : b ≤ v i) (hj : b ≤ v j) (hk : b ≤ v k) :
    ∑ l, windowMass P a (v l) ≤ a := by
  classical
  have hD : T7.DenseBelow P (3 / 8) b := by
    rcases T7.slopeUpTo_or_denseBelow hP.toIsProfile (by norm_num : (0 : ℝ) ≤ 3 / 8) b with h | h
    · have hcap := h a b ha.le hab.le le_rfl
      rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl, sub_zero] at hcap
      linarith
    · exact h
  let I : Finset (Fin m) := {i, j, k}
  have hr : (3 : ℕ) ≤ ∑ l, if b ≤ v l then 1 else 0 := by
    calc
      3 = ∑ l ∈ I, if b ≤ v l then 1 else 0 := by
        rw [show I = {i, j, k} from rfl, Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk]
        simp [hi, hj, hk]
      _ ≤ ∑ l, if b ≤ v l then 1 else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun _ _ _ => Nat.zero_le _
  exact T7.denseWord_le hP h420 (leastPositive_actualPeriod hP ha)
    (Or.inl ⟨rfl, rfl⟩) hD v hv hbud hr

/-- The actual top of the donor supplies both its upper span bound and the purity input
above that top for steps below eight. -/
theorem exists_packingDonor_with_step (hP : StandingProfile U S P a)
    {t : ℝ} (ht : 0 ≤ t) (hp : 0 < P t) :
    ∃ D : A10.PrefixDonor U S P a t, D.b - a ≤ (D.d : ℝ) * (D.k + 1) * P t ∧
      (D.d < 8 → ∀ c : ℝ, D.b < c → Row6.O1SmallStep U S c) := by
  obtain ⟨D, hwidth, y, hy, hdata⟩ := A10.exists_prefixDonor_with_top hP ht hp
  exact ⟨D, hwidth, fun hd => Row6.smallStep_above_prefixTop hP hy D.d_pos hd hdata⟩

/-- A triple under the purity budget cannot have surplus when the short donor has
difference step below eight. -/
theorem packingDonor_purity_triple (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a) (hb : a ≤ b) (hb₁ : b < 1)
    (hstep : ∀ c : ℝ, b < c → Row6.O1SmallStep U S c) {u v w : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hbud : u + v + w ≤ 1 + 2 * a - b) :
    windowMass P a u + windowMass P a v + windowMass P a w ≤ a := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := min ε ((1 - b) / 2)
  have hδ : 0 < δ := lt_min hε (by linarith)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδb : δ ≤ (1 - b) / 2 := min_le_right _ _
  have h := Row6.o1_purity_of_budget hP h420 (leastPositive_actualPeriod hP ha) ha
    (c := b + δ) (by linarith) (by linarith) (hstep _ (by linarith)) hu hv hw (by linarith)
  have hmax : max 0 ((u + v + w - 1 - 2 * a + (b + δ)) / 8) ≤ ε :=
    max_le hε.le (by linarith only [hbud, hδε, hε])
  exact h.trans (add_le_add_right hmax a)

/-- The purity triple gives the positive donor floor outside the sliver. -/
theorem packingDonor_floor_of_purity (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a) {s : ℝ} (hs : s ≤ 4 / 9) (hsliver : (4 * s - 1) / 8 ≤ a)
    (D : A10.PrefixDonor U S P a (s - 3 * a))
    (hstep : ∀ c : ℝ, D.b < c → Row6.O1SmallStep U S c) :
    P s ≤ a + P (s - 3 * a) := by
  have hb := D.b_le
  have hba := D.b_ge
  have hthree := packingDonor_purity_triple hP h420 ha hba (by linarith) hstep
    (u := s) (v := s - a) (w := s - 2 * a) (by linarith) (by linarith) (by linarith)
    (by linarith)
  simp only [windowMass] at hthree
  rw [show s - a - a = s - 2 * a by ring, show s - 2 * a - a = s - 3 * a by ring] at hthree
  linarith

end Erdos361.Row24
