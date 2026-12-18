module

public import Erdos361.UpperBound.Rows.Row24.ParameterFourRigid
public import Erdos361.UpperBound.Rows.Row24.DonorThreeWords
public import Erdos361.UpperBound.Rows.Row24.PackingPrefix
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 24: copy words for the parameter-four short donor -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row24

open Shared Certificates.Row24Signed

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The copy words in the parameter-four certificates. -/
def ParameterFourCopyWords (P : ℝ → ℝ) (a s b : ℝ) : Prop :=
  ∀ {k : ℕ} (shape : FourWord) (r : Fin k → ℕ), List.ofFn r = shape.copies →
    ∀ t : Fin k → ℝ, (∀ i, 0 ≤ t i) → (∀ i, r i * b < t i) → (∑ i, t i) ≤ 1 + a →
      9 * a < 1 → 1 < 9 * a + 45 * P (s - 3 * a) → (∑ i, windowMass P a (t i)) ≤ a

/-- A surplus on an copy word would give full donor fibers in a quotient
whose ninefold donor support contains the target. -/
theorem parameterFour_copyWords (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a)
    (D : PackingPrefix U S P a (s - 3 * a)) (hd : D.d = 1) (hk : D.k = 4)
    (hp : 0 < P (s - 3 * a)) : ParameterFourCopyWords P a s D.b := by
  intro k shape r hr t ht hreach hbud hlo hhi
  by_contra! hex
  have hk' : k = shape.copies.length := by simpa using congrArg List.length hr
  have hk₂ : 2 ≤ k := by rw [hk']; cases shape <;> decide
  have hdata : ∀ᶠ n in U, prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊ ⊆
      Finset.Icc (leastPositive (S n)) (D.top n) ∧
      differenceStep (prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊) (leastPositive (S n)) = 1 :=
    (D.members.and D.step_const).mono fun _ hn => ⟨hn.1.2.2, hn.2.trans hd⟩
  obtain ⟨e, β, he₀, C, he, hb, htarget, hlabels, h0, hgen, hden, hrank, hmiss⟩ :=
    packingWord_donor_labels hP h420 ha hp D.top_limit hdata hk₂ r t ht hreach hbud hex
  let _ : NeZero e := he₀
  have hspan : D.b - a ≤ 5 * P (s - 3 * a) := by
    calc
      D.b - a ≤ (D.d : ℝ) * (D.k + 1) * P (s - 3 * a) := D.span_hi
      _ = _ := by rw [hd, hk]; norm_num
  have hcard : e ≤ 5 * C.card := by
    have hcard' : (e : ℝ) ≤ 5 * C.card := by
      apply le_of_mul_le_mul_right _ hp
      have h := mul_le_mul_of_nonneg_left hspan (Nat.cast_nonneg (α := ℝ) C.card)
      linarith only [hden, h]
    exact_mod_cast hcard'
  obtain ⟨n, hnb, hn⟩ := (htarget.and h420).exists
  have hrigid := fourWord_rank shape C h0 hgen he hn (by rwa [hnb]) hcard
    (by rw [← hr, List.map_ofFn, List.sum_ofFn, List.length_ofFn]; exact hrank)
    (by rw [hnb, ← hr, List.sum_ofFn]; exact hmiss)
  have heC : (e : ℝ) = 5 * C.card := by exact_mod_cast hrigid
  have hc₀ : (0 : ℝ) < C.card := by exact_mod_cast Finset.card_pos.mpr ⟨0, h0⟩
  have hwidth : D.b - a = 5 * P (s - 3 * a) := hspan.antisymm (le_of_mul_le_mul_left (by
    rw [heC] at hden
    linarith only [hden]) hc₀)
  have hfull := rigidDonor_classes_full hP ha.le C D.b_ge D.b_le
    (by simpa only [← D.mass_eq] using hwidth) hrigid hlabels
  have hh : β ∈ (9 : ℕ) • C := by rw [donor_label_nine_full C h0 hgen hcard]; exact Finset.mem_univ _
  exact rigidDonorNineHits hP ha.le C hlo (by linarith) hfull htarget hh

end Erdos361.Row24
