module

public import Erdos361.Certificates.T7Ceilings.Rows
public import Erdos361.UpperBound.General.Labels
import Erdos361.Certificates.T7Ceilings.Cover
import Erdos361.UpperBound.Shared.PairCap
import Erdos361.UpperBound.Shared.PairCapAssembly
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The zero-label ceilings at 23/60

On multiples of `420` with least scale at least `1/24` and `P(23/60) > 1/12`, label `0` has no
tail from `7/20` modulo `8` and `9`, from `7/30` modulo `11`, or from `2/15` modulo `13`.
Under such a tail the target label is nonzero, since `n` is omitted. The pair-cap rows with
`C = {0}` hold at every height above the ceiling, hence at the ceiling (`pairCapRows`). A unit
carries the target label to `4`, `3`, `10` or `12`, and the certificate `ceilings_bound`
bounds the total label mass, which is `e P(23/60)`, by `e/12`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.T7

open Shared Certificates.T7Ceilings

/-- A unit carries the rows of a zero-label tail at the target `b` to the rows at `u b`, for the
masses composed with the inverse unit. -/
theorem ceilingRows_unit {e : ℕ} {b : ZMod e} {c packing : ℝ} {μ : ZMod e → ℝ}
    (hrows : CeilingRows e b c μ packing) {u u' : ZMod e} (huu : u * u' = 1) :
    CeilingRows e (u * b) c (fun x => μ (u' * x)) packing := by
  have hcancel (x : ZMod e) : u' * (u * x) = x := by
    rw [← mul_assoc, mul_comm u' u, huu, one_mul]
  have hword {k : ℕ} (w : Fin k → ZMod e) (hw : ∀ i, w i ≠ 0 ∧ 0 < μ (u' * w i)) (i : Fin k) :
      u' * w i ≠ 0 ∧ 0 < μ (u' * w i) :=
    ⟨fun h => (hw i).1 (by rw [← one_mul (w i), ← huu, mul_assoc, h, mul_zero]), (hw i).2⟩
  have hsum {k : ℕ} (w : Fin k → ZMod e) (hw : ∑ i, w i = u * b) : ∑ i, u' * w i = b := by
    rw [← Finset.mul_sum, hw, hcancel]
  refine ⟨?_, fun r => hrows.pack _, fun k w hk hw hwb =>
    hrows.tail k (fun i => u' * w i) hk (hword w hw) (hsum w hwb), fun k w hk hw hwb => ?_⟩
  · show μ (u' * (u * b)) = 0
    rw [hcancel]
    exact hrows.empty
  · show μ (u' * 0) + ∑ i, μ (u' * w i) ≤ _
    rw [mul_zero]
    exact hrows.zero k (fun i => u' * w i) hk (hword w hw) (hsum w hwb)

/-- At the four ceilings, a nonzero target label that is a multiple of `3` and of `4` is carried
by a unit to the target of the certificate. -/
theorem exists_ceilingUnit {e : ℕ} {C : ℝ} {b : ZMod e}
    (heC : e = 8 ∧ C = 7 / 20 ∨ e = 9 ∧ C = 7 / 20 ∨ e = 11 ∧ C = 7 / 30 ∨ e = 13 ∧ C = 2 / 15)
    (hb0 : b ≠ 0) (h3 : ∃ x : ZMod e, b = 3 * x) (h4 : ∃ x : ZMod e, b = 4 * x) :
    ∃ u u' : ZMod e, u * u' = 1 ∧ ∃ bn : ℕ, (e = 8 ∧ bn = 4 ∧ C = 7 / 20 ∨
      e = 9 ∧ bn = 3 ∧ C = 7 / 20 ∨ e = 11 ∧ bn = 10 ∧ C = 7 / 30 ∨
      e = 13 ∧ bn = 12 ∧ C = 2 / 15) ∧ u * b = bn := by
  rcases heC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨x, rfl⟩ := h4
    refine ⟨1, 1, one_mul 1, 4, Or.inl ⟨rfl, rfl, rfl⟩, ?_⟩
    revert x hb0
    decide +kernel
  · obtain ⟨u, u', huu, hub⟩ := exists_normalizingUnit 9 (by decide) b hb0 fun _ => h3
    exact ⟨u, u', huu, 3, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), by rw [hub]; decide⟩
  · obtain ⟨u, u', huu, hub⟩ := exists_normalizingUnit 11 (by decide) b hb0 fun _ => h3
    exact ⟨u, u', huu, 10, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), by rw [hub]; decide⟩
  · obtain ⟨u, u', huu, hub⟩ := exists_normalizingUnit 13 (by decide) b hb0 fun _ => h3
    exact ⟨u, u', huu, 12, Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)), by rw [hub]; decide⟩

/-- A checked zero-label ceiling contradicts excess when its packing bound holds. -/
theorem not_labelTail_zero_of_packing {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a C packing : ℝ}
    {e : ℕ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hH : 1 / 12 < P (23 / 60)) (ha : 23 / 60 - a ≤ packing)
    (heC : e = 8 ∧ C = 7 / 20 ∨ e = 9 ∧ C = 7 / 20 ∨ e = 11 ∧ C = 7 / 30 ∨ e = 13 ∧ C = 2 / 15)
    (hbound : ∀ {bn : ℕ} [NeZero e], (e = 8 ∧ bn = 4 ∧ C = 7 / 20 ∨
      e = 9 ∧ bn = 3 ∧ C = 7 / 20 ∨ e = 11 ∧ bn = 10 ∧ C = 7 / 30 ∨
      e = 13 ∧ bn = 12 ∧ C = 2 / 15) → ∀ {μ : ZMod e → ℝ}, (∀ r, 0 ≤ μ r) →
      CeilingRows e bn C μ packing → ∑ r, μ r ≤ e / 12) :
    ¬ LabelTail U S e 0 C := by
  intro htail
  have he0 : 0 < e := by
    rcases heC with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hC : 0 ≤ C ∧ C < 23 / 60 := by
    rcases heC with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have : NeZero e := ⟨he0.ne'⟩
  -- The target label is nonzero, since `n` is omitted.
  obtain ⟨b, hb⟩ := eventually_targetLabel U e
  have hb0 : b ≠ 0 := by
    rintro rfl
    linarith [one_le_of_labelTail_target hP hb htail]
  have hmul (d : ℕ) (hd : d ∣ 420) : ∃ x : ZMod e, b = d * x := by
    obtain ⟨n, hn, hbn⟩ := (h420.and hb).exists
    obtain ⟨m, rfl⟩ := hd.trans hn
    exact ⟨m, by rw [← hbn]; push_cast; ring⟩
  have has : a ≤ 23 / 60 := by
    by_contra h
    push Not at h
    have := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale (23 / 60) h.le
    linarith
  obtain ⟨μ, lam, hprofile⟩ := exists_labelProfile U (S := S) (s := 23 / 60) (by norm_num) e
  have hμ0 := labelMass_nonneg hprofile
  -- The rows of `C = {0}` at every height `C + ε` below `s`.
  have hrowsε (ε : ℝ) (hε : 0 < ε) (hεC : C + ε < 23 / 60) := pairCapRows U S P a (23 / 60)
    (C + ε) e b {0} (fun _ => 0) μ hP he0 (by norm_num) (by linarith) (by linarith) has
    (Finset.mem_singleton_self 0) (by simp) hb
    ((htail ε hε).mono fun n hn z hz hzh => hn z (Finset.mem_singleton.mp hz) (by simpa using hzh))
    hprofile.mass
  -- Hence the rows at the ceiling.
  have hrows : CeilingRows e b C μ packing := by
    obtain ⟨hempty, hpack, -, hzero, -⟩ := hrowsε ((23 / 60 - C) / 2) (by linarith) (by linarith)
    refine ⟨by simpa using hempty 0 (Finset.mem_singleton_self 0),
      fun r => (hpack r).trans ha, fun k w hk hw hwb => ?_, fun k w hk hw hwb => ?_⟩
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨-, -, htl, -, -⟩ := hrowsε (min ε ((23 / 60 - C) / 2)) (lt_min hε (by linarith))
        (by linarith [min_le_right ε ((23 / 60 - C) / 2)])
      have := htl k w hk hw (by rw [hwb, sub_self]; exact Finset.mem_singleton_self 0)
      linarith [min_le_left ε ((23 / 60 - C) / 2)]
    · have := hzero k w hk hw hwb
      have hm : max 0 (C + (23 / 60 - C) / 2 - 23 / 60) = 0 := max_eq_left (by linarith)
      linarith
  -- A unit normalizes the target, and the certificate bounds the total mass.
  obtain ⟨u, u', huu, bn, hbn, hub⟩ := exists_ceilingUnit heC hb0 (hmul 3 (by norm_num))
    (hmul 4 (by norm_num))
  have hcert := hbound hbn (fun x => hμ0 (u' * x))
    (by rw [← hub]; exact ceilingRows_unit hrows huu)
  have hperm : ∑ x, μ (u' * x) = ∑ r, μ r := by
    refine Fintype.sum_bijective (fun x => u' * x) ⟨fun x y h => ?_, fun y => ⟨u * y, ?_⟩⟩ _ _
      fun _ => rfl
    · have h' := congrArg (u * ·) h
      simp only [← mul_assoc, huu, one_mul] at h'
      exact h'
    · show u' * (u * y) = y
      rw [← mul_assoc, mul_comm u' u, huu, one_mul]
  have hsum := sum_labelMass hP.toIsProfile hprofile
  have he' : (0 : ℝ) < e := by exact_mod_cast he0
  rw [hperm, hsum] at hcert
  nlinarith

/-- **The zero-label ceilings at `23/60`**. On multiples of `420` with `P(23/60) > 1/12` and
least scale `a ≥ 1/24`, label `0` has no tail from `7/20` modulo `8` or `9`, from `7/30`
modulo `11`, or from `2/15` modulo `13`. -/
theorem not_labelTail_zero {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a C : ℝ}
    {e : ℕ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hH : 1 / 12 < P (23 / 60)) (ha : 1 / 24 ≤ a)
    (heC : e = 8 ∧ C = 7 / 20 ∨ e = 9 ∧ C = 7 / 20 ∨ e = 11 ∧ C = 7 / 30 ∨ e = 13 ∧ C = 2 / 15) :
    ¬ LabelTail U S e 0 C :=
  not_labelTail_zero_of_packing hP h420 hH (by linarith : (23 / 60 : ℝ) - a ≤ 41 / 120) heC
    fun hbn => ceilings_bound hbn

end Erdos361.T7
