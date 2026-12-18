module

public import Erdos361.Certificates.Row0Planes.Rows
public import Erdos361.UpperBound.Rows.Row0.Anchor
public import Erdos361.UpperBound.Rows.Row0.PrimeConductor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Zero rays of orders eight and nine at the row-zero cutoff

A zero ray of order eight from `1/4`, or of order nine from `7/25`, forces mass at most `1/30`
through `7/30`. With the prime conductors and Anchor A12 at the composite orders, this covers
every step below 32 that need not divide a multiple of `60060`. Short words of occupied labels
cannot reach the target, so few labels survive. Each surviving label has least scale at least
`(1 - δ) / 4` or `(1 - δ) / 6`, and the zero label pairs off about its last missing multiple.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Row0

/-- A sublinear tail of multiples of `e` from `δ` is a label tail of the zero label at any
height `C ≥ δ`. -/
theorem labelTail_of_multiples {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a δ C : ℝ} {e : ℕ} (hP : StandingProfile U S P a) (hδC : δ ≤ C) {θ : ℕ → ℝ}
    (hθ : Tendsto (fun n => θ n / n) U (𝓝 0))
    (htail : ∀ᶠ n in U, ∀ z : ℕ, e ∣ z → δ * n + θ n ≤ z → z ∈ S n) :
    LabelTail U S e 0 C := by
  refine labelTail_of_error hP.le_atTop hθ ?_
  filter_upwards [htail] with n hn z hz hzC
  refine hn z ((ZMod.natCast_eq_zero_iff z e).mp hz) ?_
  nlinarith [mul_le_mul_of_nonneg_right hδC (Nat.cast_nonneg (α := ℝ) n)]

/-- A positive-mass word of `k` copies of a label with `k * s + δ < 1` cannot reach the target. -/
private theorem mass_eq_zero_of_word {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s δ : ℝ} {e k : ℕ} {b : ZMod e} {μ lam : ZMod e → ℝ}
    (hP : StandingProfile l S P a) (hL : LabelProfile l S s e μ lam) (hs : 0 ≤ s) (he : 0 < e)
    (hb : ∀ᶠ n : ℕ in l, (n : ZMod e) = b) (hδ : 0 ≤ δ) (htail : LabelTail l S e 0 δ)
    (hk : (k : ℝ) * s + δ < 1) (r : Fin k → ZMod e) (hr : ∑ i, r i = b) :
    ¬ ∀ i, 0 < μ (r i) := by
  intro hpos
  have ht : LabelTail l S e (b - ∑ i, r i) δ := by simpa only [hr, sub_self] using htail
  have hrow := labelTailRow hP hL hs he hb r hpos hδ ht
  have hsum : 0 ≤ ∑ i, μ (r i) := Finset.sum_nonneg fun i _ => (hpos i).le
  linarith

/-- **Order eight.** If `4 ∣ n` eventually, a tail of multiples of eight from `1/4`, up to a
sublinear error, forces mass at most `1/30` through `7/30`. -/
theorem orderEight_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a δ : ℝ}
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n : ℕ in U, 4 ∣ n) (hδ : δ ≤ 1 / 4)
    {θ : ℕ → ℝ} (hθ : Tendsto (fun n => θ n / n) U (𝓝 0))
    (htail : ∀ᶠ n in U, ∀ z : ℕ, 8 ∣ z → δ * n + θ n ≤ z → z ∈ S n) :
    P (7 / 30) ≤ 1 / 30 := by
  have hC : LabelTail U S 8 0 (1 / 4) := labelTail_of_multiples hP hδ hθ htail
  obtain ⟨b, hb⟩ := eventually_targetLabel U 8
  have hb₀ : b ≠ 0 := by
    intro hb₀
    subst b
    have h := one_le_of_labelTail_target hP hb hC
    norm_num at h
  have hbcast : (b.cast : ZMod 4) = 0 := by
    obtain ⟨n, hbn, hdn⟩ := (hb.and hdiv).exists
    rw [← hbn, ZMod.cast_natCast (by decide : 4 ∣ 8)]
    exact (ZMod.natCast_eq_zero_iff n 4).mpr hdn
  have hb₄ : b = 4 := by
    have hcases : ∀ b : ZMod 8, b ≠ 0 → (b.cast : ZMod 4) = 0 → b = 4 := by decide +kernel
    exact hcases b hb₀ hbcast
  subst b
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (s := 7 / 30) (by norm_num) 8
  obtain ⟨τ, hτ₀, hτC, hτtail, hzero⟩ :=
    exists_zeroOnset hP hL (by decide) (by norm_num) (by norm_num) hC
  have hs : (0 : ℝ) ≤ 7 / 30 := by norm_num
  have hμ := labelMass_nonneg hL
  have hone (r : ZMod 8) (hr : r = 4) : μ r = 0 := by
    refine le_antisymm (le_of_not_gt fun hpos => ?_) (hμ r)
    exact mass_eq_zero_of_word hP hL hs (by decide) hb hτ₀ hτtail (k := 1)
      (by norm_num; linarith) (fun _ => r) (by simp [hr]) fun _ => hpos
  have htwo (r : ZMod 8) (hr : r + r = 4) : μ r = 0 := by
    refine le_antisymm (le_of_not_gt fun hpos => ?_) (hμ r)
    exact mass_eq_zero_of_word hP hL hs (by decide) hb hτ₀ hτtail (k := 2)
      (by norm_num; linarith) (fun _ => r) (by rw [Fin.sum_univ_two]; exact hr) fun _ => hpos
  have hpair (r t : ZMod 8) (hrt : r + t = 4) : ¬ (0 < μ r ∧ 0 < μ t) := by
    rintro ⟨hrpos, htpos⟩
    exact mass_eq_zero_of_word hP hL hs (by decide) hb hτ₀ hτtail (k := 2)
      (by norm_num; linarith) ![r, t] (by simpa [Fin.sum_univ_two] using hrt)
      (by intro i; fin_cases i <;> assumption)
  have hfour (r : ZMod 8) (hr : 4 • r = 4) (hpos : 0 < μ r) : μ r ≤ 7 / 30 - (1 - τ) / 4 := by
    have hleast := labelLeastRow hP hL hb hpos hτ₀ (k := 4)
      (by simpa only [hr, sub_self] using hτtail)
    have hpack := (labelPacking (by decide) hP hs hL hpos).1
    push_cast at hleast
    linarith
  have hodd (r t : ZMod 8) (hrt : r + t = 4) (hr : 4 • r = 4) (ht : 4 • t = 4) :
      μ r + μ t ≤ max 0 (7 / 30 - (1 - τ) / 4) := by
    have hm := le_max_right 0 (7 / 30 - (1 - τ) / 4)
    have hm₀ := le_max_left 0 (7 / 30 - (1 - τ) / 4)
    by_cases hrpos : 0 < μ r
    · have htzero : μ t ≤ 0 := le_of_not_gt fun htpos => hpair r t hrt ⟨hrpos, htpos⟩
      linarith [hfour r hr hrpos]
    · by_cases htpos : 0 < μ t
      · linarith [hfour t ht htpos, le_of_not_gt hrpos]
      · linarith [le_of_not_gt hrpos, le_of_not_gt htpos]
  have h13 := hodd 1 3 (by decide) (by decide) (by decide)
  have h57 := hodd 5 7 (by decide) (by decide) (by decide)
  have h2 := htwo 2 (by decide)
  have h4 := hone 4 rfl
  have h6 := htwo 6 (by decide)
  have htotal := sum_labelMass hP.toIsProfile hL
  have huniv : (Finset.univ : Finset (ZMod 8)) = {0, 1, 2, 3, 4, 5, 6, 7} := by decide +kernel
  rw [huniv] at htotal
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at htotal
  push_cast at htotal
  have hz₁ := le_max_left (7 / 30 - τ / 2) ((1 / 4 : ℝ) / 2)
  rcases le_total (7 / 30 - τ / 2) ((1 / 4 : ℝ) / 2) with hm | hm
  · rw [max_eq_right hm] at hzero
    rcases le_total 0 (7 / 30 - (1 - τ) / 4) with hn | hn
    · rw [max_eq_right hn] at h13 h57
      linarith
    · rw [max_eq_left hn] at h13 h57
      linarith
  · rw [max_eq_left hm] at hzero
    rcases le_total 0 (7 / 30 - (1 - τ) / 4) with hn | hn
    · rw [max_eq_right hn] at h13 h57
      linarith
    · rw [max_eq_left hn] at h13 h57
      linarith

/-- **Order nine.** If `3 ∣ n` eventually, a tail of multiples of nine from `7/25`, up to a
sublinear error, forces mass at most `1/30` through `7/30`. -/
theorem orderNine_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a δ : ℝ}
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n : ℕ in U, 3 ∣ n) (hδ : δ ≤ 7 / 25)
    {θ : ℕ → ℝ} (hθ : Tendsto (fun n => θ n / n) U (𝓝 0))
    (htail : ∀ᶠ n in U, ∀ z : ℕ, 9 ∣ z → δ * n + θ n ≤ z → z ∈ S n) :
    P (7 / 30) ≤ 1 / 30 := by
  have hC : LabelTail U S 9 0 (7 / 25) := labelTail_of_multiples hP hδ hθ htail
  obtain ⟨b, hb⟩ := eventually_targetLabel U 9
  have hb₀ : b ≠ 0 := by
    intro hb₀
    subst b
    have h := one_le_of_labelTail_target hP hb hC
    norm_num at h
  have hbcast : (b.cast : ZMod 3) = 0 := by
    obtain ⟨n, hbn, hdn⟩ := (hb.and hdiv).exists
    rw [← hbn, ZMod.cast_natCast (by decide : 3 ∣ 9)]
    exact (ZMod.natCast_eq_zero_iff n 3).mpr hdn
  have hb₃₆ : b = 3 ∨ b = 6 := by
    have hcases : ∀ b : ZMod 9, b ≠ 0 → (b.cast : ZMod 3) = 0 → b = 3 ∨ b = 6 := by
      decide +kernel
    exact hcases b hb₀ hbcast
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (s := 7 / 30) (by norm_num) 9
  obtain ⟨τ, hτ₀, hτC, hτtail, hzero⟩ :=
    exists_zeroOnset hP hL (by decide) (by norm_num) (by norm_num) hC
  have hs : (0 : ℝ) ≤ 7 / 30 := by norm_num
  have hμ := labelMass_nonneg hL
  have hshort (r : ZMod 9) (hr : r = b ∨ r + r = b ∨ r + r + r = b) : μ r = 0 := by
    refine le_antisymm (le_of_not_gt fun hpos => ?_) (hμ r)
    rcases hr with hr | hr | hr
    · exact mass_eq_zero_of_word hP hL hs (by decide) hb hτ₀ hτtail (k := 1)
        (by norm_num; linarith) (fun _ => r) (by simp [hr]) fun _ => hpos
    · exact mass_eq_zero_of_word hP hL hs (by decide) hb hτ₀ hτtail (k := 2)
        (by norm_num; linarith) (fun _ => r) (by rw [Fin.sum_univ_two]; exact hr) fun _ => hpos
    · exact mass_eq_zero_of_word hP hL hs (by decide) hb hτ₀ hτtail (k := 3)
        (by norm_num; linarith) (fun _ => r) (by rw [Fin.sum_univ_three]; exact hr)
        fun _ => hpos
  have hpair (x y : ZMod 9) (hxy : x + x + y = b) : ¬ (0 < μ x ∧ 0 < μ y) := by
    rintro ⟨hxpos, hypos⟩
    exact mass_eq_zero_of_word hP hL hs (by decide) hb hτ₀ hτtail (k := 3)
      (by norm_num; linarith) ![x, x, y] (by simpa [Fin.sum_univ_three] using hxy)
      (by intro i; fin_cases i <;> assumption)
  have hsix (r : ZMod 9) (hr : 6 • r = b) (hpos : 0 < μ r) : μ r ≤ 7 / 30 - (1 - τ) / 6 := by
    have hleast := labelLeastRow hP hL hb hpos hτ₀ (k := 6)
      (by simpa only [hr, sub_self] using hτtail)
    have hpack := (labelPacking (by decide) hP hs hL hpos).1
    push_cast at hleast
    linarith
  have hfamily (x y z : ZMod 9) (hxy : x + x + y = b) (hyz : y + y + z = b)
      (hzx : z + z + x = b) (hx : 6 • x = b) (hy : 6 • y = b) (hz : 6 • z = b) :
      μ x + μ y + μ z ≤ max 0 (7 / 30 - (1 - τ) / 6) := by
    have hm := le_max_right 0 (7 / 30 - (1 - τ) / 6)
    have hm₀ := le_max_left 0 (7 / 30 - (1 - τ) / 6)
    by_cases hxpos : 0 < μ x
    · have hy₀ : μ y ≤ 0 := le_of_not_gt fun hypos => hpair x y hxy ⟨hxpos, hypos⟩
      have hz₀ : μ z ≤ 0 := le_of_not_gt fun hzpos => hpair z x hzx ⟨hzpos, hxpos⟩
      linarith [hsix x hx hxpos]
    · by_cases hypos : 0 < μ y
      · have hz₀ : μ z ≤ 0 := le_of_not_gt fun hzpos => hpair y z hyz ⟨hypos, hzpos⟩
        linarith [hsix y hy hypos, le_of_not_gt hxpos]
      · by_cases hzpos : 0 < μ z
        · linarith [hsix z hz hzpos, le_of_not_gt hxpos, le_of_not_gt hypos]
        · linarith [le_of_not_gt hxpos, le_of_not_gt hypos, le_of_not_gt hzpos]
  have htotal := sum_labelMass hP.toIsProfile hL
  have huniv : (Finset.univ : Finset (ZMod 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by
    decide +kernel
  rw [huniv] at htotal
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at htotal
  push_cast at htotal
  have hrest : μ 1 + μ 2 + μ 3 + μ 4 + μ 5 + μ 6 + μ 7 + μ 8 ≤
      max 0 (7 / 30 - (1 - τ) / 6) := by
    rcases hb₃₆ with rfl | rfl
    · have h := hfamily 2 8 5 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)
      rw [hshort 1 (by decide), hshort 3 (by decide), hshort 4 (by decide),
        hshort 6 (by decide), hshort 7 (by decide)]
      linarith
    · have h := hfamily 1 4 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)
      rw [hshort 2 (by decide), hshort 3 (by decide), hshort 5 (by decide),
        hshort 6 (by decide), hshort 8 (by decide)]
      linarith
  have hpos : 0 ≤ 7 / 30 - (1 - τ) / 6 := by linarith
  rw [max_eq_right hpos] at hrest
  rcases le_total (7 / 30 - τ / 2) ((7 / 25 : ℝ) / 2) with hm | hm
  · rw [max_eq_right hm] at hzero
    linarith
  · rw [max_eq_left hm] at hzero
    linarith

/-- **The small steps.** At each step `d < 32` that does not divide `60060`, a tail of multiples
of `d` from the step's ceiling, up to a sublinear error, forces mass at most `1/30` through
`7/30`. The ceilings are those of the planar certificate: `1/4` and `7/25` at 8 and 9, A12's
literal ceiling at the composite steps 16, 18, 24, 25 and 27, and the prime ceilings. -/
theorem rayCeiling_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a δ : ℝ}
    {d : ℕ} (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n : ℕ in U, 60060 ∣ n)
    (hd : d ∈ ({8, 9, 16, 17, 18, 19, 23, 24, 25, 27, 29, 31} : Finset ℕ))
    (hδ : δ ≤ ((Certificates.Row0Planes.rayCeiling d).val : ℝ)) {θ : ℕ → ℝ}
    (hθ : Tendsto (fun n => θ n / n) U (𝓝 0))
    (htail : ∀ᶠ n in U, ∀ z : ℕ, d ∣ z → δ * n + θ n ≤ z → z ∈ S n) :
    P (7 / 30) ≤ 1 / 30 := by
  have hdvd (k : ℕ) (hk : k ∣ 60060) : ∀ᶠ n : ℕ in U, k ∣ n := hdiv.mono fun _ hn => hk.trans hn
  have hlit (hd' : d ∈ ({16, 18, 24, 25, 27} : Finset ℕ)) (hδ' : δ ≤ literalCeiling d) :
      P (7 / 30) ≤ 1 / 30 :=
    literalConductor_holds hP (hdvd 420 (by norm_num)) hd' hδ' hθ htail
  have hprime (hd' : d ∈ ({17, 19, 23, 29, 31} : Finset ℕ)) (hδ' : δ ≤ primeCeiling d) :
      P (7 / 30) ≤ 1 / 30 :=
    primeConductor_le hP hd' hδ' hθ htail
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [Certificates.Row0Planes.rayCeiling, Certificates.NQ.val,
    Certificates.NQ.den] at hδ
  · exact orderEight_le hP (hdvd 4 (by norm_num)) hδ hθ htail
  · exact orderNine_le hP (hdvd 3 (by norm_num)) hδ hθ htail
  · exact hlit (by decide) (by norm_num [literalCeiling]; linarith)
  · exact hprime (by decide) (by norm_num [primeCeiling,
      Certificates.Row0PrimeConductors.ceiling]; linarith)
  · exact hlit (by decide) (by norm_num [literalCeiling]; linarith)
  · exact hprime (by decide) (by norm_num [primeCeiling,
      Certificates.Row0PrimeConductors.ceiling]; linarith)
  · exact hprime (by decide) (by norm_num [primeCeiling,
      Certificates.Row0PrimeConductors.ceiling]; linarith)
  · exact hlit (by decide) (by norm_num [literalCeiling]; linarith)
  · exact hlit (by decide) (by norm_num [literalCeiling]; linarith)
  · exact hlit (by decide) (by norm_num [literalCeiling]; linarith)
  · exact hprime (by decide) (by norm_num [primeCeiling,
      Certificates.Row0PrimeConductors.ceiling]; linarith)
  · exact hprime (by decide) (by norm_num [primeCeiling,
      Certificates.Row0PrimeConductors.ceiling]; linarith)

end Erdos361.Row0
