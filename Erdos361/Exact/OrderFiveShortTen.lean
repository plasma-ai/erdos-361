module

public import Erdos361.UpperBound.Rows.Row10.ConductorLabels
public import Erdos361.UpperBound.Rows.Row10.ShortGates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strictness for a short conductor of order ten

Relabel the nonzero even target as two. The occupied classes apart
from zero take at most one member of each of three pairs. At equality
the word bounds would force the zero class to have full mass.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row10 Certificates.T1Conductor

private theorem order_five_ten_words {c : ℝ} {u : ℕ → ℝ}
    (hl : 2 / 5 < c) (hu : c < 9 / 22) (h : WordRows 10 2 c (1 / 33) u)
    (hzero : u 0 < c) : ∑ i ∈ Finset.range 10, u i < 4 * c - 1 / 2 := by
  have hpair (i j : ℕ) (he : (i + j) % 10 = 2) : u i = 0 ∨ u j = 0 := by
    by_cases hi : 0 < u i
    · right
      apply le_antisymm _ (h.nonneg _)
      by_contra! hj
      have hr := (h.word [i, j] (by simp [hi, hj]) (by simpa using he)).1
      norm_num at hr
      linarith
    · exact Or.inl (le_antisymm (le_of_not_gt hi) (h.nonneg i))
  have h1 : u 1 = 0 := (hpair 1 1 (by decide)).elim id id
  have h6 : u 6 = 0 := (hpair 6 6 (by decide)).elim id id
  have h39 := hpair 3 9 (by decide)
  have h48 := hpair 4 8 (by decide)
  have h57 := hpair 5 7 (by decide)
  have hsum : ∑ i ∈ Finset.range 10, u i =
      u 0 + u 3 + u 4 + u 5 + u 7 + u 8 + u 9 := by
    norm_num [Finset.sum_range_succ, h1, h6, h.absent]
  rw [hsum]
  have hlast : u 5 + u 7 ≤ c := by rcases h57 with h5 | h7 <;> linarith [h.site 5, h.site 7]
  have hmax3 : max 0 (3 * c - 1) = 3 * c - 1 := max_eq_right (by linarith)
  have hmax4 : max 0 (4 * c - 1) = 4 * c - 1 := max_eq_right (by linarith)
  have hmax8 : max 0 (8 * c - 1) = 8 * c - 1 := max_eq_right (by linarith)
  have h3 : u 0 + 4 * u 3 ≤ 5 * c - 1 := by
    by_cases hp : 0 < u 3
    · have hr := (h.word [3, 3, 3, 3] (by simpa using hp) (by decide)).2
      norm_num at hr
      rw [hmax4] at hr
      linarith
    · linarith
  have h4 : u 0 + 4 * u 4 ≤ 5 * c - 1 := by
    by_cases hp : 0 < u 4
    · have hr := (h.word [4, 4, 4] (by simpa using hp) (by decide)).2
      norm_num at hr
      rw [hmax3] at hr
      linarith [h.site 4]
    · linarith
  have h8 : u 0 + 4 * u 8 ≤ 5 * c - 1 := by
    by_cases hp : 0 < u 8
    · have hr := (h.word [8, 8, 8, 8] (by simpa using hp) (by decide)).2
      norm_num at hr
      rw [hmax4] at hr
      linarith
    · linarith
  by_cases h9 : 0 < u 9
  swap
  · rcases h48 with hr | hr <;> linarith
  have hz := h39.resolve_right h9.ne'
  by_cases hp : 0 < u 4
  · have hr := (h.word [9, 9, 4] (by simp [h9, hp]) (by decide)).2
    norm_num at hr
    rw [hmax3] at hr
    linarith [h48.resolve_left hp.ne', h.site 4]
  by_cases hq : 0 < u 8
  swap
  · have hr := (h.word [9, 9, 9, 9, 9, 9, 9, 9] (by simpa using h9) (by decide)).2
    norm_num at hr
    rw [hmax8] at hr
    linarith
  by_cases hs : 0 < u 5
  · have hr := (h.word [9, 8, 5] (by simp [h9, hq, hs]) (by decide)).2
    norm_num at hr
    rw [hmax3] at hr
    linarith [h57.resolve_left hs.ne']
  by_cases ht : 0 < u 7
  · have hr := (h.word [9, 8, 8, 7] (by simp [h9, hq, ht]) (by decide)).2
    norm_num at hr
    rw [hmax4] at hr
    linarith [h.site 7, h.site 9]
  · linarith [h.site 9]

/-- Every nonzero target divisible by six modulo ten is a unit times two. -/
private theorem order_five_ten_unit (t : ZMod 10) (ht : t ≠ 0)
    (h6 : ∃ k : ZMod 10, t = 6 * k) : ∃ q : (ZMod 10)ˣ, (q : ZMod 10) * 2 = t := by
  obtain ⟨k, rfl⟩ := h6
  have h : ∀ z : ZMod 10, 6 * z ≠ 0 →
      6 * z = 2 ∨ 6 * z = 4 ∨ 6 * z = 6 ∨ 6 * z = 8 := by decide
  rcases h k ht with he | he | he | he <;> rw [he]
  · exact ⟨1, by decide⟩
  · exact ⟨⟨7, 3, by decide, by decide⟩, by decide⟩
  · exact ⟨⟨3, 7, by decide, by decide⟩, by decide⟩
  · exact ⟨⟨9, 9, by decide, by decide⟩, by decide⟩

/-- Equality with positive minimum excludes a short conductor of order ten. -/
theorem order_five_short_ten {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a c : ℝ} (hP : StandingProfile U S P a) (h6 : ∀ᶠ n in U, 6 ∣ n)
    (hl : 2 / 5 < c) (hu : c < 9 / 22) (ha : 0 < a) (he : P c = (2 * c - 1 / 4) / 5)
    (hC : HasConductor U S 10 (shortCeiling c 10)) : False := by
  rw [show shortCeiling c 10 = 1 / 33 by norm_num [shortCeiling]] at hC
  have ht := hC.labelTail
  have hs : 0 ≤ c := by linarith
  obtain ⟨t, ht0, htarget⟩ := exists_nonzero_conductor_target hP (by norm_num) ht
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U hs 10
  have hrows := conductorProfileRows (by decide : 0 < 10) hP hL hs (by norm_num)
    (by linarith) (by linarith) htarget ht
  obtain ⟨q, hq⟩ := order_five_ten_unit t ht0 (by
    obtain ⟨n, ⟨k, rfl⟩, hn⟩ := (h6.and htarget).exists
    exact ⟨k, by simpa using hn.symm⟩)
  have hw := order_five_ten_words hl hu
    (wordRows_of_relabeling hrows (by decide : 2 < 10) q (by simpa using hq)) (by
      simp only [Nat.cast_zero, mul_zero]
      exact (labelMass_le_width (by decide : 0 < 10) hP hs hL 0).trans_lt
        (max_lt (by linarith) (by linarith)))
  rw [sum_relabeling, sum_labelMass hP.toIsProfile hL] at hw
  norm_num at hw
  linarith

end Erdos361.Reciprocal
