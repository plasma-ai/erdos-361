module

public import Erdos361.Exact.OrderFiveConductor
import Erdos361.UpperBound.Rows.Row10.Ordinary
import Erdos361.UpperBound.Rows.Row10.SmallMin
import Erdos361.UpperBound.Rows.Row10.UpperConductors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Equality on the ordinary strips

Take a point just below the cutoff so the left endpoint is strictly
smaller. The finitely many right endpoints let us do this without
losing the cutoff itself.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row10 Certificates T1Windows

private theorem order_five_strip {c a : ℝ} (hl : 9 / 22 < c) (hu : c ≤ 17 / 36)
    (ha : 1 / 100 ≤ a) (ha' : a ≤ 2 / 25) (hgap : c ≤ 7 / 16 → a ≤ 1 / 2 - c) :
    ∃ b ∈ strips, (b.left.val : ℝ) < c ∧ c ≤ b.right.val ∧ ∃ p s, Valid b p a s := by
  classical
  have hnear (L : List Strip) : ∃ t : ℝ, 9 / 22 ≤ t ∧ t < c ∧
      (t ≤ 7 / 16 → c ≤ 7 / 16) ∧ ∀ b ∈ L, t ≤ (b.right.val : ℝ) → c ≤ b.right.val := by
    induction L with
    | nil =>
      by_cases h : c ≤ 7 / 16
      · exact ⟨9 / 22, le_rfl, hl, fun _ => h, by simp⟩
      · exact ⟨(c + 7 / 16) / 2, by linarith, by linarith, by intro; linarith, by simp⟩
    | cons b L ih =>
      obtain ⟨t, ht, ht', hcut, hL⟩ := ih
      by_cases hb : c ≤ b.right.val
      · refine ⟨t, ht, ht', hcut, ?_⟩
        simp only [List.forall_mem_cons]
        exact ⟨fun _ => hb, hL⟩
      let u := max t ((c + b.right.val) / 2)
      have htu : t ≤ u := le_max_left _ _
      refine ⟨u, ht.trans htu, max_lt ht' (by linarith), fun h => hcut (htu.trans h), ?_⟩
      simp only [List.forall_mem_cons]
      exact ⟨fun h => by linarith [le_max_right t ((c + b.right.val) / 2)],
        fun d hd h => hL d hd (htu.trans h)⟩
  obtain ⟨t, ht, ht', hcut, hL⟩ := hnear strips
  rcases ordinary_cover ht (ht'.le.trans hu) ha ha' with h | ⟨b, hb, h₁, h₂, hp⟩
  · linarith [hgap (hcut h.1), h.2]
  · exact ⟨b, hb, h₁.trans_lt ht', hL b hb h₂, hp⟩

/-- On the ordinary strips a competitive profile must have an
order-five conductor. The small minimum estimate covers the bottom. -/
theorem order_five_ordinary {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 6 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 9 / 22 < c) (hu : c ≤ 17 / 36) (ha : a ≤ 2 / 25)
    (hgap : c ≤ 7 / 16 → a ≤ 1 / 2 - c) (hm : (2 * c - 1 / 4) / 5 ≤ P c) :
    HasConductor U S 5 c := by
  obtain ⟨b, hb, hlo, hhi, p, s, hp⟩ := order_five_strip hl hu
    (le_max_left (1 / 100) a) (max_le (by norm_num) ha)
    (fun h => max_le (by linarith) (hgap h))
  have h6 := hS.mono fun _ h => h.1
  have hmono := Shared.profile_monotone hP.toIsProfile hhi
  by_contra h5
  have hno : ∀ ce ∈ b.ceilings.zipIdx, ¬ HasConductor U S (5 + 2 * ce.2) ce.1.val := by
    intro ce hce hC
    rcases strip_conductor_rows hb hce with ⟨h0, hC'⟩ | ⟨he, g, hg, hl', hr', hC'⟩
    · rw [h0, hC'] at hC
      exact h5 (hC.mono hlo.le)
    · rw [← hC'] at hC
      have h := profile_le_of_upper_conductor he hg hP h6 hC
      obtain ⟨_, _, _, _, _, hbound⟩ := T1Conductor.gate_geometry he hg
      rw [hl'] at hbound
      rw [hr'] at h
      linarith
  rcases le_or_gt a (1 / 100) with h | h
  · obtain ⟨C7, C9, hm7, hm9, hC7, hC9⟩ := smallCeilingRows hb
    have h7 : ¬ HasConductor U S 7 (1 / 3) := fun h => hno (C7, 1) hm7 (h.mono hC7)
    have h9 : ¬ HasConductor U S 9 (1 / 3) := fun h => hno (C9, 2) hm9 (h.mono hC9)
    linarith [smallMin_profile_saving hP hS hl.le hu h h5 h7 h9]
  · rw [max_eq_right h.le] at hp
    linarith [ordinary_profile_on_strip hb hP hS (by linarith) hp hno]

end Erdos361.Reciprocal
