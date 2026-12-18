module

public import Erdos361.Exact.TenStability
import Erdos361.Exact.ElevenProfile

/-!
# The two possible dense sets at three tenths

A prefix reaching the leading term supplies the density needed for
one of the two finite counts. The same conclusion holds in any
avoiding superset, so it applies at seven tenths as well.
-/

@[expose] public section

open Filter Finset

namespace Erdos361.Reciprocal

theorem ten_alternatives :
    ∀ᶠ n in atTop, 420 ∣ n → ∀ v : ℕ, n = 10 * v → ∀ A : Finset ℕ, Avoids A n →
      ∀ C ⊆ A, C ⊆ Icc 1 (3 * v) → 3 * n / 55 ≤ C.card →
        (∃ D : ℕ, 1200 ≤ D ∧ 1000000 * D ≤ v - n / 11 ∧
          1000 * (Ioc (n / 11) v \ A).card ≤ D) ∨
        1000000000000 * ((multiplesInInterval (3 * v - 1) 11 \ A).card + 1) ≤ v := by
  have hs := ten_stability_cases (d := 420) (ramp := True) (fun hP hd hm => by
    simpa only [true_and] using eleven_profile hP hd hm) 1000000000000000
  filter_upwards [hs, eventually_ge_atTop 1000000000000000] with n h hn
  intro hd v he A ha C hC hc hsize
  subst n
  have hav : Avoids C (10 * v) :=
    fun B hb => ha B (mem_powerset.mpr ((mem_powerset.mp hb).trans hC))
  rw [show 3 * (10 * v) / 10 = 3 * v by omega, show 10 * v / 10 = v by omega] at h
  rcases h hd C hc hav hsize with hband | ⟨_, hramp⟩
  · left
    have hm : (Ioc (10 * v / 11) v \ A).card ≤ (Ioc (10 * v / 11) v \ C).card :=
      card_le_card (sdiff_subset_sdiff (Subset.refl _) hC)
    exact ⟨1200 + 1000 * (Ioc (10 * v / 11) v \ A).card, by omega, by omega, by omega⟩
  · right
    have hsub : multiplesInInterval (3 * v - 1) 11 ⊆ multiplesInInterval (3 * v) 11 := by
      exact image_mono _ (Icc_subset_Icc_right (by omega))
    have := card_le_card (sdiff_subset_sdiff hsub hC)
    omega

end Erdos361.Reciprocal
