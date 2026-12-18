module

public import Erdos361.Exact.SevenMoreClasses

/-!
# The lower cutoff on the order-seven ramp past one third

If the first two progressions gain three sites between them, their
first terms x and y have sum strictly below n / 2. Fix these two and
the second term of the second progression. Each remaining term of
the first progression is either large or forces a distinct hole.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem seven_more_low_count {A X Y Z : Finset ℕ} {N n : ℕ}
    (h6 : 6 ∣ n) (h7 : ¬ 7 ∣ n) (hn : 10000 ≤ n) (hl : 7 * n ≤ 20 * N) (hu : 2 * N < n)
    (ha : Avoids A n) (hc : SevenMoreClasses A X Y Z N n) :
    A.card ≤ sevenMoreCount N n + 2 := by
  have hcnt := hc.count
  rw [hc.low (by omega)] at hcnt
  have hX (x : ℕ) (hx : x ∈ X) : x ≤ N ∧ x % 7 = n / 6 % 7 ∧ 1000 * (n / 6) ≤ 1000 * x + n := by
    obtain ⟨_, hxN, hd, hxl⟩ := hc.one x hx
    exact ⟨hxN, by omega, hxl⟩
  have hY (y : ℕ) (hy : y ∈ Y) : y ≤ N ∧ y % 7 = n / 3 % 7 ∧ 1000 * (n / 3) ≤ 1000 * y + n := by
    obtain ⟨_, hyN, hd, hyl⟩ := hc.two y hy
    exact ⟨hyN, by omega, hyl⟩
  unfold sevenMoreCount
  by_contra! hbad
  have hxcard : 0 < X.card := by
    have := seven_more_cap (by omega) hY
    omega
  have hycard : 2 ≤ Y.card := by
    have := seven_more_cap (by omega) hX
    omega
  obtain ⟨x, hx, hxr⟩ := seven_more_first (t := n / 6) (M := N) (by omega)
    (fun u hu => ⟨(hX u hu).1, (hX u hu).2.1⟩) (card_pos.mp hxcard)
  obtain ⟨y, hy, hyr⟩ := seven_more_first (t := n / 3) (M := N) (by omega)
    (fun u hu => ⟨(hY u hu).1, (hY u hu).2.1⟩) (card_pos.mp (by omega : 0 < Y.card))
  obtain ⟨z, hz, hzr⟩ := seven_more_first (t := n / 3) (M := N) (X := Y.erase y) (by omega)
    (fun u hu => ⟨(hY u (mem_erase.mp hu).2).1, (hY u (mem_erase.mp hu).2).2.1⟩)
    (card_pos.mp (by rw [card_erase_of_mem hy]; omega))
  rw [card_erase_of_mem hy] at hzr
  obtain ⟨hxA, _, hxd, hxl⟩ := hc.one x hx
  obtain ⟨hyA, _, hyd, hyl⟩ := hc.two y hy
  obtain ⟨hzA, _, hzd, hzl⟩ := hc.two z (mem_erase.mp hz).2
  let B : Finset ℕ := {x, y, z}
  have hB : B ⊆ A := insert_subset hxA (insert_subset hyA (singleton_subset_iff.mpr hzA))
  have hsum : (∑ b ∈ B, b) = x + (y + z) := by
    have hne : x ∉ ({y, z} : Finset ℕ) := by simp; omega
    rw [sum_insert hne, sum_pair (mem_erase.mp hz).1.symm]
  have hb (b : ℕ) (h : b ∈ B) : ¬ 7 ∣ b := by
    simp only [B, mem_insert, mem_singleton] at h
    omega
  have hcharge := seven_more_charge (M := N) (X := X.erase x) h6 ha hB hb
    (by rw [hsum]; omega) (by omega) (by rw [hsum]; unfold sevenMoreTop; omega) (by
      intro t ht
      obtain ⟨htx, htX⟩ := mem_erase.mp ht
      obtain ⟨htA, htN, htd, htl⟩ := hc.one t htX
      refine ⟨htA, ?_, by omega, htd, htN, by rw [hsum]; omega⟩
      simp only [B, mem_insert, mem_singleton]
      omega)
  rw [card_erase_of_mem hx, hsum] at hcharge
  unfold sevenMoreTop at hxr hyr hzr hcharge
  omega

theorem seven_more_upper {A : Finset ℕ} {N n : ℕ}
    (h6 : 6 ∣ n) (h7 : ¬ 7 ∣ n) (hn : 10000 ≤ n) (hl : 7 * n ≤ 20 * N) (hu : 2 * N < n)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n) (hs : SevenMoreShape N n A) :
    A.card ≤ sevenMoreCount N n + 2 :=
  seven_more_low_count h6 h7 hn hl hu ha (seven_more_classes h7 hA hs)

end Erdos361.Reciprocal
