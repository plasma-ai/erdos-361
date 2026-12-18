module

public import Erdos361.Exact.SevenMoreClasses
import Mathlib.Tactic.Linarith

/-!
# The reflected order-seven count past one third

The strict progressions miss the midpoint. Fixing the least term
in each of the last two classes and charging the first class to
the missing multiples bounds the gain by two.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem seven_more_remainders {u d : ℕ} (h : u % 7 ≠ 0) (hd : d < u) :
    d % 7 + (u + d) % 7 + (2 * u + d) % 7 + (3 * u + d) % 7 =
      (u - d - 1) % 7 + (2 * u - d - 1) % 7 + (3 * u - d - 1) % 7 + 3 := by
  have hr : ∀ a b : Fin 7, a.val ≠ 0 →
      b.val + (a.val + b.val) % 7 + (2 * a.val + b.val) % 7 + (3 * a.val + b.val) % 7 =
        (6 + a.val - b.val) % 7 + (6 + 2 * a.val - b.val) % 7 +
          (6 + 3 * a.val - b.val) % 7 + 3 := by decide
  have he (j : ℕ) (hj : 1 ≤ j) :
      (j * (u % 7) + d % 7) % 7 = (j * u + d) % 7 ∧
      (6 + j * (u % 7) - d % 7) % 7 = (j * u - d - 1) % 7 := by
    have hmul := congrArg (j * ·) (Nat.mod_add_div u 7)
    rw [Nat.mul_add, mul_left_comm j 7] at hmul
    have hle := Nat.mul_le_mul_right u hj
    rw [one_mul] at hle
    have h₁ : j * u + d = j * (u % 7) + d % 7 + 7 * (j * (u / 7) + d / 7) := by omega
    have h₂ : j * u - d - 1 + 7 * (d / 7 + 1) =
        6 + j * (u % 7) - d % 7 + 7 * (j * (u / 7)) := by omega
    have h₂' := congrArg (fun z => z % 7) h₂.symm
    simp only [Nat.add_mul_mod_self_left] at h₂'
    exact ⟨by rw [h₁, Nat.add_mul_mod_self_left], h₂'⟩
  have h₁ := he 1 le_rfl
  simp only [one_mul] at h₁
  have h₂ := he 2 (by decide)
  have h₃ := he 3 (by decide)
  rw [← h₁.1, ← h₂.1, ← h₃.1, ← h₁.2, ← h₂.2, ← h₃.2]
  exact hr ⟨u % 7, Nat.mod_lt _ (by decide)⟩ ⟨d % 7, Nat.mod_lt _ (by decide)⟩ h

/-- The strict count through the reflected cutoff gains one term
per complementary pair and none for the midpoint. -/
theorem seven_more_reflect {n N M : ℕ} (h6 : 6 ∣ n) (h7 : ¬ 7 ∣ n)
    (hl : n / 3 ≤ N) (hu : 2 * N < n) (hM : M = n - N - 1) :
    sevenMoreCount M n + (M - n / 2) / 7 + 2 = n / 2 - N + sevenMoreCount N n + 1 := by
  let u := n / 6
  let d := M - n / 2
  have hr := seven_more_remainders (u := u) (d := d) (by unfold u; omega)
    (by unfold u d; omega)
  have he : u + d = M - n / 3 ∧ 2 * u + d = M - n / 6 ∧ 3 * u + d = M ∧
      u - d - 1 = N - n / 3 ∧ 2 * u - d - 1 = N - n / 6 ∧ 3 * u - d - 1 = N := by
    clear hr
    unfold u d
    omega
  obtain ⟨ha, hb, hc, hd, he, hf⟩ := he
  rw [ha, hb, hc, hd, he, hf] at hr
  unfold d at hr
  clear * - hr h6 hl hu hM
  have hh : n = 2 * (n / 2) ∧ N ≤ n / 2 ∧ n / 2 ≤ M ∧ M + N + 1 = n := by
    clear hr
    omega
  obtain ⟨he, hN, hm, hs⟩ := hh
  have hM3 : n / 3 ≤ M := by clear hr; omega
  have hN6 : n / 6 ≤ N := by clear hr; omega
  unfold sevenMoreCount
  linarith only [hr, he, hs, Nat.mod_add_div M 7, Nat.mod_add_div (M - n / 6) 7,
    Nat.mod_add_div (M - n / 3) 7, Nat.mod_add_div (M - n / 2) 7,
    Nat.mod_add_div N 7, Nat.mod_add_div (N - n / 6) 7, Nat.mod_add_div (N - n / 3) 7,
    Nat.sub_add_cancel (hN6.trans (hN.trans hm)), Nat.sub_add_cancel hM3,
    Nat.sub_add_cancel hm, Nat.sub_add_cancel hN6, Nat.sub_add_cancel hl, Nat.sub_add_cancel hN]

private theorem seven_more_high_count {A X Y Z : Finset ℕ} {M n : ℕ}
    (h6 : 6 ∣ n) (h7 : ¬ 7 ∣ n) (hn : 10000 ≤ n) (hl : 51 * n ≤ 100 * M)
    (ha : Avoids A n) (hc : SevenMoreClasses A X Y Z M n) :
    A.card ≤ sevenMoreCount M n + (M - n / 2) / 7 + 2 := by
  have hcnt := hc.count
  have hX (x : ℕ) (hx : x ∈ X) : x ≤ M ∧ x % 7 = n / 6 % 7 ∧ 1000 * (n / 6) ≤ 1000 * x + n := by
    obtain ⟨_, hxM, hd, hxl⟩ := hc.one x hx
    exact ⟨hxM, by omega, hxl⟩
  have hY (y : ℕ) (hy : y ∈ Y) : y ≤ M ∧ y % 7 = n / 3 % 7 ∧ 1000 * (n / 3) ≤ 1000 * y + n := by
    obtain ⟨_, hyM, hd, hyl⟩ := hc.two y hy
    exact ⟨hyM, by omega, hyl⟩
  have hZ (z : ℕ) (hz : z ∈ Z) : z ≤ M ∧ z % 7 = n / 2 % 7 ∧ 1000 * (n / 2) ≤ 1000 * z + n := by
    obtain ⟨_, hzM, hd, hzl⟩ := hc.three z hz
    exact ⟨hzM, by omega, hzl⟩
  unfold sevenMoreCount
  by_contra! hbad
  have hcard : 0 < Y.card ∧ 0 < Z.card := by
    have := seven_more_cap (by omega) hX
    have := seven_more_cap (by omega) hY
    have := seven_more_cap (by omega) hZ
    omega
  obtain ⟨y, hy, hyr⟩ := seven_more_first (t := n / 3) (M := M) (by omega)
    (fun u hu => ⟨(hY u hu).1, (hY u hu).2.1⟩) (card_pos.mp hcard.1)
  obtain ⟨z, hz, hzr⟩ := seven_more_first (t := n / 2) (M := M) (by omega)
    (fun u hu => ⟨(hZ u hu).1, (hZ u hu).2.1⟩) (card_pos.mp hcard.2)
  obtain ⟨hyA, _, hyd, hyl⟩ := hc.two y hy
  obtain ⟨hzA, _, hzd, hzl⟩ := hc.three z hz
  let B : Finset ℕ := {y, z}
  have hB : B ⊆ A := insert_subset hyA (singleton_subset_iff.mpr hzA)
  have hsum : (∑ b ∈ B, b) = y + z := sum_pair (by omega)
  have hb (b : ℕ) (h : b ∈ B) : ¬ 7 ∣ b := by
    simp only [B, mem_insert, mem_singleton] at h
    omega
  have hcharge := seven_more_charge (M := M) (X := X) h6 ha hB hb
    (by rw [hsum]; omega) (by omega) (by rw [hsum]; unfold sevenMoreTop; omega) (by
      intro x hx
      obtain ⟨hxA, hxM, hxd, hxl⟩ := hc.one x hx
      refine ⟨hxA, ?_, by omega, hxd, hxM, by rw [hsum]; omega⟩
      simp only [B, mem_insert, mem_singleton]
      omega)
  rw [hsum] at hcharge
  unfold sevenMoreTop at hyr hzr hcharge
  omega

theorem seven_more_upper_high {A : Finset ℕ} {N n : ℕ}
    (h6 : 6 ∣ n) (h7 : ¬ 7 ∣ n) (hn : 10000 ≤ n) (hl : n / 3 ≤ N)
    (hu : 100 * (N + 1) ≤ 49 * n) (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hs : SevenMoreShape (n - N - 1) n A) :
    A.card ≤ n / 2 - N + sevenMoreCount N n + 1 := by
  rw [← seven_more_reflect h6 h7 hl (by omega) rfl]
  exact seven_more_high_count h6 h7 hn (by omega) ha (seven_more_classes h7 hA hs)

end Erdos361.Reciprocal
