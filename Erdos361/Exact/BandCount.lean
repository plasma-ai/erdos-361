module

public import Erdos361.Exact.BandCountLower
import Erdos361.Exact.BandCountMiddle
import Erdos361.Exact.BandCountTop
import Mathlib.Tactic.Linarith

/-!
# A finite exact interval count below every reciprocal

For n = (k + 1)u and kM ≤ n the gap z = n - kM changes the length
of the small initial segment. The count is sharp when the missing
terms of the upper interval fit within the available margin.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Split the interval into low, middle and high parts. The charge
against missing high terms depends on the side of the reciprocal. -/
theorem band_upper_of_top {A : Finset ℕ} {k n M u H B z b L : ℕ}
    (hk : 2 ≤ k) (hn : n = (k + 1) * u) (hz : n ≤ k * M + z) (hzu : z ≤ u)
    (hA : A ⊆ Finset.Icc 1 M) (ha : Avoids A n)
    (hH : H = (Finset.Ioc u M \ A).card) (hB : B = k * (k * (H + k) + 2))
    (hroom : u + z + (k + 1) * B + k * H + k * (k + 1) / 2 + k * b ≤ M)
    (htop : ∀ E ⊆ A, E ⊆ Finset.Icc 1 (z + B) → ∀ v, z + B ≤ v →
      ∀ T ⊆ A, T ⊆ Finset.Ioc v M → ∀ h, h = M - v - T.card →
      z + k * h + k * (k + 1) / 2 + B + k * b ≤ M - v → E.card + b ≤ h + L) :
    A.card + b ≤ M - (u - (k + 1) / 2) + L := by
  let v := u + k * B
  let U := A.filter (· ≤ v)
  let T := A.filter (fun x => ¬ x ≤ v)
  let E := U.filter (· < z + B)
  let C := U.filter (fun x => ¬ x < z + B)
  have hsplit : U.card + T.card = A.card := A.card_filter_add_card_filter_not (· ≤ v)
  have hsplit' : E.card + C.card = U.card := U.card_filter_add_card_filter_not (· < z + B)
  have hUA : U ⊆ A := Finset.filter_subset _ _
  have hTA : T ⊆ A := Finset.filter_subset _ _
  have hEA : E ⊆ A := (Finset.filter_subset _ _).trans hUA
  have hCA : C ⊆ A := (Finset.filter_subset _ _).trans hUA
  have hE : E ⊆ Finset.Icc 1 (z + B) := fun _ hx => Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp (hA (hEA hx))).1, Nat.le_of_lt (Finset.mem_filter.mp hx).2⟩
  have hC : C ⊆ Finset.Icc 1 v := fun _ hx => Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp (hA (hCA hx))).1, (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2⟩
  have hT : T ⊆ Finset.Ioc v M := fun _ hx => Finset.mem_Ioc.mpr
    ⟨Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2, (Finset.mem_Icc.mp (hA (hTA hx))).2⟩
  have hH' : H = M - u - (A ∩ Finset.Ioc u M).card := by
    rw [hH, ← Nat.card_Ioc (a := u) (b := M),
      ← Finset.card_sdiff_of_subset Finset.inter_subset_right]
    apply congrArg Finset.card
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hmiddle := band_middle_card_le hk hn hz ha hCA hC hH' hB rfl
    (fun _ hx => Nat.le_of_not_gt (Finset.mem_filter.mp hx).2)
  let h := M - v - T.card
  have hle : h ≤ H := by
    unfold h
    rw [hH, ← Nat.card_Ioc (a := v) (b := M), ← Finset.card_sdiff_of_subset hT]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hl, hr⟩ := Finset.mem_Ioc.mp hmem
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, hr⟩, ?_⟩
    · unfold v at hl
      omega
    · exact fun h' => hnot (Finset.mem_filter.mpr ⟨h', Nat.not_le_of_gt hl⟩)
  have hsize := Finset.card_le_card hT
  rw [Nat.card_Ioc] at hsize
  rw [Nat.succ_mul] at hroom
  have hBv : z + B ≤ v :=
    Nat.add_le_add hzu (Nat.le_mul_of_pos_left B (show 0 < k by omega))
  have hlow := htop E hEA hE v hBv T hTA hT h rfl (by
    have := Nat.mul_le_mul_left k hle
    unfold v
    omega)
  unfold h v at *
  omega

/-- Combine the middle count with the charge of low terms to high holes. -/
theorem band_upper {A : Finset ℕ} {k n M u H B z L : ℕ}
    (hk : 2 ≤ k) (hn : n = (k + 1) * u) (hz : n = k * M + z)
    (hA : A ⊆ Finset.Icc 1 M) (ha : Avoids A n)
    (hH : H = (Finset.Ioc u M \ A).card) (hB : B = k * (k * (H + k) + 2))
    (hroom : u + z + (k + 1) * B + k * H + k * (k + 1) / 2 ≤ M)
    (hL : z + (k - 1) * k / 2 ≤ (L + 1) * (L + 2) / 2) :
    A.card ≤ M - (u - (k + 1) / 2) + L := by
  have hzu : z ≤ u := by
    rw [Nat.succ_mul] at hn
    have := Nat.mul_le_mul_left k (show u ≤ M by omega)
    omega
  apply band_upper_of_top (b := 0) hk hn hz.le hzu hA ha hH hB (by simpa using hroom)
  intro E hEA hE v hBv T hTA hT h hh htop
  exact band_top_card_le hk hz ha hEA hE hBv hTA hT hh (by simpa using htop) hL

theorem band_budget (k H : ℕ) :
    (k + 1) * (k * (k * (H + k) + 2)) + k * H + k * (k + 1) ≤ (k + 1) ^ 5 * (H + 1) := by
  linarith only [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4),
    Nat.zero_le (k ^ 5), Nat.zero_le H, Nat.zero_le (k * H), Nat.zero_le (k ^ 2 * H),
    Nat.zero_le (k ^ 3 * H), Nat.zero_le (k ^ 4 * H), Nat.zero_le (k ^ 5 * H)]

/-- A fixed coefficient on the number of holes suffices. This form
isolates the positive margin required in the limiting argument. -/
theorem band_eq_of_stability {k n M u L : ℕ}
    (hk : 2 ≤ k) (hn : n = (k + 1) * u) (hM : k ≤ M) (hu : u ≤ M)
    (hkm : k * M ≤ n) (hL : L ≤ u - (k + 1) / 2)
    (hlo : L * (L + 1) / 2 < n - k * M + (k - 1) * k / 2)
    (hhi : n - k * M + (k - 1) * k / 2 ≤ (L + 1) * (L + 2) / 2)
    (hstable : ∀ A ⊆ Finset.Icc 1 M, Avoids A n → M - u ≤ A.card →
      (k + 1) ^ 5 * ((Finset.Ioc u M \ A).card + 1) + u + (n - k * M) ≤ M) :
    intervalMaximumSize M n = M - u + (k + 1) / 2 + L := by
  have hku : k ≤ u := by
    by_contra! h
    nlinarith only [Nat.mul_le_mul_left (k + 1) (show u + 1 ≤ k from h),
      Nat.mul_le_mul_left k hM, hkm, hn]
  rw [show M - u + (k + 1) / 2 = M - (u - (k + 1) / 2) by omega]
  refine le_antisymm (intervalMaximumSize_le ?_) (band_lower hk hn hM hu hkm hL hlo)
  intro A hA ha
  by_cases hsize : M - u ≤ A.card
  · let H := (Finset.Ioc u M \ A).card
    have hroom : (k + 1) ^ 5 * (H + 1) + u + (n - k * M) ≤ M := hstable A hA ha hsize
    have hbudget := band_budget k H
    exact band_upper (H := H) hk hn (Nat.add_sub_of_le hkm).symm hA ha rfl rfl (by omega) hhi
  · omega

end Erdos361.Reciprocal
