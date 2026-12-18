module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The donor shell

Two copies of the members in a shell fill an interval determined by the shell's vacancies.
Reflecting that interval gives a gap in the submonoid below the omitted target. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Shared

open Classical in
/-- Translate the shell to a range and apply the two-set bound on holes. -/
private theorem shell_mem_of_holes (S : AddSubmonoid ℕ) {T E h V : ℕ}
    (hV : V = E - T - ((Finset.Ioc T E).filter (· ∈ S)).card)
    (hlo : 2 * T + 2 * V + 2 ≤ h) (hhi : h + 2 * V ≤ 2 * E) : h ∈ S := by
  let A := (Finset.range (E - T)).filter (fun i => T + 1 + i ∈ S)
  let shift : ℕ ↪ ℕ := ⟨fun i => T + 1 + i, fun _ _ h => Nat.add_left_cancel h⟩
  have hmap : A.map shift = (Finset.Ioc T E).filter (· ∈ S) := by
    ext k
    simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    change (∃ i, (i < E - T ∧ T + 1 + i ∈ S) ∧ T + 1 + i = k) ↔
      (T < k ∧ k ≤ E) ∧ k ∈ S
    constructor
    · rintro ⟨i, ⟨hi, hiS⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, hiS⟩
    · rintro ⟨⟨hkT, hkE⟩, hkS⟩
      refine ⟨k - (T + 1), ⟨by omega, ?_⟩, by omega⟩
      rwa [show T + 1 + (k - (T + 1)) = k by omega]
  have hcard := congrArg Finset.card hmap
  rw [Finset.card_map] at hcard
  have hD : E - T - A.card + (E - T - A.card) = 2 * V := by omega
  have hA : A ⊆ Finset.range (E - T) := Finset.filter_subset _ _
  obtain ⟨i, hi, j, hj, hij⟩ := exists_add_eq_of_holes (g := h - 2 * (T + 1)) hA hA
    (by rw [hD]; omega) (by rw [hD]; omega) (by rw [hD]; omega) (by rw [hD]; omega)
  have hiS := (Finset.mem_filter.mp hi).2
  have hjS := (Finset.mem_filter.mp hj).2
  have hh : T + 1 + i + (T + 1 + j) = h := by omega
  exact hh ▸ S.add_mem hiS hjS

/-- **Shell double and shell gap.** -/
theorem shellGap : ShellGap := by
  intro U S P a T E t' s' hP hT hE hts
  classical
  let L := (s' - t') - P s' + P t'
  let V (n : ℕ) := E n - T n - ((Finset.Ioc (T n) (E n)).filter (· ∈ S n)).card
  have hn0 : ∀ᶠ n : ℕ in (U : Filter ℕ), 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  have hTE : ∀ᶠ n in U, T n ≤ E n := by
    filter_upwards [hT.eventually_lt hE hts, hn0] with n hlt hn
    exact_mod_cast ((div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp hlt).le
  -- The shell vacancies have the limit given by the difference of the two prefix counts.
  have hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 L) := by
    have hPT := profileAlongCutoffs U S P hP.toIsProfile T t' hT
    have hPE := profileAlongCutoffs U S P hP.toIsProfile E s' hE
    refine (((hE.sub hT).sub hPE).add hPT).congr' ?_
    filter_upwards [hTE] with n hn
    have hc : ((Finset.Ioc (T n) (E n)).filter (· ∈ S n)).card ≤ E n - T n := by
      rw [← Nat.card_Ioc]
      exact Finset.card_filter_le _ _
    dsimp only [V]
    rw [Nat.cast_sub hc, Nat.cast_sub hn, semigroupPrefixCard_eq_add (S n) hn, Nat.cast_add]
    ring
  have hdouble (h : ℕ → ℕ) (η : ℝ) (hh : Tendsto (fun n => (h n : ℝ) / n) U (𝓝 η))
      (hlo : 2 * t' + 2 * L < η) (hhi : η < 2 * s' - 2 * L) :
      ∀ᶠ n in U, h n ∈ S n := by
    have htwo := (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)).mono_left hP.le_atTop
    have hleft := (((hT.const_mul 2).add (hV.const_mul 2)).add htwo).eventually_lt hh
      (show 2 * t' + 2 * L + 0 < η from by simpa using hlo)
    have hright := (hh.add (hV.const_mul 2)).eventually_lt (hE.const_mul 2)
      (show η + 2 * L < 2 * s' by linarith)
    filter_upwards [hleft, hright, hn0] with n hnL hnR hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hl : (2 * (T n : ℝ) + 2 * V n + 2) / n < (h n : ℝ) / n := by
      simpa only [add_div, mul_div_assoc] using hnL
    have hr : ((h n : ℝ) + 2 * V n) / n < 2 * (E n : ℝ) / n := by
      simpa only [add_div, mul_div_assoc] using hnR
    exact shell_mem_of_holes (S n) (V := V n) rfl
      (by exact_mod_cast ((div_lt_div_iff_of_pos_right hn').mp hl).le)
      (by exact_mod_cast ((div_lt_div_iff_of_pos_right hn').mp hr).le)
  refine ⟨hdouble, ?_⟩
  intro z ζ hzS hz hζ
  have ht0 : 0 ≤ t' := ge_of_tendsto hT (Eventually.of_forall fun _ => by positivity)
  have hL0 : 0 ≤ L := ge_of_tendsto hV (Eventually.of_forall fun _ => by positivity)
  have hζ1 : ζ < 1 := by linarith [hζ.2]
  have hzn : ∀ᶠ n in U, z n ≤ n := by
    filter_upwards [hz.eventually (gt_mem_nhds hζ1), hn0] with n hnz hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlt : (z n : ℝ) < n := by simpa using (div_lt_iff₀ hn').mp hnz
    exact_mod_cast hlt.le
  have hone : Tendsto (fun n : ℕ => (n : ℝ) / n) U (𝓝 1) :=
    tendsto_div_of_abs_sub_le (K := 0) hP.le_atTop (Eventually.of_forall fun n => by simp)
  have hreflect : Tendsto (fun n => ((n - z n : ℕ) : ℝ) / n) U (𝓝 (1 - ζ)) := by
    refine (hone.sub hz).congr' ?_
    filter_upwards [hzn] with n hn
    rw [Nat.cast_sub hn, sub_div]
  have hmem := hdouble (fun n => n - z n) (1 - ζ) hreflect
    (by linarith [hζ.2]) (by linarith [hζ.1])
  obtain ⟨n, hzS', hmem', hzn', hmiss⟩ := (hzS.and (hmem.and (hzn.and hP.omits))).exists
  exact (reflection (S n) n hmiss).1 [z n] (by simpa using hzS')
    (by simpa using hzn') (by simpa using hmem')

end Erdos361.Shared
