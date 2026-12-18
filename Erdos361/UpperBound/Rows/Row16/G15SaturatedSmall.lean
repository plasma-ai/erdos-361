module

public import Erdos361.UpperBound.General.RankLabelCost
import Erdos361.Certificates.Row16G15Small.Sound
import Erdos361.UpperBound.Rows.Row17.SaturatedRows
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The small saturated quotient comparisons for G15 -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row16

private theorem g15_pair_short_miss {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {e : ℕ} {b c x y : ZMod e} {μ lam : ZMod e → ℝ}
    (hP : StandingProfile U S P a) (hL : LabelProfile U S s e μ lam) (he : 0 < e)
    (hs : 0 < s) (hH : 0 ≤ 1 - 2 * s) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : LabelTail U S e c (1 - 2 * s))
    (hx : x = 0 ∨ 0 < μ x) (hy : y = 0 ∨ 0 < μ y) : c + x + y ≠ b := by
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale (fun _ => by positivity)
  have hcost (r : ZMod e) (hr : r = 0 ∨ 0 < μ r) : ∃ z, 0 ≤ z ∧ z < s ∧ LabelCost U S e r z := by
    rcases hr with rfl | hr
    · exact ⟨0, le_rfl, hs, labelCost_zero e⟩
    · have h := labelPacking he hP hs.le hL hr
      exact ⟨lam r, ha.trans h.2, by linarith only [h.1, hr], labelCost_of_leastScale hP.le_atTop hL hr⟩
  obtain ⟨u, hu₀, hu, hx⟩ := hcost x hx
  obtain ⟨v, _, hv, hy⟩ := hcost y hy
  intro hword
  have htail₁ := labelTail_add_labelCost hH htail hx
  have htail₂ := labelTail_add_labelCost (add_nonneg hH hu₀) htail₁ hy
  rw [hword] at htail₂
  linarith only [one_le_of_labelTail_target hP hb htail₂, hu, hv]

private theorem g15_mass_with_one_companion {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {e : ℕ} [NeZero e] {μ lam : ZMod e → ℝ}
    (hP : StandingProfile U S P a) (hL : LabelProfile U S s e μ lam) (hs : 0 ≤ s)
    (hone : ∀ r t : ZMod e, r ≠ 0 → t ≠ 0 → 0 < μ r → 0 < μ t → r = t) :
    (e : ℝ) * P s ≤ s ∨ ∃ r : ZMod e, r ≠ 0 ∧ 0 < μ r ∧ (e : ℝ) * P s = μ 0 + μ r := by
  classical
  have hsum := sum_labelMass hP.toIsProfile hL
  have hrestrict (A : Finset (ZMod e)) (hA : ∀ r, 0 < μ r → r ∈ A) :
      (∑ r : ZMod e, μ r) = ∑ r ∈ A, μ r := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro r _ hr
    exact le_antisymm (le_of_not_gt (fun h => hr (hA r h))) (labelMass_nonneg hL r)
  by_cases hComp : ∃ r : ZMod e, r ≠ 0 ∧ 0 < μ r
  · obtain ⟨r, hr, hp⟩ := hComp
    right
    refine ⟨r, hr, hp, ?_⟩
    rw [hrestrict ({0, r} : Finset (ZMod e))] at hsum
    · simpa [Ne.symm hr] using hsum.symm
    · intro t ht
      by_cases ht' : t = 0
      · simp [ht']
      · simp [hone t r ht' hr ht hp]
  · left
    have ha : 0 ≤ a := ge_of_tendsto' hP.scale (fun _ => by positivity)
    have hzero := (labelMass_le_width (NeZero.pos e) hP hs hL 0).trans
      (max_le hs (by linarith only [ha]))
    rw [hrestrict ({0} : Finset (ZMod e))] at hsum
    · simpa [← hsum] using hzero
    · intro r hr
      by_contra h
      exact hComp ⟨r, by simpa using h, hr⟩

/-- At order seven, the retained companion pays for any early width through
reflection about the positive missing zero-class residual. -/
theorem g15_saturated_seven_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {b : ZMod 7} {C : Finset (ZMod 7)}
    (hP : StandingProfile U S P a) (hs₀ : 11 / 40 ≤ s) (hs₁ : s ≤ 1 / 2)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 7) = b) (hC₀ : 0 ∈ C) (hcard : 2 * C.card + 1 = 7)
    (hmiss : b ∉ C + C) (htail : ∀ c ∈ C, LabelTail U S 7 c (1 - 2 * s)) :
    P s ≤ (2 * s - 1 / 6) / 7 := by
  classical
  let _ : Fact (Nat.Prime 7) := ⟨by decide +kernel⟩
  have hs : 0 < s := by linarith only [hs₀]
  have hH : 0 ≤ 1 - 2 * s := by linarith only [hs₁]
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs.le 7
  have hb₀ : b ≠ 0 := by
    rintro rfl
    exact hmiss (Finset.mem_add.mpr ⟨0, hC₀, 0, hC₀, by simp⟩)
  let A := Finset.univ.filter fun r : ZMod 7 => r = 0 ∨ 0 < μ r
  have hA₀ : 0 ∈ A := by simp [A]
  have hshort {c x y : ZMod 7} (hc : c ∈ C) (hx : x ∈ A) (hy : y ∈ A) : c + x + y ≠ b :=
    g15_pair_short_miss hP hL (by decide) hs hH hb (htail c hc)
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hA : A.card ≤ 2 := by
    by_contra h
    let W : Fin 2 → Finset (ZMod 7) := fun _ => A
    have hw := mem_sumFinset_of_halfSupportRank C W (fun _ => 2) b hC₀ hcard
      (fun _ => hA₀) (fun _ => by change 3 ≤ A.card; omega) (by
        intro d hd hdvd _
        rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hdvd with rfl | rfl
        · omega
        · norm_num [halfSupportRank, Fin.sum_univ_two])
    obtain ⟨w, hmem, hsum⟩ := (OpenMathAgents.mem_sumFinset_iff _ _).mp hw
    have hc : w (Fin.last 2) ∈ C := by simpa only [Fin.snoc_last] using hmem (Fin.last 2)
    have hx (i : Fin 2) : w i.castSucc ∈ A := by simpa [W] using hmem i.castSucc
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_two] at hsum
    exact hshort hc (hx 0) (hx 1) (by simpa only [add_assoc, add_left_comm, add_comm] using hsum)
  have hOne (r t : ZMod 7) (hr : r ≠ 0) (ht : t ≠ 0) (hm : 0 < μ r) (hn : 0 < μ t) : r = t := by
    by_contra h
    have hsub : ({0, r, t} : Finset (ZMod 7)) ⊆ A := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp [A, hm, hn]
    have hh := Finset.card_le_card hsub
    simp [Ne.symm hr, Ne.symm ht, h] at hh
    omega
  rcases g15_mass_with_one_companion hP hL hs.le hOne with hm | ⟨r, hr, hm, hsum⟩
  · norm_num at hm
    linarith only [hm, hs₀]
  · have hshort' (c : ZMod 7) (hc : c ∈ C) (x : ZMod 7) (hx : x ∈ ({0,r} : Finset (ZMod 7)))
        (y : ZMod 7) (hy : y ∈ ({0,r} : Finset (ZMod 7))) : c + x + y ≠ b := by
      have hmem (v : ZMod 7) (hv : v ∈ ({0,r} : Finset (ZMod 7))) : v ∈ A := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp [A, hm]
      exact hshort hc (hmem x hx) (hmem y hy)
    obtain ⟨h, k, h₄, h₆, _, hratio, hword, hC⟩ :=
      Certificates.Row16G15Small.seven_arities hb₀ hr hC₀ (by omega) hmiss hshort'
    have hp := labelPacking (by decide : 0 < 7) hP hs.le hL hm
    have hky := labelLeastRow hP hL hb hm hH (htail _ hC)
    have ha : 0 ≤ a := ge_of_tendsto' hP.scale (fun _ => by positivity)
    have hh₀ : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
    have hh₄ : (4 : ℝ) ≤ h := by exact_mod_cast h₄
    have hh₆ : (h : ℝ) ≤ 6 := by exact_mod_cast h₆
    have hratio' : 4 * (k : ℝ) ≤ 3 * (h : ℝ) := by exact_mod_cast hratio
    have hhy := mul_le_mul_of_nonneg_right hratio' (ha.trans hp.2)
    have hrecip := one_div_le_one_div_of_le hh₀ hh₆
    let N := 1 - (h : ℝ) * lam r
    have hNhi : N ≤ s := by dsimp [N]; linarith only [hky, hhy, hs₀]
    norm_num at hsum
    by_cases hN : 0 ≤ N
    · have hZ := Row17.saturated_zero_reflection hP hL (by decide : 0 < 7) hs.le hb hm hword
      change μ 0 ≤ max (N / 2) (s - N / 2) at hZ
      rw [max_eq_right (by linarith only [hNhi])] at hZ
      have hmul : 0 ≤ ((h : ℝ) - 2) * N := mul_nonneg (by linarith only [hh₄]) hN
      have hOne : N + h * lam r = 1 := by dsimp [N]; ring
      have hpay : 1 / (h : ℝ) ≤ lam r + N / 2 := by
        rw [div_le_iff₀ hh₀]
        linarith only [hOne, hmul]
      linarith only [hsum, hZ, hp.1, hpay, hrecip]
    · have hZ := (labelMass_le_width (by decide : 0 < 7) hP hs.le hL 0).trans
        (max_le hs.le (by linarith only [ha]))
      have hpay : 1 / (h : ℝ) ≤ lam r := by
        rw [div_le_iff₀ hh₀]
        have ht := le_of_not_ge hN
        dsimp [N] at ht
        linarith only [ht]
      linarith only [hsum, hZ, hp.1, hpay, hrecip]

/-- At order nine, only one nonzero eligible label survives. Five entries
from its support with zero suffice for the rank test. -/
theorem g15_saturated_nine_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {b : ZMod 9} {C : Finset (ZMod 9)}
    (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (hs₀ : 11 / 40 ≤ s) (hs₁ : s ≤ 1 / 2)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 9) = b) (hC₀ : 0 ∈ C) (hcard : 2 * C.card + 1 = 9)
    (hmiss : b ∉ C + C) (htail : ∀ c ∈ C, LabelTail U S 9 c (1 - 2 * s)) :
    P s ≤ (2 * s - 1 / 6) / 7 := by
  classical
  have hs : 0 < s := by linarith only [hs₀]
  have hH : 0 ≤ 1 - 2 * s := by linarith only [hs₁]
  have hb₀ : b ≠ 0 := by
    rintro rfl
    exact hmiss (Finset.mem_add.mpr ⟨0, hC₀, 0, hC₀, by simp⟩)
  have hbv : b.val = 3 ∨ b.val = 6 := by
    obtain ⟨n, hdiv, hn⟩ := (h60.and hb).exists
    have ht : b.val = n % 9 := by rw [← hn, ZMod.val_natCast]
    have h3 := Nat.dvd_iff_mod_eq_zero.mp ((by decide : 3 ∣ 60).trans hdiv)
    have hval : b.val ≠ 0 := fun hz => hb₀ ((ZMod.val_eq_zero _).mp hz)
    omega
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs.le 9
  have hOne (r t : ZMod 9) (hr : r ≠ 0) (ht : t ≠ 0) (hm : 0 < μ r) (hn : 0 < μ t) : r = t := by
    by_contra h
    obtain ⟨c, hc, x, hx, y, hy, hword⟩ :=
      Certificates.Row16G15Small.nine_pair hbv hr ht h hC₀ (by omega) hmiss
    have hmem (v : ZMod 9) (hv : v ∈ ({0,r,t} : Finset (ZMod 9))) : v = 0 ∨ 0 < μ v := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr hm
      · exact Or.inr hn
    exact g15_pair_short_miss hP hL (by decide) hs hH hb (htail c hc)
      (hmem x hx) (hmem y hy) hword
  rcases g15_mass_with_one_companion hP hL hs.le hOne with hm | ⟨r, hr, hm, hsum⟩
  · norm_num at hm
    linarith only [hm, hs₀]
  · let A : Finset (ZMod 9) := {0,r}
    have hp := labelPacking (by decide : 0 < 9) hP hs.le hL hm
    have ha : 0 ≤ a := ge_of_tendsto' hP.scale (fun _ => by positivity)
    have hzero := (labelMass_le_width (by decide : 0 < 9) hP hs.le hL 0).trans
      (max_le hs.le (by linarith only [ha]))
    have hcost (z : ZMod 9) (hz : z ∈ A) : LabelCost U S 9 z (lam r) := by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · obtain ⟨m, hm, hlim⟩ := labelCost_zero (l := U) (S := S) 9
        refine ⟨m, hm, fun ε hε => (hlim ε hε).mono fun n hn => hn.trans ?_⟩
        exact mul_le_mul_of_nonneg_right (by linarith only [ha.trans hp.2]) (Nat.cast_nonneg n)
      · rw [Finset.mem_singleton.mp hz]
        exact labelCost_of_leastScale hP.le_atTop hL hm
    have H := one_le_of_halfSupportRankLabelCosts (k := 5) hP b hb C (fun _ => A)
      (fun _ => 1) (fun _ => lam r) hC₀ hcard (fun _ => Finset.mem_insert_self _ _)
      (fun _ => by simp [A, Ne.symm hr]) (by
        intro d hd hdvd hb'
        have hdhi := Nat.le_of_dvd (by decide : 0 < 9) hdvd
        have hc : d = 3 ∨ d = 9 := by
          interval_cases d <;> norm_num at hdvd <;> norm_num
        rcases hc with rfl | rfl
        · rw [ZMod.cast_eq_val] at hb'
          rcases hbv with h | h
          · rw [h] at hb'
            exact (hb' (by decide +kernel)).elim
          · rw [h] at hb'
            exact (hb' (by decide +kernel)).elim
        · norm_num [halfSupportRank]) hH htail (fun _ => hcost)
    norm_num [nsmul_eq_mul] at H hsum
    linarith only [H, hsum, hzero, hp.1, hs₀]

end Erdos361.Row16
