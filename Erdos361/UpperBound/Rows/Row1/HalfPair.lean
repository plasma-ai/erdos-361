module

public import Erdos361.UpperBound.Shared.Statements
public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.General.LabelRows
import Erdos361.UpperBound.General.OccupiedFiberCost
import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.Rows.Row1.RampPairRanks
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The doubled-pair rate at the quarter join -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row1

open Shared

private theorem orderNine_triple {A B : Finset (ZMod 9)} {b : ZMod 9}
    (hb : b = 3 ∨ b = 6) (hA : 0 ∈ A) (hAB : A ⊆ B) (hcard : A.card + B.card = 5)
    (hmiss : b ∉ (A + B) + (A + B)) : b ∈ (B + B) + B := by
  have hB := hAB hA
  have hApos := Finset.card_pos.mpr ⟨0, hA⟩
  have hABcard := Finset.card_le_card hAB
  have hAe := Finset.card_erase_add_one hA
  have hBe := Finset.card_erase_add_one hB
  have ht₁ : ∀ p q r : ZMod 9, ∀ t ∈ ({3, 6} : Finset (ZMod 9)),
      let B' : Finset (ZMod 9) := {0, p, q, r}
      ({0} : Finset (ZMod 9)).card + B'.card = 5 →
      t ∉ B' + B' → t ∈ (B' + B') + B' := by decide +kernel
  have ht₂ : ∀ p q : ZMod 9, ∀ t ∈ ({3, 6} : Finset (ZMod 9)),
      let A' : Finset (ZMod 9) := {0, p}
      let B' : Finset (ZMod 9) := {0, p, q}
      A'.card + B'.card = 5 →
      t ∉ (A' + B') + (A' + B') → t ∈ (B' + B') + B' := by decide +kernel
  have hbt : b ∈ ({3, 6} : Finset (ZMod 9)) := by rcases hb with rfl | rfl <;> simp
  rcases (by omega : A.card = 1 ∨ A.card = 2) with h | h
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
    have hp₀ : p = 0 := by simpa only [hp, Finset.mem_singleton, eq_comm] using hA
    rw [hp₀] at hp
    obtain ⟨p, q, r, _, _, _, hB'⟩ := Finset.card_eq_three.mp (by omega : (B.erase 0).card = 3)
    have hBeq : B = {0, p, q, r} := by rw [← Finset.insert_erase hB, hB']
    simp only [hp, hBeq, show ({0} : Finset (ZMod 9)) = 0 from rfl, zero_add] at hmiss
    rw [hBeq]
    exact ht₁ p q r b hbt (by simpa only [hp, hBeq] using hcard) hmiss
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : (A.erase 0).card = 1)
    have hpA : p ∈ A.erase 0 := by rw [hp]; simp
    have hpB : p ∈ B.erase 0 :=
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hpA).1, hAB (Finset.mem_of_mem_erase hpA)⟩
    have he : ((B.erase 0).erase p).card = 1 := by
      have hh := Finset.card_erase_add_one hpB
      omega
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp he
    have hAeq : A = {0, p} := by rw [← Finset.insert_erase hA, hp]
    have hBeq : B = {0, p, q} := by
      rw [← Finset.insert_erase hB, ← Finset.insert_erase hpB, hq]
    rw [hAeq, hBeq] at hmiss
    rw [hBeq]
    exact ht₂ p q b hbt (by simpa only [hAeq, hBeq] using hcard) hmiss

/-- A slot with fewer than a quarter of a fiber of total holes gives pair tails and
individual costs on its occupied labels. Repeated labels are allowed. -/
theorem pair_tails_of_small_deficit {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a Y v : ℝ} {y V : ℕ → ℕ} {e : ℕ} {B : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (hy : IsActualPeriod U S y Y)
    (he : 0 < e) (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 v))
    (hholes : ∀ᶠ n in U, e ∣ y n ∧
      4 * (∑ c ∈ B, windowHoles (S n) (y n) e (V n) c) < y n / e) :
    (∀ c ∈ B, LabelCost U S e c (v - Y / 2)) ∧
      (∀ c ∈ B, ∀ d ∈ B, 0 ≤ 2 * v - 3 * Y / 2 ∧
        LabelTail U S e (c + d) (2 * v - 3 * Y / 2)) := by
  constructor
  · intro c hc
    apply labelCost_of_halfFullWindow hP.le_atTop he hy.tendsto hV
    filter_upwards [hholes] with n hn
    refine ⟨hn.1, ?_⟩
    have hh := Finset.single_le_sum (f := fun c => windowHoles (S n) (y n) e (V n) c)
      (fun _ _ => Nat.zero_le _) hc
    change y n / e - (windowFiber (S n) (y n) e (V n) c).card ≤ _ at hh
    omega
  · intro c hc d hd
    have ht := windowFiberPair_tail_of_fewHoles (a := c) (b := d) hP.le_atTop he hy hV hV (by
      filter_upwards [hholes] with n hn
      have hc' := Finset.single_le_sum (f := fun c => windowHoles (S n) (y n) e (V n) c)
        (fun _ _ => Nat.zero_le _) hc
      have hd' := Finset.single_le_sum (f := fun c => windowHoles (S n) (y n) e (V n) c)
        (fun _ _ => Nat.zero_le _) hd
      exact ⟨hn.1, by omega⟩)
    simpa only [two_mul] using ht

/-- The doubled pair through the Row 1 cutoff carries at most six elevenths of a period. -/
theorem windowMass_pair_le_sixEleven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a Y u v : ℝ} {y : ℕ → ℕ} (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hy : IsActualPeriod U S y Y)
    (hu : 0 ≤ u) (huv : u ≤ v) (hvs : v ≤ 79 / 280) (hbud : 2 * (u + v) ≤ 1 + Y) :
    windowMass P Y u + windowMass P Y v ≤ Y * (6 / 11) := by
  classical
  by_contra! hex
  let δ := windowMass P Y u + windowMass P Y v - Y / 2
  have hδ : Y / 22 < δ := by dsimp [δ]; linarith
  have hδ₀ : 0 < δ := by linarith [hy.pos]
  obtain ⟨e, b, A, B, L, V, _, _, _, hodd, hcap, hb₀, hA, hAB, hmiss, hrank, _,
    hL, hV, _, hsat⟩ := saturatedWindowPair_profile hP
      (h420.mono fun n hn => even_iff_two_dvd.mpr ((by decide : 2 ∣ 420).trans hn)) hy hu huv hbud
      (δ := δ) (by dsimp [δ]; ring) hδ₀
  have hnd : ¬ e ∣ 420 := by
    obtain ⟨n, hn, _, hs, _⟩ := (h420.and hsat).exists
    exact fun hd => hs.targetNotDvd (hd.trans hn)
  have he₉ := odd_order_ge_nine hodd hnd
  have he' : (e : ℝ) < 11 := hcap.trans_lt ((div_lt_iff₀ (by positivity : 0 < 2 * δ)).mpr (by linarith))
  have he₁₁ : e < 11 := by exact_mod_cast he'
  have heEq : e = 9 := by
    have heOdd := Nat.odd_iff.mp hodd
    omega
  subst e
  have hb : ∀ᶠ n : ℕ in U, (n : ZMod 9) = b := hsat.mono fun _ h => h.1
  have hbt : b = 3 ∨ b = 6 := by
    obtain ⟨n, hn, hbn⟩ := (h420.and hb).exists
    have hb3 : (b.cast : ZMod 3) = 0 := by
      rw [← hbn, ZMod.cast_natCast (by decide : 3 ∣ 9), ZMod.natCast_eq_zero_iff]
      exact (by decide : 3 ∣ 420).trans hn
    exact (by decide : ∀ t : ZMod 9, (t.cast : ZMod 3) = 0 → t ≠ 0 → t = 3 ∨ t = 6) b hb3 hb₀
  have htriple := orderNine_triple hbt hA hAB (by omega) hmiss
  obtain ⟨w, hw, t, ht, hwt⟩ := Finset.mem_add.mp htriple
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.mem_add.mp hw
  let J (n : ℕ) := (∑ c ∈ A, windowHoles (S n) (y n) 9 (L n) c) +
    ∑ c ∈ B, windowHoles (S n) (y n) 9 (V n) c
  have hlimL := projectedPrefixLimit U S P y Y hP.toIsProfile hy L u hL
  have hlimV := projectedPrefixLimit U S P y Y hP.toIsProfile hy V v hV
  have hlim : Tendsto (fun n => (J n : ℝ) / n) U
      (𝓝 (5 * (Y / 9) - (windowMass P Y u + windowMass P Y v))) := by
    refine (((hy.tendsto.div_const 9).const_mul 5).sub (hlimL.add hlimV)).congr' ?_
    filter_upwards [hsat, hy.mem, hy.tendsto.eventually (lt_mem_nhds hy.pos)] with n hn hyn hy'
    have hy₀ : 0 < y n := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hy'
    have hd := hn.2.1.orderDvd
    have h₁ := sum_windowHoles (T := L n) hyn hy₀ (by decide : 0 < (9 : ℕ)) hd
    have h₂ := sum_windowHoles (T := V n) hyn hy₀ (by decide : 0 < (9 : ℕ)) hd
    rw [hn.2.1.shortProjection] at h₁
    rw [hn.2.1.longProjection] at h₂
    have hdiv : ((y n / 9 : ℕ) : ℝ) = (y n : ℝ) / 9 :=
      (eq_div_iff (by norm_num)).mpr (by exact_mod_cast Nat.div_mul_cancel hd)
    have hcard : (A.card : ℝ) + B.card = 5 := by
      exact_mod_cast (show A.card + B.card = 5 by omega)
    have hJ : (J n : ℝ) = ((A.card : ℝ) + B.card) * (y n / 9 : ℕ) -
        (((rowResidues (S n) (y n) (L n)).card : ℝ) +
        ((rowResidues (S n) (y n) (V n)).card : ℝ)) := by
      simp only [J, Nat.cast_add, Nat.cast_sum, add_mul]
      linarith only [h₁, h₂]
    rw [hcard, hdiv] at hJ
    rw [hJ]
    ring
  have hholes : ∀ᶠ n in U, 9 ∣ y n ∧
      4 * (∑ c ∈ B, windowHoles (S n) (y n) 9 (V n) c) < y n / 9 := by
    have hh : 4 * (5 * (Y / 9) - (windowMass P Y u + windowMass P Y v)) < Y / 9 := by
      linarith [hy.pos]
    filter_upwards [(hlim.const_mul 4).eventually_lt (hy.tendsto.div_const 9) hh,
      hsat, hP.le_atTop (eventually_gt_atTop 0)] with n hn hs hn₀
    have hd := hs.2.1.orderDvd
    have hdiv : ((y n / 9 : ℕ) : ℝ) = (y n : ℝ) / 9 :=
      (eq_div_iff (by norm_num)).mpr (by exact_mod_cast Nat.div_mul_cancel hd)
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn₀
    have hh' : (4 : ℝ) * J n < (y n / 9 : ℕ) := by
      rw [hdiv]
      apply (div_lt_div_iff_of_pos_right hn').mp
      convert hn using 1 <;> ring
    have hh'' : 4 * J n < y n / 9 := by exact_mod_cast hh'
    exact ⟨hd, by dsimp [J] at hh''; omega⟩
  obtain ⟨hcost, htail⟩ := pair_tails_of_small_deficit hP hy (by decide : 0 < (9 : ℕ)) hV hholes
  have hC := htail p hp q hq
  have htarget := labelTail_add_labelCost hC.1 hC.2 (hcost t ht)
  rw [hpq, hwt] at htarget
  linarith [one_le_of_labelTail_target hP hb htarget, hy.pos]

end Erdos361.Row1
