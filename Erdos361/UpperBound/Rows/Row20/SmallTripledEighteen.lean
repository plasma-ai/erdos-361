module

public import Erdos361.UpperBound.Rows.Row20.SmallTripledTailBridge
public import Erdos361.UpperBound.Rows.Row20.SmallTripledRanks

import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.Certificates.T6TripledWidths.CoreCoverage
import Erdos361.Certificates.Dense.Sound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The saturated order-eighteen comparison at small scales -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row20

open A15 Shared T6 Erdos361.Certificates.T6TripledWidths

private noncomputable def orderEighteenHeight : ℝ := (1 + shortStart) / 3

private theorem core_search18 {C : Finset (ZMod 18)} {b : ℕ} (_hb : b < 18)
    (hcard : C.card = 6) (hzero : 0 ∈ C) (hmiss : (b : ZMod 18) ∉ C + C + C) :
    ∃ l ∈ searchLevel 18 b 5, C = ((0 :: l).toFinset.image (Nat.cast : ℕ → ZMod 18)) := by
  let F := C.image ZMod.val
  let l := (F.erase 0).sort (· ≤ ·)
  have hF₀ : (0 : ℕ) ∈ F := Finset.mem_image.mpr ⟨0, hzero, ZMod.val_zero⟩
  have hlist : (0 :: l).toFinset = F := by
    rw [List.toFinset_cons, Finset.sort_toFinset, Finset.insert_erase hF₀]
  have hcardF : F.card = 6 := (Finset.card_image_of_injective _ (ZMod.val_injective 18)).trans hcard
  have hlen : l.length = 5 := by
    rw [Finset.length_sort, Finset.card_erase_of_mem hF₀, hcardF]
  have hlabels (r : ℕ) (hr : r ∈ l) : 0 < r ∧ r < 18 := by
    obtain ⟨hne, hrF⟩ := Finset.mem_erase.mp ((Finset.mem_sort _).mp hr)
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hrF
    exact ⟨Nat.pos_of_ne_zero hne, w.val_lt⟩
  have hmem (r : ℕ) (hr : r ∈ 0 :: l) : (r : ZMod 18) ∈ C := by
    have hrF : r ∈ F := hlist ▸ List.mem_toFinset.mpr hr
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hrF
    simpa only [ZMod.natCast_zmod_val] using hw
  have hbad (x : ℕ) (hx : x ∈ 0 :: l) (y : ℕ) (hy : y ∈ 0 :: l) (z : ℕ) (hz : z ∈ 0 :: l) :
      (x + y + z) % 18 ≠ b := by
    intro h
    have hcast := congrArg (fun n : ℕ => (n : ZMod 18)) h
    simp only [ZMod.natCast_mod, Nat.cast_add] at hcast
    exact hmiss (Finset.mem_add.mpr ⟨(x : ZMod 18) + y,
      Finset.mem_add.mpr ⟨x, hmem x hx, y, hmem y hy, rfl⟩, z, hmem z hz, hcast⟩)
  have hlevel := Erdos361.Certificates.Dense.mem_levels (searchLevel 18 b) rfl (fun _ => rfl) l
    (Erdos361.Certificates.Dense.sort_pairwise _) hlabels hbad
  refine ⟨l, hlen ▸ hlevel, ?_⟩
  rw [hlist, Finset.image_image]
  have hid : (Nat.cast : ℕ → ZMod 18) ∘ ZMod.val = id := funext ZMod.natCast_zmod_val
  rw [hid, Finset.image_id]

private theorem order18_cores6 :
    (searchLevel 18 6 5).all (fun l => [[1,9,10,11,17], [4,5,9,13,17], [5,7,9,11,16]].contains l) = true := by
  decide +kernel

private theorem order18_cores12 :
    (searchLevel 18 12 5).all (fun l => [[1,7,8,9,17], [1,5,9,13,14], [2,7,9,11,13]].contains l) = true := by
  decide +kernel

private theorem order18_core_price {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {C : Finset (ZMod 18)} {b : ZMod 18} {w x y z : ℕ}
    (hP : StandingProfile U S P a) (hb : ∀ᶠ n : ℕ in U, (n : ZMod 18) = b)
    (h1 : ∀ r ∈ C, ProfileTail U S (1 : ZMod 18) r orderEighteenHeight)
    (h2 : ∀ r ∈ C + C, ProfileTail U S (1 : ZMod 18) r (2 * orderEighteenHeight))
    (hallowed : ∀ r : Fin 18, 0 < r.val → b - (r.val : ZMod 18) ∉ C + C →
      r.val ∈ ({w,x,y,z,9} : Finset ℕ))
    (hw : b - 2 * (w : ZMod 18) ∈ C + C) (hx : b - 2 * (x : ZMod 18) ∈ C + C)
    (hy : b - 3 * (y : ZMod 18) ∈ C) (hz : b - 3 * (z : ZMod 18) ∈ C)
    (hpair : b - (9 + (y : ZMod 18)) ∈ C + C)
    (hdis : [w,x,y,z,9,0].Nodup) :
    P anchor ≤ benchmark := by
  let H := orderEighteenHeight
  let f := (1 - 2 * H) / 2
  let g := (1 - H) / 3
  obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData (s := anchor) hP (by norm_num [anchor]) (by decide : 0 < 18)
    (by simp : IsUnit ((1 : ℕ) : ZMod 18))
  have hunit : IsUnit ((1 : ℕ) : ZMod 18) := by simp
  have hb' : ∀ᶠ n : ℕ in U, ((1 : ℕ) : ZMod 18) * (n : ZMod 18) = b := by simpa using hb
  have hH₀ : 0 ≤ H := by norm_num [H, orderEighteenHeight, shortStart]
  have hsub (r : ℕ) (hr : r ∈ E) : r ∈ ({w,x,y,z,9} : Finset ℕ) := by
    obtain ⟨hr₀, hr₁⟩ := Finset.mem_Ioo.mp (hE hr)
    refine hallowed ⟨r, hr₁⟩ hr₀ ?_
    intro ht
    have h := first_word_ge_of_tail D hP hunit (by positivity : 0 ≤ 2 * H) (h2 _ ht) hb'
      (fun _ : Fin 1 => r) (fun _ => hr) (by simp)
    simp only [Fin.sum_univ_one] at h
    have hi := (D.height_mem r hr).2
    norm_num [H, orderEighteenHeight, shortStart, anchor] at h hi
    linarith only [h, hi]
  have hrep2 (r : ℕ) (hr : r ∈ E) (ht : b - 2 * (r : ZMod 18) ∈ C + C) : D.mass r ≤ anchor - f := by
    have h := word_width_le_of_tail D hP hunit (by positivity : 0 ≤ 2 * H) (h2 _ ht) hb'
      (fun _ : Fin 2 => r) (fun _ => hr) (by simp [two_mul])
    simp only [Fin.sum_univ_two, Nat.cast_ofNat] at h
    dsimp only [f]
    linarith only [h]
  have hrep3 (r : ℕ) (hr : r ∈ E) (ht : b - 3 * (r : ZMod 18) ∈ C) : D.mass r ≤ anchor - g := by
    have h := word_width_le_of_tail D hP hunit hH₀ (h1 _ ht) hb'
      (fun _ : Fin 3 => r) (fun _ => hr) (by simp)
    simp only [Fin.sum_univ_three, Nat.cast_ofNat] at h
    dsimp only [g]
    linarith only [h]
  let m (r : ℕ) : ℝ := if r ∈ insert 0 E then D.mass r else 0
  have hfill (r : ℕ) (h₀ : r ≠ 0) (B : ℝ) (hB : 0 ≤ B)
      (h : r ∈ E → D.mass r ≤ B) : m r ≤ B := by
    by_cases hr : r ∈ E
    · simpa only [m, Finset.mem_insert_of_mem hr, ite_eq_left] using h hr
    · have hn : r ∉ insert 0 E := by simp [h₀, hr]
      rw [show m r = 0 from ite_eq_right hn]
      exact hB
  have hfg : 0 ≤ anchor - f ∧ 0 ≤ anchor - g := by
    norm_num [anchor, f, g, H, orderEighteenHeight, shortStart]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true] at hdis
  have hw' := hfill w (by tauto) (anchor-f) hfg.1 (fun hr => hrep2 w hr hw)
  have hx' := hfill x (by tauto) (anchor-f) hfg.1 (fun hr => hrep2 x hr hx)
  have hy' := hfill y (by tauto) (anchor-g) hfg.2 (fun hr => hrep3 y hr hy)
  have hz' := hfill z (by tauto) (anchor-g) hfg.2 (fun hr => hrep3 z hr hz)
  have h9' := hfill 9 (by decide) anchor (by norm_num [anchor]) (fun hr =>
    (D.packing 9 hr).trans (sub_le_self _ (D.height_mem 9 hr).1))
  have h0' : m 0 ≤ anchor := by
    have ha₀ : 0 ≤ a := le_of_tendsto_of_tendsto tendsto_const_nhds hP.scale
      (.of_forall fun _ => by positivity)
    have hi := D.zero_mass.trans (sub_le_self _ (le_min ha₀ (by norm_num [anchor])))
    simpa [m] using hi
  have hcover : insert 0 E ⊆ ({w,x,y,z,9,0} : Finset ℕ) := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · simp
    · have := hsub r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      tauto
  have htotal : (18 : ℝ) * P anchor = m w + m x + m y + m z + m 9 + m 0 := by
    have hD := D.total
    norm_num only [Nat.cast_ofNat] at hD
    rw [hD]
    have hm : ∑ r ∈ insert 0 E, D.mass r = ∑ r ∈ ({w,x,y,z,9,0} : Finset ℕ), m r := calc
      _ = ∑ r ∈ insert 0 E, m r := Finset.sum_congr rfl fun r hr => (ite_eq_left hr).symm
      _ = _ := Finset.sum_subset hcover fun r _ hr => ite_eq_right hr
    rw [hm]
    simp [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      show w ≠ x by tauto, show w ≠ y by tauto, show w ≠ z by tauto, show w ≠ 9 by tauto,
      show w ≠ 0 by tauto, show x ≠ y by tauto, show x ≠ z by tauto, show x ≠ 9 by tauto,
      show x ≠ 0 by tauto, show y ≠ z by tauto, show y ≠ 9 by tauto, show y ≠ 0 by tauto,
      show z ≠ 9 by tauto, show z ≠ 0 by tauto]
    ring
  by_cases h9 : 9 ∈ E
  · by_cases hyE : y ∈ E
    · have hh := word_width_le_of_tail D hP hunit (by positivity : 0 ≤ 2 * H) (h2 _ hpair) hb'
        (![9,y] : Fin 2 → ℕ) (fun i => by fin_cases i <;> assumption) (by simp [Fin.sum_univ_two])
      have hcap : m 9 + m y ≤ 2 * anchor - 1 + 2 * H := by
        simpa [m, h9, hyE, Fin.sum_univ_two] using hh
      norm_num [anchor, f, g, H, orderEighteenHeight, shortStart, benchmark] at htotal hcap hw' hx' hz' h0' ⊢
      linarith only [htotal, hcap, hw', hx', hz', h0']
    · have hm : m y = 0 := by simp [m, show y ≠ 0 by tauto, hyE]
      norm_num [anchor, f, g, H, orderEighteenHeight, shortStart, benchmark] at htotal hw' hx' hz' h0' h9' ⊢
      linarith only [htotal, hm, hw', hx', hz', h0', h9']
  · have hm : m 9 = 0 := by simp [m, h9]
    norm_num [anchor, f, g, H, orderEighteenHeight, shortStart, benchmark] at htotal hw' hx' hy' hz' h0' ⊢
    linarith only [htotal, hm, hw', hx', hy', hz', h0']

private theorem profile_le_of_eighteen_core {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {C : Finset (ZMod 18)} {b : ZMod 18}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod 18) = b)
    (hcard : C.card = 6) (hzero : 0 ∈ C) (hmiss : b ∉ C + C + C)
    (h1 : ∀ r ∈ C, ProfileTail U S (1 : ZMod 18) r orderEighteenHeight)
    (h2 : ∀ r ∈ C + C, ProfileTail U S (1 : ZMod 18) r (2 * orderEighteenHeight)) :
    P anchor ≤ benchmark := by
  have hb₀ : b ≠ 0 := by
    intro h
    subst b
    have hz : (0 : ZMod 18) ∈ C + C := Finset.mem_add.mpr ⟨0, hzero, 0, hzero, by simp⟩
    exact hmiss (Finset.mem_add.mpr ⟨0, hz, 0, hzero, by simp⟩)
  obtain ⟨n, hn, hn'⟩ := (hclass.and hb).exists
  have h6 : 6 ∣ n := (by decide : 6 ∣ 420).trans hn
  have hv : b.val = n % 18 := by rw [← hn', ZMod.val_natCast]
  have hbn : b.val ≠ 0 := fun h => hb₀ (by simpa [h] using (ZMod.natCast_zmod_val b).symm)
  have hb' : b = 6 ∨ b = 12 := by
    have ht : b.val = 6 ∨ b.val = 12 := by omega
    rcases ht with h | h
    · exact Or.inl (by simpa [h] using (ZMod.natCast_zmod_val b).symm)
    · exact Or.inr (by simpa [h] using (ZMod.natCast_zmod_val b).symm)
  rcases hb' with rfl | rfl
  · obtain ⟨L, hL, rfl⟩ := core_search18 (b := 6) (by decide) hcard hzero hmiss
    have h := List.all_eq_true.mp order18_cores6 L hL
    simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact order18_core_price (w := 1) (x := 10) (y := 11) (z := 17) hP hb h1 h2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact order18_core_price (w := 4) (x := 13) (y := 5) (z := 17) hP hb h1 h2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact order18_core_price (w := 7) (x := 16) (y := 5) (z := 11) hP hb h1 h2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · obtain ⟨L, hL, rfl⟩ := core_search18 (b := 12) (by decide) hcard hzero hmiss
    have h := List.all_eq_true.mp order18_cores12 L hL
    simp only [List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact order18_core_price (w := 17) (x := 8) (y := 7) (z := 1) hP hb h1 h2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact order18_core_price (w := 14) (x := 5) (y := 13) (z := 1) hP hb h1 h2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact order18_core_price (w := 11) (x := 2) (y := 13) (z := 7) hP hb h1 h2
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Order eighteen is bounded by the smaller of the two small-minimum rates
throughout their common scale range, including zero limiting minimum. -/
theorem finiteSmallTripledEighteen {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : a ≤ shortStart) (hex : benchmark < P anchor) :
    ∀ᶠ n : ℕ in U, ∀ T V : ℕ, 3 * (T + V) + 1 ≤ n + leastPositive (S n) →
      ActualTripledQuotient (S n) n (leastPositive (S n)) 18 T V →
      let X := (rowResidues (S n) (leastPositive (S n)) T).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 18)
      let Y := (rowResidues (S n) (leastPositive (S n)) V).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod 18)
      (X + Y).card = 6 → X.card + Y.card = 7 →
      ((rowResidues (S n) (leastPositive (S n)) T).card : ℝ) +
        (rowResidues (S n) (leastPositive (S n)) V).card ≤ (3 / 8 : ℝ) * leastPositive (S n) := by
  classical
  let x (n : ℕ) := leastPositive (S n)
  let X' (n T : ℕ) := (rowResidues (S n) (x n) T).image (ZMod.cast : ZMod (x n) → ZMod 18)
  let good (n T V : ℕ) : Prop :=
    3 * (T + V) + 1 ≤ n + x n ∧ ActualTripledQuotient (S n) n (x n) 18 T V ∧
    (X' n T + X' n V).card = 6 ∧ (X' n T).card + (X' n V).card = 7 ∧
    (3 / 8 : ℝ) * x n < ((rowResidues (S n) (x n) T).card : ℝ) + (rowResidues (S n) (x n) V).card
  by_contra hnot
  have hbad : ∀ᶠ n : ℕ in U, ∃ T V, good n T V := by
    filter_upwards [Ultrafilter.eventually_not.mpr hnot] with n hn
    change ¬ (∀ T V, _ → _ → _ → _ → _) at hn
    push Not at hn
    simpa only [good, X', x, not_le] using hn
  let T (n : ℕ) := if h : ∃ T V, good n T V then h.choose else 0
  have hT : ∀ᶠ n : ℕ in U, ∃ V, good n (T n) V := by
    filter_upwards [hbad] with n hn
    rw [show T n = hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  let V (n : ℕ) := if h : ∃ V, good n (T n) V then h.choose else 0
  have hgood : ∀ᶠ n : ℕ in U, good n (T n) (V n) := by
    filter_upwards [hT] with n hn
    rw [show V n = hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  obtain ⟨b, X, Y, hX, hY, hmiss, -, hlabels⟩ :=
    exists_fixed_tripled_labels (hgood.mono fun _ hh => hh.2.1)
  obtain ⟨n, hn, -, -, hXn, hYn⟩ := (hgood.and hlabels).exists
  have hc := hn.2.2.1
  have hr := hn.2.2.2.1
  change (X' n (T n) + X' n (V n)).card = 6 at hc
  change (X' n (T n)).card + (X' n (V n)).card = 7 at hr
  change X' n (T n) = X at hXn
  change X' n (V n) = Y at hYn
  rw [hXn, hYn] at hc hr
  have hQ : ∀ᶠ n : ℕ in U, x n ∈ S n ∧ 0 < x n ∧ 18 ∣ x n ∧
      X' n (T n) = X ∧ X' n (V n) = Y :=
    (hclass.and hlabels).mono fun _ hh =>
      ⟨Row2.leastPositive_mem hh.1.2, hh.1.2, hh.2.1, hh.2.2.2⟩
  have htail {k : ℕ} (hk : 0 < k) {r : ZMod 18} (hr' : r ∈ sumFinset (fun _ : Fin k => X + Y)) :
      ProfileTail U S (1 : ZMod 18) r (k * orderEighteenHeight) :=
    repeated_core_profile_tails_of_finite_excess (by decide) hP.le_atTop hP.scale
      (by dsimp [orderEighteenHeight]; linarith only [ha]) hQ (hgood.mono fun _ hh => hh.1)
      (by have hr' : (X.card : ℝ) + Y.card = 7 := by exact_mod_cast hr
          norm_num
          linarith only [hr'])
      (hgood.mono fun _ hh => hh.2.2.2.2) hk hr'
  have hz : (0 : ZMod 18) ∈ X + Y := Finset.mem_add.mpr ⟨0, hX, 0, hY, zero_add _⟩
  apply hex.not_ge (profile_le_of_eighteen_core hP (hclass.mono fun _ hh => hh.1)
    (hlabels.mono fun _ hh => hh.2.1) hc hz hmiss ?_ ?_)
  · intro r hr'
    have hm : r ∈ sumFinset (fun _ : Fin 1 => X + Y) := by
      change r ∈ (0 : Finset (ZMod 18)) + (X + Y)
      simpa only [zero_add] using hr'
    simpa only [Nat.cast_one, one_mul] using htail (by decide) hm
  · intro r hr'
    have hm : r ∈ sumFinset (fun _ : Fin 2 => X + Y) := by
      change r ∈ (0 : Finset (ZMod 18)) + (X + Y) + (X + Y)
      simpa only [zero_add] using hr'
    simpa only [Nat.cast_ofNat] using htail (by decide) hm

end Erdos361.Row20
