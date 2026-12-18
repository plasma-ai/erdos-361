module

public import Erdos361.UpperBound.Anchors.A15.TripledWidths
import Erdos361.Exact.TenSideSmallStepCheck
import all Erdos361.UpperBound.Rows.Row3.StepSupports
import all Erdos361.UpperBound.Rows.Row3.StepDoubled
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

/-! # Strict profile bounds for the doubled pair at orders nine and seventeen

Normalize the target at order seventeen by a unit. At order nine
divisibility by three leaves two nonzero targets. Each support gives
a strict comparison after charging at most one pair of labels.
-/

@[expose] public section

open Filter
open scoped List Pointwise

namespace Erdos361.Row3

open Shared T6 A15
open Certificates.Row3Doubled (allowed capU cutU labelWidth minU strictRepairOK tailHit tailValid
  unitW widthTotal)

private theorem profile_lt_of_step_support {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a H : ℝ} {e u b : ℕ} [NeZero e] {E : Finset ℕ}
    (D : DenseMassData U S P a (67 / 220) e u E) (hP : StandingProfile U S P a)
    (hu : IsUnit (u : ZMod e)) (he₄ : 4 ≤ e) (he : e ≤ 23) (hE : E ⊆ Finset.Ioo 0 e)
    (hH : 0 ≤ H) (ha : 11 / 500 ≤ a) (hbudget : (261 / 500 : ℝ) ≤ 1 - H)
    (T : Finset (ZMod e)) (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e)
    (hmiss : (b : ZMod e) ∉ T + T) (htail : ∀ t ∈ T, ProfileTail U S (u : ZMod e) t H)
    (hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (b : ZMod e))
    (hcheck : ∀ L A : List ℕ, L <+ List.range e → tailValid e b L = true →
      A <+ allowed e b L →
      widthTotal e b L A < e * capU ∨ ∃ r s, strictRepairOK e b L A r s = true) :
    P (67 / 220) < 3 / 55 := by
  classical
  let L : List ℕ := (List.range e).filter fun t : ℕ => decide ((t : ZMod e) ∈ T)
  have hL {t : ℕ} (ht : t ∈ L) : (t : ZMod e) ∈ T := of_decide_eq_true (List.mem_filter.mp ht).2
  have hval (t : ZMod e) (ht : t ∈ T) : t.val ∈ L := by
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr t.val_lt,
      decide_eq_true (by simpa only [ZMod.natCast_zmod_val] using ht)⟩
  have hL₀ : 0 ∈ L := by simpa only [ZMod.val_zero] using hval 0 hT₀
  have hLnd : L.Nodup := List.nodup_range.filter _
  have hLset : L.toFinset = T.image ZMod.val := by
    ext r
    constructor
    · intro hr
      have hr' := List.mem_toFinset.mp hr
      have hlt := List.mem_range.mp (List.mem_filter.mp hr').1
      exact Finset.mem_image.mpr ⟨(r : ZMod e), hL hr', ZMod.val_natCast_of_lt hlt⟩
    · intro hr
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
      exact List.mem_toFinset.mpr (hval t ht)
  have hLcard : L.length = T.card := by
    rw [← List.toFinset_card_of_nodup hLnd, hLset,
      Finset.card_image_of_injective _ (ZMod.val_injective e)]
  have hLall : L.all (fun r => !tailHit e b L r) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    have hh : tailHit e b L r = false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      obtain ⟨t, ht, hmod⟩ := tailHit_iff.mp hh
      exact hmiss (Finset.mem_add.mpr ⟨(r : ZMod e), hL hr, (t : ZMod e), hL ht,
        cast_sum_hits hmod⟩)
    simp [hh]
  have hvalid : tailValid e b L = true := by
    simp [tailValid, hL₀, hLcard, hT, hLall]
  have hAllowed {r : ℕ} (hr : r ∈ E) : r ∈ allowed e b L := by
    have ht := Finset.mem_Ioo.mp (hE hr)
    have hh : tailHit e b L r = false := by
      apply Bool.eq_false_iff.mpr
      intro hh
      obtain ⟨t, htl, hmod⟩ := tailHit_iff.mp hh
      have hw : (∑ _ : Fin 1, (r : ZMod e)) + (t : ZMod e) = (b : ZMod e) := by
        simpa only [Fin.sum_univ_one] using (cast_sum_hits hmod :
          (r : ZMod e) + (t : ZMod e) = (b : ZMod e))
      have h := first_word_ge_of_tail D hP hu hH (htail _ (hL htl)) hb (fun _ : Fin 1 => r)
        (fun _ => hr) hw
      simp only [Fin.sum_univ_one] at h
      linarith only [h, hbudget, (D.height_mem r hr).2]
    exact List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨ht.1, by omega⟩, by simp [hh]⟩
  let A := (allowed e b L).filter fun r => decide (r ∈ E)
  have hA {r : ℕ} : r ∈ A ↔ r ∈ E := by
    exact List.mem_filter.trans
      ⟨fun h => of_decide_eq_true h.2, fun h => ⟨hAllowed h, decide_eq_true h⟩⟩
  have hAnd : A.Nodup := ((List.nodup_range' (step := 1)).filter _).filter _
  have hAset : A.toFinset = E := Finset.ext fun r => List.mem_toFinset.trans hA
  have hLf (t : ℕ) (ht : t ∈ L) := htail _ (hL ht)
  have hAf (z : ℕ) (hz : z ∈ A) := hA.mp hz
  have hwidth (r : ℕ) (hr : r ∈ E) : (unitW : ℝ) * D.mass r ≤ (labelWidth e b L A r : ℝ) :=
    mass_le_labelWidth D hP hu hH ha he₄ he hbudget hLf hb hAf hr
  have hzero : 0 ∉ E := fun h => (Nat.lt_irrefl 0) (Finset.mem_Ioo.mp (hE h)).1
  have hz : (unitW : ℝ) * D.mass 0 ≤ ((cutU - minU : ℕ) : ℝ) := by
    have hm := D.zero_mass.trans
      (sub_le_sub_left (le_min ha (by norm_num : (11 / 500 : ℝ) ≤ 67 / 220)) _)
    have hh := mul_le_mul_of_nonneg_left hm scale_pos.le
    norm_num [unitW, cutU, minU] at hh ⊢
    exact hh
  have htotal : (e : ℝ) * P (67 / 220) = D.mass 0 + ∑ r ∈ E, D.mass r := by
    rw [D.total, Finset.sum_insert hzero]
  have hfinish {x : ℝ} (hx : (unitW : ℝ) * ((e : ℝ) * P (67 / 220)) ≤ x)
      (hcap : x < ((e * capU : ℕ) : ℝ)) : P (67 / 220) < 3 / 55 := by
    have hp := hx.trans_lt hcap
    rw [Nat.cast_mul, capU_cast, mul_left_comm (e : ℝ) (unitW : ℝ)] at hp
    exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left hp scale_pos.le)
      (Nat.cast_nonneg _)
  rcases hcheck L A List.filter_sublist hvalid List.filter_sublist with hnum | ⟨r, s, hrep⟩
  · have hpacking := Finset.sum_le_sum (s := E) fun r hr => hwidth r hr
    have hsum := List.sum_toFinset (labelWidth e b L A) hAnd
    rw [hAset] at hsum
    rw [← Finset.mul_sum, ← Nat.cast_sum, hsum] at hpacking
    refine hfinish ?_ (Nat.cast_lt.mpr hnum)
    rw [htotal, mul_add, widthTotal, Nat.cast_add]
    exact add_le_add hz hpacking
  · unfold strictRepairOK at hrep
    by_cases hs : s = 0
    · simp only [hs, ite_true, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq,
        decide_eq_true_eq] at hrep
      obtain ⟨⟨⟨hrA, hhit⟩, hfloor⟩, hnum⟩ := hrep
      have hr : r ∈ E := hA.mp hrA
      have hcharge := charge_mass_le D hP hu hH ha he hbudget hLf hb hr hhit hfloor
      have hrest := filter_sum_le (g := fun x => (unitW : ℝ) * D.mass x) hAnd hAset
        (fun x => x != r) hwidth
      have hset : E.filter (fun x => ¬ (x != r) = true) = {r} := by
        ext x
        simp only [Finset.mem_filter, bne_iff_ne, ne_eq, not_not, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hr, h⟩⟩
      have hsplit := Finset.sum_filter_add_sum_filter_not E (fun x => (x != r) = true)
        (fun x => (unitW : ℝ) * D.mass x)
      rw [hset, Finset.sum_singleton] at hsplit
      refine hfinish ?_ (Nat.cast_lt.mpr hnum)
      rw [htotal, mul_add, Finset.mul_sum, ← hsplit, Nat.cast_add]
      linarith only [hcharge, hrest]
    · simp only [hs, ite_false, Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne, ne_eq,
        decide_eq_true_eq] at hrep
      obtain ⟨⟨⟨⟨hrA, hsA⟩, hrs⟩, hhit⟩, hnum⟩ := hrep
      have hr : r ∈ E := hA.mp hrA
      have hs' : s ∈ E := hA.mp hsA
      have hpair := pair_mass_le D hP hu hH hbudget hLf hb hr hs' hhit
      have hrest := filter_sum_le (g := fun x => (unitW : ℝ) * D.mass x) hAnd hAset
        (fun x => x != r && x != s) hwidth
      have hset : E.filter (fun x => ¬ (x != r && x != s) = true) = {r, s} := by
        ext x
        simp only [Finset.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, not_not,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨-, h⟩
          by_cases hx : x = r
          · exact Or.inl hx
          · exact Or.inr (h hx)
        · rintro (rfl | rfl)
          · exact ⟨hr, fun h => (h rfl).elim⟩
          · exact ⟨hs', fun _ => rfl⟩
      have hsplit := Finset.sum_filter_add_sum_filter_not E (fun x => (x != r && x != s) = true)
        (fun x => (unitW : ℝ) * D.mass x)
      rw [hset, Finset.sum_pair hrs] at hsplit
      refine hfinish ?_ (Nat.cast_lt.mpr hnum)
      rw [htotal, mul_add, Finset.mul_sum, ← hsplit, Nat.cast_add, Nat.cast_add]
      linarith only [hz, hpair, hrest]

/-- Neither exceptional order can attain the benchmark at the cutoff. -/
theorem profile_lt_of_support_order {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {e : ℕ} (he : e = 9 ∨ e = 17) (hP : StandingProfile U S P a)
    (ha : 11 / 500 ≤ a) (h60060 : ∀ᶠ n : ℕ in U, 60060 ∣ n) (T : Finset (ZMod e)) (b : ZMod e)
    (hT₀ : 0 ∈ T) (hT : 2 * T.card + 1 = e) (hmiss : b ∉ T + T)
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htail : ∀ r ∈ T, ProfileTail U S (1 : ZMod e) r (239 / 500)) : P (67 / 220) < 3 / 55 := by
  classical
  have hb₀ : b ≠ 0 := by
    intro hz
    exact hmiss (Finset.mem_add.mpr ⟨0, hT₀, 0, hT₀, by simp [hz]⟩)
  rcases he with rfl | rfl
  · obtain ⟨n, hcn, hbn⟩ := (h60060.and hb).exists
    have hn₃ := Nat.mod_eq_zero_of_dvd ((by decide : 3 ∣ 60060).trans hcn)
    have hres := congrArg ZMod.val hbn
    rw [ZMod.val_natCast] at hres
    have hbmod : b.val % 3 = 0 := by
      rw [← hres, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9), hn₃]
    have hbpos : 0 < b.val := Nat.pos_of_ne_zero fun h => hb₀ ((ZMod.val_eq_zero b).mp h)
    have hblt := b.val_lt
    have hbval := nine_targets hbmod hbpos hblt
    have hbcase : (9, b.val) = (9, 3) ∨ (9, b.val) = (9, 6) ∨ (9, b.val) = (17, 1) := by
      rcases hbval with h | h <;> simp [h]
    have h1 : IsUnit ((1 : ℕ) : ZMod 9) := by simp
    obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP (by norm_num : (0 : ℝ) ≤ 67 / 220) (by decide) h1
    have hmiss' : ((b.val : ℕ) : ZMod 9) ∉ T + T := by
      rwa [ZMod.natCast_zmod_val]
    have htail' : ∀ t ∈ T, ProfileTail U S ((1 : ℕ) : ZMod 9) t (239 / 500) := by
      simpa only [Nat.cast_one] using htail
    have hb' : ∀ᶠ n : ℕ in U, ((1 : ℕ) : ZMod 9) * (n : ZMod 9) = ((b.val : ℕ) : ZMod 9) := by
      simpa only [Nat.cast_one, one_mul, ZMod.natCast_zmod_val] using hb
    exact profile_lt_of_step_support (b := b.val) D hP h1 (by decide) (by decide) hE
      (by norm_num) ha (by norm_num) T hT₀ hT hmiss' htail' hb'
      fun _ _ hL hvalid hA =>
        Certificates.Row3Doubled.strict_support_cap hbcase hL hvalid hA
  · have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    have hbunit : IsUnit b := isUnit_iff_ne_zero.mpr hb₀
    let u : ℕ := (b⁻¹).val
    have huval : (u : ZMod 17) = b⁻¹ := ZMod.natCast_zmod_val _
    have hu : IsUnit (u : ZMod 17) := by rw [huval]; exact hbunit.inv
    have hub : (u : ZMod 17) * b = 1 := by rw [huval, ZMod.inv_mul_of_unit _ hbunit]
    let L := T.image (fun r => (u : ZMod 17) * r)
    have hL₀ : 0 ∈ L := Finset.mem_image.mpr ⟨0, hT₀, mul_zero _⟩
    have hL : 2 * L.card + 1 = 17 := by
      rw [show L.card = T.card from
        Finset.card_image_of_injective _ (fun _ _ h => hu.mul_left_cancel h), hT]
    have hmiss' : ((1 : ℕ) : ZMod 17) ∉ L + L := by
      intro ht
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.mem_add.mp ht
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
      apply hmiss
      refine Finset.mem_add.mpr ⟨r, hr, s, hs, hu.mul_left_cancel ?_⟩
      rw [mul_add, hub, hxy, Nat.cast_one]
    have htail' (r : ZMod 17) (hr : r ∈ L) : ProfileTail U S (u : ZMod 17) r (239 / 500) := by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
      intro ε hε
      filter_upwards [htail t ht ε hε] with n hn z hz hheight
      exact hn z (by simpa only [one_mul] using hu.mul_left_cancel hz) hheight
    have hb' : ∀ᶠ n : ℕ in U, (u : ZMod 17) * (n : ZMod 17) = ((1 : ℕ) : ZMod 17) :=
      hb.mono fun _ hn => by rw [hn, hub, Nat.cast_one]
    obtain ⟨E, hE, ⟨D⟩⟩ := exists_massData hP (by norm_num : (0 : ℝ) ≤ 67 / 220) (by decide) hu
    exact profile_lt_of_step_support (b := 1) D hP hu (by decide) (by decide) hE (by norm_num) ha
      (by norm_num) L hL₀ hL hmiss' htail' hb'
      fun _ _ hL hvalid hA =>
        Certificates.Row3Doubled.strict_support_cap (by simp) hL hvalid hA

end Erdos361.Row3
