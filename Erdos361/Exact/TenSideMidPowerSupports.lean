module

public import Erdos361.UpperBound.Rows.Row3.Supports
import Erdos361.Certificates.Row3Caps.Cover
import Erdos361.Certificates.Row3Supports.Cover
import Erdos361.UpperBound.Anchors.A1.SixTails
import Erdos361.UpperBound.Anchors.A15.TripledWidths
import Erdos361.UpperBound.Rows.Row3.SupportTails
import Erdos361.UpperBound.Rows.T6.ProfileMass
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Support cases at the order-ten switch

At a minimum scale strictly above `1/25`, the zero class has spare
capacity in the support certificate. Increasing its mass preserves every
constraint on the nonzero labels and makes the total bound strict.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal

open Row3 Shared A1 T6
open Certificates.Row3Caps (delta beta supports val_delta val_beta9)
open Certificates.Row3Supports (Level LevelHolds fill Facts valid valid_sound support_mass_le)

/-- The certified support cases are incompatible with equality. -/
theorem ten_mid_support_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y T : ℕ → ℕ} {a Y : ℝ} {h e : ℕ} {b w : ZMod e} {B : Finset (ZMod e)}
    (hP : StandingProfile U S P a) (ha : 1 / 25 < a) (hY : 1 / 25 ≤ Y)
    (h60060 : ∀ᶠ n in U, 60060 ∣ n) (hm : P (67 / 220) = 3 / 55) (hh₀ : 6 ≤ h)
    (hh₁ : h ≤ 9) (he : 0 < e) (hsupp : (e, B.card) ∈ supports h)
    (hne : (h, e, B.card) ≠ (9, 8, 1)) (hβ : (e : ℝ) * (beta h).val < B.card)
    (h0B : (0 : ZMod e) ∈ B) (hwB : w ∈ B) (hbB : b ∉ h • B)
    (hgrow : ∀ k ≤ h, 1 ≤ k → k * B.card ≤ (k • B).card + (k - 1))
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 ((1 + Y) / h)))
    (hz : Tendsto (fun n => ((rowResidues (S n) (y n) (T n)).card : ℝ) / n) U
      (𝓝 (windowMass P Y ((1 + Y) / h))))
    (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 Y))
    (hviol : ((beta h).val : ℝ) * Y < windowMass P Y ((1 + Y) / h))
    (hfix : ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ 0 < y n ∧ y n ∈ S n ∧ e ∣ y n ∧
      (rowResidues (S n) (y n) (T n)).image (ZMod.cast : ZMod (y n) → ZMod e) = B ∧
      ∀ r ∈ B, windowHoles (S n) (y n) e (T n) r ≤ windowHoles (S n) (y n) e (T n) w) :
    False := by
  have : NeZero e := ⟨he.ne'⟩
  have hl := hP.le_atTop
  have hh : 1 ≤ h := by omega
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hfix5 := hfix.mono fun _ h => h.2
  -- The target is a nonzero multiple of `gcd(60060, e)`.
  have hb0 : b ≠ 0 := by
    rintro rfl
    have : h • (0 : ZMod e) ∈ h • B := Finset.nsmul_mem_nsmul h0B
    rw [nsmul_zero] at this
    exact hbB this
  have hdiv : Nat.gcd 60060 e ∣ b.val := by
    obtain ⟨n, hn6, hbn⟩ := (h60060.and (hfix.mono fun _ h => h.1)).exists
    rw [← hbn, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)).mpr ((Nat.gcd_dvd_left _ _).trans hn6)
  obtain ⟨u, hu, hmass⟩ := support_mass_le hh₀ hh₁ hsupp hne hb0 hdiv
  obtain ⟨E, hE, ⟨D⟩⟩ := T6.exists_massData (s := 67 / 220) hP (by norm_num) he hu
  -- Multiplication by `u` normalizes the labels.
  let f := AddMonoidHom.mulLeft (u : ZMod e)
  have hf : Function.Injective f := fun _ _ h => hu.mul_left_cancel h
  have hb : ∀ᶠ n : ℕ in U, (u : ZMod e) * (n : ZMod e) = (u : ZMod e) * b :=
    hfix.mono fun _ h => by rw [h.1]
  have h0E : 0 ∉ E := fun h => lt_irrefl 0 (Finset.mem_Ioo.mp (hE h)).1
  let m (r : ℕ) := if r = 0 then (67 / 220 - 1 / 25 : ℝ) else D.mass r
  have hmE (r : ℕ) (hr : r ∈ E) : m r = D.mass r := by
    have hr₀ : r ≠ 0 := fun h => h0E (h ▸ hr)
    simp [m, hr₀]
  have hF : Facts h e B.card (B.image f) ((u : ZMod e) * b) (f w) E D.height m := by
    refine ⟨fun r hr => ha.le.trans (A15.first_height_ge_minimum D hP hr), fun r hr hrB => ?_,
      fun lv hlv r hr q hq hmem => ?_, fun r hr => (hmE r hr).trans_le (D.packing r hr), fun r hr k hk hkr => ?_, ?_⟩
    · -- Labels outside `B` first appear above the window.
      have hwin : (1 + Y) / h ≤ D.height r := by
        refine le_of_tendsto_of_tendsto hT (D.first_limit r hr) ?_
        filter_upwards [D.first_mem_min r hr, hfix] with n hn hfn
        obtain ⟨⟨-, -⟩, hxS, hxl⟩ := mem_labelMembers.mp hn.1
        obtain ⟨-, -, -, hdvd, hBn, -⟩ := hfn
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
        by_contra hlt
        apply hrB
        have hxB : ((D.first r n : ℕ) : ZMod e) ∈ B := by
          rw [← hBn]
          exact Finset.mem_image.mpr ⟨_, natCast_mem_rowResidues hxS
            (by exact_mod_cast (not_le.mp hlt).le), ZMod.cast_natCast hdvd _⟩
        refine Finset.mem_image.mpr ⟨_, hxB, ?_⟩
        show (u : ZMod e) * _ = _
        rw [hxl, ← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]
      exact (div_le_div_of_nonneg_right (by linarith) hh'.le).trans hwin
    · -- A valid level floors `q` copies of the label.
      have hH := Certificates.NQ.val_nonneg (Certificates.Row3Supports.height h e B.card lv)
      have htail : A15.ProfileTail U S (u : ZMod e) ((u : ZMod e) * b - q • (r : ZMod e))
          (Certificates.Row3Supports.height h e B.card lv).val := by
        intro ε hε
        filter_upwards [level_tail hl he hY hh hβ hviol hwB hT hz hy hfix5 hlv hε] with n hn x hx
          hxH
        refine hn x ?_ hxH
        rw [← hx, fill_image hf] at hmem
        obtain ⟨v, hv, hvx⟩ := Finset.mem_image.mp hmem
        exact hf hvx ▸ hv
      have hword := A15.first_word_ge_of_tail D hP hu (by exact_mod_cast hH) htail hb
        (fun _ : Fin q => r) (fun _ => hr) (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, add_sub_cancel])
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hword
      linarith
    · rw [hmE r hr]
      exact A15.width_le_symmetric D hP (by norm_num) he hk hu hb hr le_rfl
        (by rw [← nsmul_eq_mul]; exact hkr)
    · exact le_refl _
  have hsum := hmass (Finset.mem_image.mpr ⟨0, h0B, map_zero f⟩)
    (Finset.card_image_of_injective _ hf) (Finset.mem_image_of_mem f hwB)
    (by
      rw [← Finset.image_nsmul]
      intro hm
      obtain ⟨v, hv, hvb⟩ := Finset.mem_image.mp hm
      exact hbB (hf hvb ▸ hv))
    (by
      rw [← Finset.image_nsmul, Finset.card_image_of_injective _ hf]
      have := hgrow 2 (by omega) (by norm_num)
      omega)
    hE hF
  have htotal := D.total
  rw [Finset.sum_insert h0E, Finset.sum_congr rfl hmE] at hsum
  rw [Finset.sum_insert h0E, hm] at htotal
  have hmin : (1 : ℝ) / 25 < min a (67 / 220) := lt_min ha (by norm_num)
  have hm₀ : m 0 = 67 / 220 - 1 / 25 := rfl
  linarith only [htotal, hsum, hm₀, D.zero_mass, hmin]

/-- **The case `9-(8,1)`** (`B = {0}`). The target is `4`, and `2B = {0}` is filled from
`H = 2((1 + 1/25)/9 - 1/25 + δ/25) = 886/5625` (`δ = 2/25`). So `q` copies of a label `r` with
`q r ≡ 4` start at `(1 - H)/q`: the even labels exceed `c = 67/220`, and the odd labels have
symmetric width `c - 1/4`. The words `1 + 3` and `5 + 7` hit `4`, and `2c < 1 - H`, so each pair
holds one occupied label at most: `8 P(c) ≤ (c - 1/25) + 2(c - 1/4) < 24/55`. -/
theorem ten_mid_nine_eight_false {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {y T : ℕ → ℕ} {a Y : ℝ} {b w : ZMod 8} {B : Finset (ZMod 8)}
    (hP : StandingProfile U S P a) (ha : 1 / 25 ≤ a) (hY : 1 / 25 ≤ Y)
    (h60060 : ∀ᶠ n in U, 60060 ∣ n) (hm : P (67 / 220) = 3 / 55) (hcard : B.card = 1)
    (hβ : (8 : ℝ) * (beta 9).val < B.card) (h0B : (0 : ZMod 8) ∈ B) (hwB : w ∈ B)
    (hbB : b ∉ 9 • B)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 ((1 + Y) / (9 : ℕ))))
    (hz : Tendsto (fun n => ((rowResidues (S n) (y n) (T n)).card : ℝ) / n) U
      (𝓝 (windowMass P Y ((1 + Y) / (9 : ℕ)))))
    (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 Y))
    (hviol : ((beta 9).val : ℝ) * Y < windowMass P Y ((1 + Y) / (9 : ℕ)))
    (hfix : ∀ᶠ n : ℕ in U, (n : ZMod 8) = b ∧ 0 < y n ∧ y n ∈ S n ∧ 8 ∣ y n ∧
      (rowResidues (S n) (y n) (T n)).image (ZMod.cast : ZMod (y n) → ZMod 8) = B ∧
      ∀ r ∈ B, windowHoles (S n) (y n) 8 (T n) r ≤ windowHoles (S n) (y n) 8 (T n) w) :
    False := by
  have hl := hP.le_atTop
  have hfix5 := hfix.mono fun _ h => h.2
  -- The target is `4`.
  have hb4 : b = 4 := by
    have hb0 : b ≠ 0 := by
      rintro rfl
      have : 9 • (0 : ZMod 8) ∈ 9 • B := Finset.nsmul_mem_nsmul h0B
      rw [nsmul_zero] at this
      exact hbB this
    have hdiv : 4 ∣ b.val := by
      obtain ⟨n, hn6, hbn⟩ := (h60060.and (hfix.mono fun _ h => h.1)).exists
      rw [← hbn, ZMod.val_natCast]
      exact (Nat.dvd_mod_iff (by norm_num)).mpr ((by norm_num : 4 ∣ 60060).trans hn6)
    have key : ∀ b : ZMod 8, b ≠ 0 → 4 ∣ b.val → b = 4 := by decide
    exact key b hb0 hdiv
  -- Label `0` is filled from `H = 886/5625`.
  have hv : LevelHolds 9 8 1 ⟨0, 2, 1⟩ := valid_sound (by decide)
  have hlv : LevelHolds 9 8 B.card ⟨0, 2, 1⟩ := by
    rw [hcard]
    exact hv
  have hH : (Certificates.Row3Supports.height 9 8 B.card ⟨0, 2, 1⟩).val = 886 / 5625 := by
    obtain ⟨-, -, -, -, h⟩ := hv
    dsimp only at h
    rw [hcard, h, val_delta, val_beta9]
    norm_num
  obtain ⟨E, hE, ⟨D⟩⟩ := T6.exists_massData (s := 67 / 220) (d := 8) (u := 1) hP (by norm_num)
    (by norm_num) (by rw [Nat.cast_one]; exact isUnit_one)
  have hb : ∀ᶠ n : ℕ in U, ((1 : ℕ) : ZMod 8) * (n : ZMod 8) = 4 :=
    hfix.mono fun _ h => by rw [Nat.cast_one, one_mul, h.1, hb4]
  have htail : A15.ProfileTail U S ((1 : ℕ) : ZMod 8) 0 (886 / 5625) := by
    intro ε hε
    filter_upwards [level_tail hl (by norm_num) hY (by norm_num) hβ hviol hwB hT hz hy hfix5 hlv
      hε] with n hn x hx hxH
    refine hn x ?_ (by rw [hH]; push_cast; exact hxH)
    rw [Nat.cast_one, one_mul] at hx
    have h00 : 2 • (0 : ZMod 8) ∈ 2 • B := Finset.nsmul_mem_nsmul h0B
    rw [nsmul_zero, ← hx] at h00
    exact h00
  have hfloor {k q : ℕ} (hk : k ∈ E) (hq : (4 : ZMod 8) - q • (k : ZMod 8) = 0) :
      1 - 886 / 5625 ≤ q * D.height k := by
    have hword := A15.first_word_ge_of_tail D hP (by rw [Nat.cast_one]; exact isUnit_one)
      (by norm_num) htail hb (fun _ : Fin q => k) (fun _ => hk) (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← hq, add_sub_cancel])
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hword
  have hpair {k₁ k₂ : ℕ} (h₁ : k₁ ∈ E) (h₂ : k₂ ∈ E) (hk : (k₁ : ZMod 8) + k₂ = 4) : False := by
    have hword := A15.first_word_ge_of_tail D hP (by rw [Nat.cast_one]; exact isUnit_one)
      (by norm_num) htail hb ![k₁, k₂] (fun i => by fin_cases i <;> assumption) (by
        rw [Fin.sum_univ_two, add_zero]
        exact hk)
    rw [Fin.sum_univ_two] at hword
    have := (D.height_mem k₁ h₁).2
    have := (D.height_mem k₂ h₂).2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hword
    linarith
  -- The occupied labels are odd, each of width at most `c - 1/4`, one in each pair.
  have hodd : ∀ k ∈ E, (k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7) ∧ D.mass k ≤ 67 / 220 - 1 / 4 := by
    intro k hk
    obtain ⟨hk0, hk8⟩ := Finset.mem_Ioo.mp (hE hk)
    have hc := (D.height_mem k hk).2
    have hodd {k : ℕ} (hk : k ∈ E) (hq : (4 : ZMod 8) - 4 • (k : ZMod 8) = 0)
        (hhit : ((4 : ℕ) : ZMod 8) * (k : ZMod 8) = 4) : D.mass k ≤ 67 / 220 - 1 / 4 := by
      have h₁ := hfloor hk hq
      have h₂ := A15.width_le_symmetric (h := 4) D hP (by norm_num) (by norm_num) (by norm_num)
        (by rw [Nat.cast_one]; exact isUnit_one) hb hk le_rfl hhit
      push_cast at h₁ h₂
      exact h₂.trans (max_le (le_refl _) (by linarith))
    interval_cases k
    · exact ⟨Or.inl rfl, hodd hk (by decide) (by decide)⟩
    · have := hfloor (q := 2) hk (by decide)
      push_cast at this
      linarith
    · exact ⟨Or.inr (Or.inl rfl), hodd hk (by decide) (by decide)⟩
    · have := hfloor (q := 1) hk (by decide)
      push_cast at this
      linarith
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hodd hk (by decide) (by decide)⟩
    · have := hfloor (q := 2) hk (by decide)
      push_cast at this
      linarith
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hodd hk (by decide) (by decide)⟩
  have hcardE : E.card ≤ 2 := by
    have := Finset.card_le_card_of_injOn (t := Finset.range 2) (fun k => k / 4)
      (fun k hk => by
        have := (hodd k hk).1
        simp only [Finset.coe_range, Set.mem_Iio]
        omega)
      (fun k₁ h₁ k₂ h₂ heq => by
        have o₁ := (hodd k₁ h₁).1
        have o₂ := (hodd k₂ h₂).1
        simp only at heq
        by_contra hne
        have : (k₁ = 1 ∧ k₂ = 3) ∨ (k₁ = 3 ∧ k₂ = 1) ∨ (k₁ = 5 ∧ k₂ = 7) ∨
            (k₁ = 7 ∧ k₂ = 5) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hpair h₁ h₂ (by decide)
        · exact hpair h₂ h₁ (by decide)
        · exact hpair h₁ h₂ (by decide)
        · exact hpair h₂ h₁ (by decide))
    rwa [Finset.card_range] at this
  have hsumE : ∑ k ∈ E, D.mass k ≤ 2 * (67 / 220 - 1 / 4) := by
    have h₁ := Finset.sum_le_card_nsmul E D.mass (67 / 220 - 1 / 4) fun k hk => (hodd k hk).2
    rw [nsmul_eq_mul] at h₁
    have h₂ : (E.card : ℝ) ≤ 2 := by exact_mod_cast hcardE
    nlinarith
  have h0E : 0 ∉ E := fun h => lt_irrefl 0 (Finset.mem_Ioo.mp (hE h)).1
  have htotal := D.total
  rw [Finset.sum_insert h0E] at htotal
  have := D.zero_mass
  have hmin : (1 : ℝ) / 25 ≤ min a (67 / 220) := le_min ha (by norm_num)
  push_cast at htotal
  linarith

end Erdos361.Reciprocal
