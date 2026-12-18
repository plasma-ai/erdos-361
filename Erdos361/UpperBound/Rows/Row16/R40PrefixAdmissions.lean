module

public import Erdos361.Certificates.Row16R40Envelope.PrefixData
public import Erdos361.UpperBound.Rows.Row16.R40Prefix
import Erdos361.UpperBound.Rows.Row16.R40PrefixSmall
import Erdos361.UpperBound.Rows.Row16.R40EnvelopeArithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The geometric bounds on every admitted R40 retained prefix -/

@[expose] public section

open Filter

namespace Erdos361.Row16

open Certificates (NQ)
open Certificates.Row16R40Envelope

private theorem real_lt {p q : NQ} (h : p.lt q = true) :
    (p.val : ℝ) < (q.val : ℝ) := by exact_mod_cast (NQ.lt_iff _ _).mp h

private theorem real_le {p q : NQ} (h : p.le q = true) :
    (p.val : ℝ) ≤ (q.val : ℝ) := by exact_mod_cast (NQ.le_iff _ _).mp h

/-- Each positive retained-prefix record selected by the R40 trim really bounds
that prefix on the assumed profile excess sequence. -/
theorem r40_prefix_le_of_record {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} {u p z : NQ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (hs₀ : 31 / 120 ≤ s) (hsu : s ≤ (u.val : ℝ))
    (hexcess : (2 * s - 1 / 6) / 7 < P s) (hrecord : (u, p, z) ∈ prefixRecords) :
    P (p.val : ℝ) ≤ (z.val : ℝ) := by
  classical
  by_contra! hex
  have hOK := List.all_eq_true.mp prefix_records_ok (u, p, z) hrecord
  change prefixOK u p z = true at hOK
  simp only [prefixOK, Bool.and_eq_true] at hOK
  obtain ⟨⟨⟨hzOK, hlimOK⟩, hEnvOK⟩, hOrders⟩ := hOK
  have hz : 0 < (z.val : ℝ) := by simpa only [NQ.val_ofNat, Nat.cast_zero, Rat.cast_zero] using real_lt hzOK
  have hlim : (p.val : ℝ) < 21 * (z.val : ℝ) := by
    simpa [NQ.val_nsmul] using real_lt hlimOK
  have henv : prefixConductorEnvelope (p.val : ℝ) (z.val : ℝ) < 1 := by
    have h := real_lt hEnvOK
    simp only [NQ.val_add, NQ.val_tsub, NQ.val_div, NQ.val_mul, NQ.val_divNat, NQ.val_ofNat,
      Rat.cast_add, Rat.cast_max, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_zero,
      Nat.cast_ofNat, Nat.cast_one] at h
    unfold prefixConductorEnvelope
    rw [pow_two]
    linarith only [h, le_max_left ((p.val : ℝ) * p.val / z.val - p.val) 0]
  have hp : 0 ≤ (p.val : ℝ) := by exact_mod_cast NQ.val_nonneg p
  have hs : 0 ≤ s := by linarith only [hs₀]
  have hu : 0 ≤ (u.val : ℝ) := hs.trans hsu
  obtain ⟨d, k, hd₀, hk, hdno, hpack, htail⟩ := r40_densePrefix_tail hP h60 hp hz henv hex
  have hdpos : 0 < d := by omega
  have hdk : d * k < 21 := by
    have hh := lt_of_mul_lt_mul_right (hpack.trans hlim) hz.le
    exact_mod_cast hh
  have hd₁ : d ≤ 20 := by
    have h := Nat.le_mul_of_pos_right d hk
    omega
  have hk₁ : k ≤ 2 := by
    by_contra! h
    have hh := Nat.mul_le_mul hd₀ h
    omega
  have hdMem : d ∈ (List.range' 7 14).filter fun d => !(60 % d == 0) :=
    List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨d - 7, by omega, by omega⟩,
      by simpa using fun h => hdno (Nat.dvd_of_mod_eq_zero h)⟩
  have hkMem : k ∈ [1, 2] := by simp; omega
  have hcase := List.all_eq_true.mp (List.all_eq_true.mp hOrders d hdMem) k hkMem
  have hstrict : (NQ.nsmul (d * k) z).lt p = true := by
    apply (NQ.lt_iff _ _).mpr
    rw [NQ.val_nsmul]
    exact_mod_cast hpack
  rw [orderPrefixOK, ite_eq_left hstrict] at hcase
  let D := conductor p z d k
  let B := (NQ.ofNat 1).tsub D
  have hD : (D.val : ℝ) = (k : ℝ) * (2 * (p.val : ℝ) - ((k : ℝ) + 1) * d * z.val) := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hd' : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hD₀ : 0 ≤ 2 * (p.val : ℝ) - ((k : ℝ) + 1) * d * z.val := by
      have hsmall := mul_le_mul_of_nonneg_right hk' (mul_nonneg hd' hz.le)
      nlinarith only [hsmall, hpack]
    simp [D, conductor, NQ.val_nsmul, NQ.val_tsub, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_max, Rat.cast_sub, hD₀]
  have hTail : LabelTail U S d 0 (D.val : ℝ) := hD.symm ▸ htail
  have hD₀ : 0 ≤ (D.val : ℝ) := by exact_mod_cast NQ.val_nonneg D
  change ((NQ.nsmul 2 u).lt B &&
    (if d = 7 then (NQ.nsmul 3 u).lt B && D.lt (NQ.ofFrac 1 4)
     else if d = 8 then (u.max ((NQ.nsmul 3 u).tsub (B.divNat 2))).le (NQ.ofFrac 2 5)
     else ((List.range' 1 (d - 1)).filter (targetOK d)).all
        fun b => (score d b (d - 1) d u B).le (NQ.ofFrac d 20))) = true at hcase
  obtain ⟨hBraw, hCase⟩ := Bool.and_eq_true_iff.mp hcase
  have hB : 2 * (u.val : ℝ) < (B.val : ℝ) := by
    simpa [NQ.val_nsmul] using real_lt hBraw
  have hBpos : 0 < (B.val : ℝ) := by linarith only [hB, hu]
  have hBval : (B.val : ℝ) = 1 - D.val := by
    have H : (B.val : ℝ) = max (1 - (D.val : ℝ)) 0 := by
      have hval : B.val = max (1 - D.val) 0 := by simp [B, NQ.val_tsub, NQ.val_ofNat]
      rw [hval, Rat.cast_max, Rat.cast_sub, Rat.cast_one, Rat.cast_zero]
    have hh : 0 < 1 - (D.val : ℝ) := by
      by_contra! h
      rw [H, max_eq_right h] at hBpos
      exact (lt_irrefl _ hBpos)
    exact H.trans (max_eq_left hh.le)
  have hDlt : (D.val : ℝ) < 1 := by linarith only [hBpos, hBval]
  by_cases h7 : d = 7
  · subst d
    rw [ite_eq_left rfl] at hCase
    obtain ⟨h₃, h₄⟩ := Bool.and_eq_true_iff.mp hCase
    have htri : 3 * (u.val : ℝ) < (B.val : ℝ) := by
      simpa [NQ.val_nsmul] using real_lt h₃
    have hsmall : (D.val : ℝ) < 1 / 4 := by
      simpa [NQ.val_ofFrac _ (by decide : 0 < 4)] using real_lt h₄
    exact hexcess.not_ge (r40_prefix_seven hP (by linarith only [hs₀]) hD₀
      (by linarith only [hsmall, hs₀]) (by linarith only [htri, hsu, hBval]) hTail)
  by_cases h8 : d = 8
  · subst d
    rw [ite_eq_right (by decide : (8 : ℕ) ≠ 7), ite_eq_left rfl] at hCase
    have hmax : max (u.val : ℝ) (max (3 * (u.val : ℝ) - B.val / 2) 0) ≤ 2 / 5 := by
      simpa [NQ.val_max, NQ.val_tsub, NQ.val_nsmul, NQ.val_divNat,
        NQ.val_ofFrac _ (by decide : 0 < 5), Rat.cast_max] using real_le hCase
    have hbound := r40_prefix_eight hP h60 hs hD₀ (by linarith only [hB, hBval, hsu]) hTail
    have hcap : max s (3 * s - (1 - (D.val : ℝ)) / 2) ≤ 2 / 5 := by
      apply max_le
      · exact hsu.trans ((le_max_left _ _).trans hmax)
      · have hle := (le_max_left (3 * (u.val : ℝ) - B.val / 2) 0).trans
          ((le_max_right _ _).trans hmax)
        linarith only [hle, hsu, hBval]
    have hbench : P s ≤ 1 / 20 := by linarith only [hbound, hcap]
    linarith only [hbench, hs₀, hexcess]
  rw [ite_eq_right h7, ite_eq_right h8] at hCase
  let _ : NeZero d := ⟨hdpos.ne'⟩
  obtain ⟨b₀, hb⟩ := eventually_targetLabel U d
  have hb₀ : b₀ ≠ 0 := fun h => by
    have hb' : ∀ᶠ n : ℕ in U, (n : ZMod d) = 0 := by simpa only [h] using hb
    exact hDlt.not_ge (one_le_of_labelTail_target hP hb' hTail)
  let b := d.gcd b₀.val
  have hbg : 0 < b := Nat.gcd_pos_of_pos_left _ hdpos
  have hbdiv : b ∣ d := Nat.gcd_dvd_left _ _
  have hblt : b < d := (Nat.le_of_dvd hdpos hbdiv).lt_of_ne (fun h => by
    have hf : b ∣ b₀.val := Nat.gcd_dvd_right d b₀.val
    rw [h] at hf
    exact hb₀ ((ZMod.val_eq_zero b₀).mp (Nat.eq_zero_of_dvd_of_lt hf (ZMod.val_lt b₀))))
  have hgcd : d.gcd 60 ∣ b := by
    obtain ⟨n, h60n, hbn⟩ := (h60.and hb).exists
    apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    rw [← hbn, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_left d 60)).mpr ((Nat.gcd_dvd_right d 60).trans h60n)
  have hmem : b ∈ (List.range' 1 (d - 1)).filter (targetOK d) := List.mem_filter.mpr
    ⟨List.mem_range'.mpr ⟨b - 1, by omega, by omega⟩,
      by simp [targetOK, Nat.mod_eq_zero_of_dvd hbdiv, Nat.mod_eq_zero_of_dvd hgcd]⟩
  have hscore := real_le (List.all_eq_true.mp hCase b hmem)
  rw [NQ.val_ofFrac _ (by decide : 0 < 20), Rat.cast_div, Rat.cast_natCast, Nat.cast_ofNat] at hscore
  have hm := r40_profile_le_score (T := {0}) (m := d) (k := d - 1) (b' := b) (B := B)
    hP hdpos hdpos hs hD₀ hsu (by linarith only [hB, hu]) hBval.le hb
    (Finset.mem_singleton_self _) (by simp; omega) (fun r hr => by
      rw [Finset.mem_singleton.mp hr]
      exact hTail)
    (fun f hf hfd _ hno hfB => by
      have hq : d / f ∣ d := ⟨f, (Nat.div_mul_cancel hfd).symm⟩
      obtain ⟨n, hbn, hn⟩ := (hb.and hno).exists
      apply hn
      have hfV : d / f ∣ b₀.val := hfB.trans (Nat.gcd_dvd_right _ _)
      rw [← hbn, ZMod.val_natCast] at hfV
      exact (Nat.dvd_mod_iff hq).mp hfV)
  have heR : (0 : ℝ) < d := Nat.cast_pos.mpr hdpos
  have hbench : P s ≤ 1 / 20 := le_of_mul_le_mul_left (by
    have h := hm.trans hscore
    linarith only [h]) heR
  linarith only [hbench, hs₀, hexcess]

end Erdos361.Row16
