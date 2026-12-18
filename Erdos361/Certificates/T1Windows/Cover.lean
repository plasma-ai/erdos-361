module

public import Erdos361.Certificates.T1Windows.Sound
public import Erdos361.Certificates.T1Windows.Data0
public import Erdos361.Certificates.T1Windows.Data1
public import Erdos361.Certificates.T1Windows.Data2
public import Erdos361.Certificates.T1Windows.Data3
public import Erdos361.Certificates.T1Windows.Data4
public import Erdos361.Certificates.T1Windows.Data5
public import Erdos361.Certificates.T1Windows.Data6
public import Erdos361.Certificates.T1Windows.Data7
public import Erdos361.Certificates.T1Windows.Data8
public import Erdos361.Certificates.T1Windows.Data9
public import Erdos361.Certificates.T1Windows.Data10
public import Erdos361.Certificates.T1Windows.Data11
public import Erdos361.Certificates.T1Windows.Data12
public import Erdos361.Certificates.T1Windows.Data13
public import Erdos361.Certificates.T1Windows.Data14
public import Erdos361.Certificates.T1Windows.Data15
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Cover of the sixteen ordinary reverse-window strips

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.T1Windows

/-- The sixteen consecutive reference strips of the order-five comparison. -/
def strips : List Strip := [strip0, strip1, strip2, strip3, strip4, strip5, strip6, strip7,
  strip8, strip9, strip10, strip11, strip12, strip13, strip14, strip15]

/-- Every scale in the ordinary band has a verified plan on its cutoff strip,
or lies in the large-minimum interval already covered through `7/16`. -/
theorem ordinary_cover {c a : ℝ} (hc : 9 / 22 ≤ c) (hc' : c ≤ 17 / 36)
    (ha : 1 / 100 ≤ a) (ha' : a ≤ 2 / 25) :
    (c ≤ 7 / 16 ∧ 1 / 2 - c ≤ a) ∨
    ∃ strip ∈ strips, (strip.left.val : ℝ) ≤ c ∧ c ≤ strip.right.val ∧
      ∃ p s, Valid strip p a s := by
  have hh0 (hl : (9 / 22 : ℝ) ≤ c) (hr : c ≤ (5 / 12 : ℝ))
      (ht : a ≤ (2 / 25 : ℝ)) : ∃ strip ∈ strips, (strip.left.val : ℝ) ≤ c ∧
      c ≤ strip.right.val ∧ ∃ p s, Valid strip p a s := by
    refine ⟨strip0, ?_, ?_, ?_, chain_sound strip0_checked ?_ ?_ (by intro h; cases h)⟩
    · simp [strips]
    · simpa [strip0, NQ.val, NQ.den] using hl
    · simpa [strip0, NQ.val, NQ.den] using hr
    · simpa [NQ.val, NQ.den] using ha
    · simpa [NQ.val, NQ.den] using ht
  have hh1 (hl : (5 / 12 : ℝ) ≤ c) (hr : c ≤ (17 / 40 : ℝ))
      (ht : a ≤ (2 / 25 : ℝ)) : ∃ strip ∈ strips, (strip.left.val : ℝ) ≤ c ∧
      c ≤ strip.right.val ∧ ∃ p s, Valid strip p a s := by
    refine ⟨strip1, ?_, ?_, ?_, chain_sound strip1_checked ?_ ?_ (by intro h; cases h)⟩
    · simp [strips]
    · simpa [strip1, NQ.val, NQ.den] using hl
    · simpa [strip1, NQ.val, NQ.den] using hr
    · simpa [NQ.val, NQ.den] using ha
    · simpa [NQ.val, NQ.den] using ht
  have hh2 (hl : (17 / 40 : ℝ) ≤ c) (hr : c ≤ (7 / 16 : ℝ))
      (ht : a ≤ (3 / 40 : ℝ)) : ∃ strip ∈ strips, (strip.left.val : ℝ) ≤ c ∧
      c ≤ strip.right.val ∧ ∃ p s, Valid strip p a s := by
    refine ⟨strip2, ?_, ?_, ?_, chain_sound strip2_checked ?_ ?_ (by intro h; cases h)⟩
    · simp [strips]
    · simpa [strip2, NQ.val, NQ.den] using hl
    · simpa [strip2, NQ.val, NQ.den] using hr
    · simpa [NQ.val, NQ.den] using ha
    · simpa [NQ.val, NQ.den] using ht
  have hh3 (hl : (7 / 16 : ℝ) ≤ c) (hr : c ≤ (11 / 25 : ℝ))
      (ht : a ≤ (2 / 25 : ℝ)) : ∃ strip ∈ strips, (strip.left.val : ℝ) ≤ c ∧
      c ≤ strip.right.val ∧ ∃ p s, Valid strip p a s := by
    refine ⟨strip3, ?_, ?_, ?_, chain_sound strip3_checked ?_ ?_ (by intro h; cases h)⟩
    · simp [strips]
    · simpa [strip3, NQ.val, NQ.den] using hl
    · simpa [strip3, NQ.val, NQ.den] using hr
    · simpa [NQ.val, NQ.den] using ha
    · simpa [NQ.val, NQ.den] using ht
  have hh4 (hl : (11 / 25 : ℝ) ≤ c) (hr : c ≤ (4 / 9 : ℝ))
      (ht : a ≤ (2 / 25 : ℝ)) : ∃ strip ∈ strips, (strip.left.val : ℝ) ≤ c ∧
      c ≤ strip.right.val ∧ ∃ p s, Valid strip p a s := by
    refine ⟨strip4, ?_, ?_, ?_, chain_sound strip4_checked ?_ ?_ (by intro h; cases h)⟩
    · simp [strips]
    · simpa [strip4, NQ.val, NQ.den] using hl
    · simpa [strip4, NQ.val, NQ.den] using hr
    · simpa [NQ.val, NQ.den] using ha
    · simpa [NQ.val, NQ.den] using ht
  have hh5 (hl : (4 / 9 : ℝ) ≤ c) (hr : c ≤ (9 / 20 : ℝ))
      (ht : a ≤ (2 / 25 : ℝ)) : ∃ strip ∈ strips, (strip.left.val : ℝ) ≤ c ∧
      c ≤ strip.right.val ∧ ∃ p s, Valid strip p a s := by
    refine ⟨strip5, ?_, ?_, ?_, chain_sound strip5_checked ?_ ?_ (by intro h; cases h)⟩
    · simp [strips]
    · simpa [strip5, NQ.val, NQ.den] using hl
    · simpa [strip5, NQ.val, NQ.den] using hr
    · simpa [NQ.val, NQ.den] using ha
    · simpa [NQ.val, NQ.den] using ht
  have hh6 (hl : (9 / 20 : ℝ) ≤ c) (hr : c ≤ (5 / 11 : ℝ))
      (ht : a ≤ (2 / 25 : ℝ)) : ∃ strip ∈ strips, (strip.left.val : ℝ) ≤ c ∧
      c ≤ strip.right.val ∧ ∃ p s, Valid strip p a s := by
    refine ⟨strip6, ?_, ?_, ?_, chain_sound strip6_checked ?_ ?_ (by intro h; cases h)⟩
    · simp [strips]
    · simpa [strip6, NQ.val, NQ.den] using hl
    · simpa [strip6, NQ.val, NQ.den] using hr
    · simpa [NQ.val, NQ.den] using ha
    · simpa [NQ.val, NQ.den] using ht
  have hh7 (hl : (5 / 11 : ℝ) ≤ c) (hr : c ≤ (11 / 24 : ℝ))
      (ht : a ≤ (2 / 25 : ℝ)) : ∃ strip ∈ strips, (strip.left.val : ℝ) ≤ c ∧
      c ≤ strip.right.val ∧ ∃ p s, Valid strip p a s := by
    refine ⟨strip7, ?_, ?_, ?_, chain_sound strip7_checked ?_ ?_ (by intro h; cases h)⟩
    · simp [strips]
    · simpa [strip7, NQ.val, NQ.den] using hl
    · simpa [strip7, NQ.val, NQ.den] using hr
    · simpa [NQ.val, NQ.den] using ha
    · simpa [NQ.val, NQ.den] using ht
  have hh8 (hl : (11 / 24 : ℝ) ≤ c) (hr : c ≤ (6 / 13 : ℝ))
      (ht : a ≤ (2 / 25 : ℝ)) : ∃ strip ∈ strips, (strip.left.val : ℝ) ≤ c ∧
      c ≤ strip.right.val ∧ ∃ p s, Valid strip p a s := by
    refine ⟨strip8, ?_, ?_, ?_, chain_sound strip8_checked ?_ ?_ (by intro h; cases h)⟩
    · simp [strips]
    · simpa [strip8, NQ.val, NQ.den] using hl
    · simpa [strip8, NQ.val, NQ.den] using hr
    · simpa [NQ.val, NQ.den] using ha
    · simpa [NQ.val, NQ.den] using ht
  have hh9 (hl : (6 / 13 : ℝ) ≤ c) (hr : c ≤ (13 / 28 : ℝ))
      (ht : a ≤ (2 / 25 : ℝ)) : ∃ strip ∈ strips, (strip.left.val : ℝ) ≤ c ∧
      c ≤ strip.right.val ∧ ∃ p s, Valid strip p a s := by
    refine ⟨strip9, ?_, ?_, ?_, chain_sound strip9_checked ?_ ?_ (by intro h; cases h)⟩
    · simp [strips]
    · simpa [strip9, NQ.val, NQ.den] using hl
    · simpa [strip9, NQ.val, NQ.den] using hr
    · simpa [NQ.val, NQ.den] using ha
    · simpa [NQ.val, NQ.den] using ht
  have hh10 (hl : (13 / 28 : ℝ) ≤ c) (hr : c ≤ (7 / 15 : ℝ))
      (ht : a ≤ (2 / 25 : ℝ)) : ∃ strip ∈ strips, (strip.left.val : ℝ) ≤ c ∧
      c ≤ strip.right.val ∧ ∃ p s, Valid strip p a s := by
    refine ⟨strip10, ?_, ?_, ?_, chain_sound strip10_checked ?_ ?_ (by intro h; cases h)⟩
    · simp [strips]
    · simpa [strip10, NQ.val, NQ.den] using hl
    · simpa [strip10, NQ.val, NQ.den] using hr
    · simpa [NQ.val, NQ.den] using ha
    · simpa [NQ.val, NQ.den] using ht
  have hh11 (hl : (7 / 15 : ℝ) ≤ c) (hr : c ≤ (117 / 250 : ℝ))
      (ht : a ≤ (2 / 25 : ℝ)) : ∃ strip ∈ strips, (strip.left.val : ℝ) ≤ c ∧
      c ≤ strip.right.val ∧ ∃ p s, Valid strip p a s := by
    refine ⟨strip11, ?_, ?_, ?_, chain_sound strip11_checked ?_ ?_ (by intro h; cases h)⟩
    · simp [strips]
    · simpa [strip11, NQ.val, NQ.den] using hl
    · simpa [strip11, NQ.val, NQ.den] using hr
    · simpa [NQ.val, NQ.den] using ha
    · simpa [NQ.val, NQ.den] using ht
  have hh12 (hl : (117 / 250 : ℝ) ≤ c) (hr : c ≤ (469 / 1000 : ℝ))
      (ht : a ≤ (2 / 25 : ℝ)) : ∃ strip ∈ strips, (strip.left.val : ℝ) ≤ c ∧
      c ≤ strip.right.val ∧ ∃ p s, Valid strip p a s := by
    refine ⟨strip12, ?_, ?_, ?_, chain_sound strip12_checked ?_ ?_ (by intro h; cases h)⟩
    · simp [strips]
    · simpa [strip12, NQ.val, NQ.den] using hl
    · simpa [strip12, NQ.val, NQ.den] using hr
    · simpa [NQ.val, NQ.den] using ha
    · simpa [NQ.val, NQ.den] using ht
  have hh13 (hl : (469 / 1000 : ℝ) ≤ c) (hr : c ≤ (47 / 100 : ℝ))
      (ht : a ≤ (2 / 25 : ℝ)) : ∃ strip ∈ strips, (strip.left.val : ℝ) ≤ c ∧
      c ≤ strip.right.val ∧ ∃ p s, Valid strip p a s := by
    refine ⟨strip13, ?_, ?_, ?_, chain_sound strip13_checked ?_ ?_ (by intro h; cases h)⟩
    · simp [strips]
    · simpa [strip13, NQ.val, NQ.den] using hl
    · simpa [strip13, NQ.val, NQ.den] using hr
    · simpa [NQ.val, NQ.den] using ha
    · simpa [NQ.val, NQ.den] using ht
  have hh14 (hl : (47 / 100 : ℝ) ≤ c) (hr : c ≤ (4241 / 9000 : ℝ))
      (ht : a ≤ (2 / 25 : ℝ)) : ∃ strip ∈ strips, (strip.left.val : ℝ) ≤ c ∧
      c ≤ strip.right.val ∧ ∃ p s, Valid strip p a s := by
    refine ⟨strip14, ?_, ?_, ?_, chain_sound strip14_checked ?_ ?_ (by intro h; cases h)⟩
    · simp [strips]
    · simpa [strip14, NQ.val, NQ.den] using hl
    · simpa [strip14, NQ.val, NQ.den] using hr
    · simpa [NQ.val, NQ.den] using ha
    · simpa [NQ.val, NQ.den] using ht
  have hh15 (hl : (4241 / 9000 : ℝ) ≤ c) (hr : c ≤ (17 / 36 : ℝ))
      (ht : a ≤ (2 / 25 : ℝ)) : ∃ strip ∈ strips, (strip.left.val : ℝ) ≤ c ∧
      c ≤ strip.right.val ∧ ∃ p s, Valid strip p a s := by
    refine ⟨strip15, ?_, ?_, ?_, chain_sound strip15_checked ?_ ?_ (by intro h; cases h)⟩
    · simp [strips]
    · simpa [strip15, NQ.val, NQ.den] using hl
    · simpa [strip15, NQ.val, NQ.den] using hr
    · simpa [NQ.val, NQ.den] using ha
    · simpa [NQ.val, NQ.den] using ht
  by_cases h0 : c ≤ (5 / 12 : ℝ)
  · exact Or.inr (hh0 (by linarith) h0 ha')
  by_cases h1 : c ≤ (17 / 40 : ℝ)
  · exact Or.inr (hh1 (by linarith) h1 ha')
  by_cases h2 : c ≤ (7 / 16 : ℝ)
  · by_cases ht : a ≤ 3 / 40
    · exact Or.inr (hh2 (by linarith) h2 ht)
    · exact Or.inl ⟨h2, by linarith⟩
  by_cases h3 : c ≤ (11 / 25 : ℝ)
  · exact Or.inr (hh3 (by linarith) h3 ha')
  by_cases h4 : c ≤ (4 / 9 : ℝ)
  · exact Or.inr (hh4 (by linarith) h4 ha')
  by_cases h5 : c ≤ (9 / 20 : ℝ)
  · exact Or.inr (hh5 (by linarith) h5 ha')
  by_cases h6 : c ≤ (5 / 11 : ℝ)
  · exact Or.inr (hh6 (by linarith) h6 ha')
  by_cases h7 : c ≤ (11 / 24 : ℝ)
  · exact Or.inr (hh7 (by linarith) h7 ha')
  by_cases h8 : c ≤ (6 / 13 : ℝ)
  · exact Or.inr (hh8 (by linarith) h8 ha')
  by_cases h9 : c ≤ (13 / 28 : ℝ)
  · exact Or.inr (hh9 (by linarith) h9 ha')
  by_cases h10 : c ≤ (7 / 15 : ℝ)
  · exact Or.inr (hh10 (by linarith) h10 ha')
  by_cases h11 : c ≤ (117 / 250 : ℝ)
  · exact Or.inr (hh11 (by linarith) h11 ha')
  by_cases h12 : c ≤ (469 / 1000 : ℝ)
  · exact Or.inr (hh12 (by linarith) h12 ha')
  by_cases h13 : c ≤ (47 / 100 : ℝ)
  · exact Or.inr (hh13 (by linarith) h13 ha')
  by_cases h14 : c ≤ (4241 / 9000 : ℝ)
  · exact Or.inr (hh14 (by linarith) h14 ha')
  exact Or.inr (hh15 (by linarith) hc' ha')

end Erdos361.Certificates.T1Windows
