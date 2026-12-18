module

public import Erdos361.Certificates.Row1Middle.Fourth

/-! # Finite rank strips for the middle seventh and eighth powers -/

@[expose] public section

namespace Erdos361.Certificates.Row1Middle

def pureLower (h : ℕ) : ℚ :=
  if h = 7 then 124120371 / 2582408500 else 542964837 / 10329634000

def pureNum (h : ℕ) : ℕ := if h = 7 then 1 else 3

def pureDen (h : ℕ) : ℕ := if h = 7 then 6 else 22

def pureRankLimit (h e : ℕ) : ℕ :=
  if h = 7 then (e + 5) / 7 else ((e - (if e % 2 = 0 then 2 else 1)) / 2 + 3) / 4

def pureRanks (h : ℕ) : List (ℕ × ℕ) :=
  (List.range 55).flatMap fun e =>
    ((List.range (e + 1)).filter fun j => decide
      (0 < e ∧ ¬ e ∣ 420 ∧ pureNum h * e < pureDen h * j ∧ j ≤ pureRankLimit h e)).map (e, ·)

def pureDeficit (h e j : ℕ) : ℚ := j - (pureNum h / pureDen h : ℚ) * e

def pureSaving (h e j : ℕ) : ℚ :=
  let d := pureDeficit h e j
  if d ≤ 1 / 4 then 2 - 2 * d else 0

def pureTailHeight (h e j r : ℕ) : ℚ :=
  r * (79 / 280 - 3 * pureLower h) - ((r / 2 : ℕ) : ℚ) * pureSaving h e j * pureLower h

def liftedTailRank (e q k : ℕ) : ℕ :=
  ((Finset.range (e + 1)).filter (fun d => 0 < d ∧ d ∣ e ∧ ¬ d ∣ 420)).sup
    (fun d => (e / d) * ((d + k - 1 - (q * d + e - 1) / e) / k))

structure PureBand where
  endpoint : ℚ
  count : ℕ
  power : ℕ
  copies : ℕ

def pureBandOK (h e j : ℕ) (b : PureBand) : Bool :=
  decide (e ≤ b.count ∨
    (2 ≤ b.power ∧ b.power ≤ h ∧ 0 < b.copies ∧
      b.copies * b.endpoint + pureTailHeight h e j b.power < 1 ∧
      liftedTailRank e (b.power * (j - 1) + 1) b.copies ≤ b.count))

def pureBandsOK (h e j : ℕ) : ℚ → List PureBand → Bool
  | x, [] => decide (x = 79 / 280)
  | x, b :: bs => decide (x ≤ b.endpoint) && pureBandOK h e j b && pureBandsOK h e j b.endpoint bs

def pureScore : ℚ → List PureBand → ℚ
  | _, [] => 0
  | x, b :: bs => b.count * (b.endpoint - x) + pureScore b.endpoint bs

/-- Exact rational strips at the lower scale of each pure-power run. -/
def pureBands : ℕ → ℕ → ℕ → List PureBand
  | 7, 9, 2 => [
      ⟨2671304216507 / 22134930000000, 1, 2, 6⟩,
      ⟨5342610646507 / 22134930000000, 2, 2, 3⟩,
      ⟨79 / 280, 3, 2, 2⟩]
  | 7, 11, 2 => [
      ⟨5327636625183 / 51648170000000, 1, 6, 4⟩,
      ⟨10655278415183 / 51648170000000, 2, 6, 2⟩,
      ⟨79 / 280, 3, 4, 2⟩]
  | 7, 16, 3 => [
      ⟨2671304216507 / 22134930000000, 2, 2, 6⟩,
      ⟨1271217842169 / 7378310000000, 3, 6, 1⟩,
      ⟨5342610646507 / 22134930000000, 4, 2, 3⟩,
      ⟨79 / 280, 5, 3, 2⟩]
  | 7, 17, 3 => [
      ⟨7092808420183 / 51648170000000, 1, 7, 2⟩,
      ⟨14185622005183 / 51648170000000, 2, 7, 1⟩,
      ⟨79 / 280, 4, 4, 2⟩]
  | 7, 23, 4 => [
      ⟨14185622005183 / 51648170000000, 1, 7, 1⟩,
      ⟨79 / 280, 4, 6, 1⟩]
  | 8, 11, 2 => [
      ⟨692727665919 / 7378310000000, 1, 2, 8⟩,
      ⟨1385456069669 / 7378310000000, 2, 2, 4⟩,
      ⟨1852671492169 / 7378310000000, 3, 4, 2⟩,
      ⟨79 / 280, 4, 2, 2⟩]
  | 8, 13, 2 => [
      ⟨47287213972513 / 568129870000000, 1, 2, 10⟩,
      ⟨94574484758013 / 568129870000000, 2, 2, 5⟩,
      ⟨141179134969513 / 568129870000000, 3, 6, 2⟩,
      ⟨79 / 280, 4, 4, 2⟩]
  | 8, 19, 3 => [
      ⟨2770908450183 / 51648170000000, 1, 2, 14⟩,
      ⟨5541822065183 / 51648170000000, 2, 2, 7⟩,
      ⟨1155895723419 / 7378310000000, 3, 3, 4⟩,
      ⟨4623583631507 / 22134930000000, 4, 3, 3⟩,
      ⟨1852671492169 / 7378310000000, 5, 4, 2⟩,
      ⟨79 / 280, 6, 3, 2⟩]
  | 8, 27, 4 => [
      ⟨5541822065183 / 51648170000000, 3, 2, 7⟩,
      ⟨934430107169 / 7378310000000, 4, 6, 2⟩,
      ⟨950619567169 / 7378310000000, 5, 7, 1⟩,
      ⟨4623583631507 / 22134930000000, 6, 3, 3⟩,
      ⟨1852671492169 / 7378310000000, 7, 4, 2⟩,
      ⟨1868860952169 / 7378310000000, 8, 6, 1⟩,
      ⟨79 / 280, 9, 3, 2⟩]
  | 8, 29, 4 => [
      ⟨8233506468859 / 81161410000000, 1, 8, 4⟩,
      ⟨16467021053859 / 81161410000000, 2, 8, 2⟩,
      ⟨79 / 280, 4, 8, 1⟩]
  | 8, 36, 5 => [
      ⟨109839499007013 / 568129870000000, 2, 8, 2⟩,
      ⟨79 / 280, 3, 8, 1⟩]
  | 8, 43, 6 => [
      ⟨104409850637013 / 568129870000000, 1, 8, 2⟩,
      ⟨79 / 280, 2, 8, 1⟩]
  | 8, 51, 7 => [
      ⟨16467021053859 / 81161410000000, 1, 8, 2⟩,
      ⟨79 / 280, 2, 8, 1⟩]
  | _, _, _ => []

def pureRankOK (h e j : ℕ) : Bool :=
  let bs := pureBands h e j
  decide (pureDeficit h e j ≤ 1 / 2) && pureBandsOK h e j (pureLower h) bs &&
    decide (pureScore (pureLower h) bs ≤ (e : ℚ) / 20)

theorem seventhRanks_checked : (pureRanks 7).all (fun r => pureRankOK 7 r.1 r.2) = true := by
  decide +kernel

theorem eighthRanks_checked : (pureRanks 8).all (fun r => pureRankOK 8 r.1 r.2) = true := by
  decide +kernel

end Erdos361.Certificates.Row1Middle
