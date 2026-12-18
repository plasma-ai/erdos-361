module

public import Erdos361.Exact.OuterProfileData
public import Erdos361.Exact.OuterActiveRoom
public import Erdos361.Exact.OuterPrimeDefs

/-! # The finite list of counts on an open outer band -/

@[expose] public section

open Finset
open scoped Classical

namespace Erdos361.Reciprocal

def OuterTarget (k n : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i ≤ k + 1 → i ∣ n

inductive OuterRow where
  | active
  | plateau
  | power (q : ℕ)
  | prime (p : ℕ)
  deriving DecidableEq

def OuterRow.Valid (k : ℕ) (s : ℝ) (n : ℕ) : OuterRow → Prop
  | .active => bandJoin k ≤ s
  | .plateau => s ≤ bandJoin k ∧ k + 2 ∣ n
  | .power q => k + 2 ≤ q ∧ q ≤ k + 3 ∧ ¬ q.Prime ∧ leastNondivisor n = q
  | .prime p => p.Prime ∧ k + 2 ≤ p ∧ p ≤ outerPrimeLimit k ∧ ¬ p ∣ n

def OuterRow.low (k N n : ℕ) : OuterRow → ℕ
  | .active => outerActiveLow k N n
  | .plateau => n / (k + 1) - n / (k + 2) + (k + 2) / 2 + (k + 1 - 2)
  | .power q => N / q + q - 2
  | .prime p => outerPrimeLow p N n

def OuterRow.high (k N n : ℕ) : OuterRow → ℕ
  | .active => n / 2 - n / (k + 1) + 1
  | .plateau => n / 2 - N + (n / (k + 1) - n / (k + 2)) + 1
  | .power q => n / 2 - N + N / q
  | .prime p => outerPrimeHigh p N n

def OuterRow.sites (k N n : ℕ) : OuterRow → Finset ℕ
  | .active => Ioc (n / (k + 1)) N
  | .plateau => Ioc (n / (k + 2)) (n / (k + 1))
  | .power q => multiplesInInterval N q
  | .prime p => multiplesInInterval N p

/-- At a prime row only the missing multiples matter to the local bound. -/
def OuterClose (k : ℕ) (s : ℝ) (N n : ℕ) (A : Finset ℕ) (ε : ℝ) : Prop :=
  (∃ r : OuterRow, r.Valid k s n ∧ ((r.sites k N n \ A).card : ℝ) ≤ ε * n) ∨
  (s = bandJoin k ∧ 2 ∣ k ∧ k + 2 ∣ n ∧
    (((Ioc (n / (k + 2)) N).filter (fun x => x % 2 = 1) \ A).card : ℝ) ≤ ε * n)

/-- A prefix competitive in either column must meet a lower bound
for every available row after removing the complementary pairs. -/
def OuterCompetitive (k : ℕ) (s : ℝ) (N n x : ℕ) : Prop :=
  ∀ r : OuterRow, r.Valid k s n → r.low k N n ≤ x ∨ r.high k N n ≤ n / 2 - N + x

def outerRowList (k : ℕ) : Finset OuterRow :=
  {.active, .plateau} ∪ (Icc (k + 2) (k + 3)).image OuterRow.power ∪
    (Icc (k + 2) (outerPrimeLimit k)).image OuterRow.prime

noncomputable def outerRows (k : ℕ) (s : ℝ) (n : ℕ) : Finset OuterRow :=
  (outerRowList k).filter (OuterRow.Valid k s n)

theorem mem_outerRows {k n : ℕ} {s : ℝ} {r : OuterRow} :
    r ∈ outerRows k s n ↔ r.Valid k s n := by
  rw [outerRows, mem_filter, and_iff_right_of_imp]
  intro h
  cases r with
  | active | plateau => simp [outerRowList]
  | power q =>
    exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_Icc.mpr ⟨h.1, h.2.1⟩)))
  | prime p =>
    exact mem_union_right _ (mem_image_of_mem _ (mem_Icc.mpr ⟨h.2.1, h.2.2.1⟩))

noncomputable def outerBandLow (k : ℕ) (s : ℝ) (N n : ℕ) : ℕ :=
  (outerRows k s n).sup (OuterRow.low k N n)

noncomputable def outerBandHigh (k : ℕ) (s : ℝ) (N n : ℕ) : ℕ :=
  (outerRows k s n).sup (OuterRow.high k N n)

end Erdos361.Reciprocal
