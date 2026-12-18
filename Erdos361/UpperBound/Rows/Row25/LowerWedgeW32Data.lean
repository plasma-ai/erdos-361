module

public import Erdos361.UpperBound.Rows.Row25.LowerWedgeRank

/-! # Arithmetic data for the selected W32 rows -/

@[expose] public section

namespace Erdos361.Row25

/-- A W32 word with shared geometry and the selected bounded-order rank caps. -/
structure LowerWedgeW32Recipe where
  slots : List (ℕ × ℕ)
  inheritance : List (List ℕ)
  times : List ℚ
  hosts : List ℚ
  upper : ℚ
  trimFee : ℚ
  orderFloor : ℕ
  finite : List (ℕ × ℚ)

namespace LowerWedgeW32Recipe

def arity (W : LowerWedgeW32Recipe) : ℕ := (W.slots.map Prod.snd).sum

def copies (W : LowerWedgeW32Recipe) (i : ℕ) : ℕ := ((W.slots[i]?).getD (0, 0)).2

def inherits (W : LowerWedgeW32Recipe) (i j : ℕ) : ℕ :=
  (((W.inheritance[i]?).getD [])[j]?).getD 0

def repeatLimit (W : LowerWedgeW32Recipe) (j : ℕ) : ℕ :=
  ((List.range W.slots.length).map fun i => W.copies i * W.inherits i j).sum

def fixedCharge (W : LowerWedgeW32Recipe) (e : ℕ) : ℕ :=
  if W.slots.all (fun s => s.2 % 2 == 0) then 2 - e % 2 else 0

def rankCell (W : LowerWedgeW32Recipe) (e : ℕ) (nonzero : ℚ) : LowerWedgeRankCell :=
  ⟨e, W.slots.map Prod.snd, W.inheritance,
    (List.range W.slots.length).map W.repeatLimit, W.hosts, W.fixedCharge e, nonzero⟩

def bareCost (W : LowerWedgeW32Recipe) (e : ℕ) : ℚ :=
  W.upper * (1 + ((W.arity : ℚ) - 2) / e) + W.trimFee

def zeroWidth (W : LowerWedgeW32Recipe) (C : ℚ) (i : ℕ) : ℚ :=
  let host := (W.hosts[i]?).getD 0
  let t := (W.times[i]?).getD 0
  if C = 0 then host else min host (max W.upper (2 * t - C) / 2)

def zeroTotal (W : LowerWedgeW32Recipe) (C : ℚ) : ℚ :=
  ((List.range W.slots.length).map fun i => (W.copies i : ℚ) * W.zeroWidth C i).sum

def pairDiscount (W : LowerWedgeW32Recipe) (C : ℚ) (i j : ℕ) : ℚ :=
  let cap := max W.upper ((W.times[i]?).getD 0 + (W.times[j]?).getD 0 - C)
  (min (W.copies i) (W.copies j) : ℚ) * (W.zeroWidth C i + W.zeroWidth C j - cap)

/-- A bounded order uses bare credit or a certified rank and zero-fiber cost. -/
def orderOK (W : LowerWedgeW32Recipe) (floor : ℕ → ℚ) (cap : ℚ) (e : ℕ) : Bool :=
  decide (W.bareCost e ≤ cap) ||
    W.finite.any fun (d, nonzero) =>
      let C := floor e
      let total := W.zeroTotal C
      let limit := (e : ℚ) * (cap - W.trimFee) - nonzero
      ((d == e) && lowerWedgeRankOK (W.rankCell e nonzero)) &&
        (decide (total ≤ limit) ||
          (decide (0 < C) && (List.range W.slots.length).any fun i =>
            (List.range i).any fun j => decide (total - W.pairDiscount C i j ≤ limit)))

/-- Resolve all compatible bounded orders and the growing-order tail. -/
def ordersOK (W : LowerWedgeW32Recipe) (floor : ℕ → ℚ) (cap : ℚ) : Bool :=
  decide (W.bareCost 97 ≤ cap) &&
    (List.range 97).all fun e =>
      decide (e < W.orderFloor ∨ e ∣ 4620) || W.orderOK floor cap e

/-- At an actual bounded order the checker supplies a bare bound or a rank
certificate with its zero-fiber payment. -/
theorem ordersOK_cases {W : LowerWedgeW32Recipe} {floor : ℕ → ℚ} {cap : ℚ} {e : ℕ}
    (h : W.ordersOK floor cap = true) (he₀ : W.orderFloor ≤ e) (he₁ : e < 97)
    (hmiss : ¬ e ∣ 4620) :
    W.bareCost e ≤ cap ∨ ∃ nonzero : ℚ, lowerWedgeRankOK (W.rankCell e nonzero) = true ∧
      (W.zeroTotal (floor e) ≤ (e : ℚ) * (cap - W.trimFee) - nonzero ∨
        0 < floor e ∧ ∃ i < W.slots.length, ∃ j < i,
          W.zeroTotal (floor e) - W.pairDiscount (floor e) i j ≤ (e : ℚ) * (cap - W.trimFee) - nonzero) := by
  simp only [ordersOK, Bool.and_eq_true] at h
  have hb := List.all_eq_true.mp h.2 e (List.mem_range.mpr he₁)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
  obtain hbad | hok := hb
  · exact False.elim (hbad.elim (not_lt_of_ge he₀) hmiss)
  unfold orderOK at hok
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
  obtain hbare | hfinite := hok
  · exact Or.inl hbare
  obtain ⟨⟨d, nonzero⟩, -, hc⟩ := List.any_eq_true.mp hfinite
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at hc
  obtain ⟨⟨hde, hrank⟩, hzero⟩ := hc
  subst d
  refine Or.inr ⟨nonzero, hrank, ?_⟩
  obtain hbase | ⟨hC, hp⟩ := hzero
  · exact Or.inl hbase
  obtain ⟨i, hi, hp⟩ := List.any_eq_true.mp hp
  obtain ⟨j, hj, hj'⟩ := List.any_eq_true.mp hp
  exact Or.inr ⟨hC, i, List.mem_range.mp hi, j, List.mem_range.mp hj, decide_eq_true_eq.mp hj'⟩

end LowerWedgeW32Recipe
end Erdos361.Row25
