module

public import Erdos361.Exact.SevenEarlySat
import Erdos361.Exact.SevenEarlyPair
import Erdos361.UpperBound.Rows.Row14.NearHalf
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Two interleaved window lengths on the early order-seven ramp -/

@[expose] public section

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

theorem seven_early_period (D : SevenEarlyData U S P a s) (ha : 0 < a) {k : ℕ} (hk : 0 < k) :
    IsActualPeriod U S (fun n => k * leastPositive (S n)) (k * a) :=
  Row14.mulLeast_actualPeriod D.hP ha k hk

variable {x y : ℕ → ℕ} {u v : ℝ}

/-- The two pairs together cover the removed part of the prefix twice.
One pair reaches the required rate, and both admit the same tail bound. -/
private theorem seven_early_interleaved (D : SevenEarlyData U S P a s)
    (hx : IsActualPeriod U S x u) (hy : IsActualPeriod U S y v)
    (huv : u ≤ v) (hs : u + v ≤ s) (hb : 4 * s - 1 ≤ u + v + u) {ell r : ℝ}
    (ht : 2 * s - u - v - u / 2 ≤ 1 - ell) (hr : 1 / 2 < r)
    (hp : r * (u + v) ≤ 2 * (P s - P (s - u - v))) :
    ∃ e b A B, SevenEarlySat D e b A B ell ∧ r ≤ ((e : ℝ) + 1) / (2 * e) := by
  have hpair {z : ℕ → ℕ} {Z t : ℝ} (hz : IsActualPeriod U S z Z)
      (ht₀ : 0 ≤ t) (hts : t ≤ s) (hbud : 2 * (t + s) ≤ 1 + Z)
      (htail : t + s - 3 * Z / 2 ≤ 1 - ell)
      (h : r * Z ≤ windowMass P Z t + windowMass P Z s) :
      ∃ e b A B, SevenEarlySat D e b A B ell ∧ r ≤ ((e : ℝ) + 1) / (2 * e) := by
    have hrate : Z / 2 < windowMass P Z t + windowMass P Z s := by
      linarith only [h, mul_lt_mul_of_pos_right hr hz.pos]
    obtain ⟨e, b, A, B, H, hc⟩ := seven_early_pair D hz ht₀ hts hbud htail hrate
    exact ⟨e, b, A, B, H, (mul_le_mul_iff_of_pos_right hz.pos).mp (h.trans hc)⟩
  have hu := hx.pos
  have hv := hy.pos
  by_cases h : r * u ≤ windowMass P u (s - v) + windowMass P u s
  · exact hpair hx (t := s - v) (by linarith) (by linarith) (by linarith) (by linarith) h
  · apply hpair hy (t := s - u) (by linarith) (by linarith) (by linarith) (by linarith)
    unfold windowMass at h ⊢
    rw [show s - v - u = s - u - v by linarith] at h
    linarith only [h, hp]

/-- A retained prefix below the earlier ramp gives rate four sevenths.
Only a quotient of order seven has this much capacity. -/
theorem seven_early_windows_full (D : SevenEarlyData U S P a s)
    (hx : IsActualPeriod U S x u) (hy : IsActualPeriod U S y v)
    (huv : u ≤ v) (hs : u + v ≤ s) (hb : 4 * s - 1 ≤ u + v + u)
    (hp : P (s - u - v) ≤ (2 * s - 1 / 6) / 7 - 2 / 7 * (u + v)) :
    ∃ e b A B, SevenEarlySat D e b A B (1 - 2 * s) ∧ e = 7 := by
  obtain ⟨e, b, A, B, H, hc⟩ := seven_early_interleaved D hx hy huv hs hb
    (ell := 1 - 2 * s) (r := 4 / 7) (by linarith [hx.pos]) (by norm_num) (by linarith [D.hm])
  have he := H.he
  have he' : (0 : ℝ) < e := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * e)] at hc
  have : e ≤ 7 := by exact_mod_cast (show (e : ℝ) ≤ 7 by linarith)
  exact ⟨e, b, A, B, H, by omega⟩

/-- The extra budget improves the common tail height. The larger
retained-prefix coefficient also bounds the quotient order. -/
theorem seven_early_windows (D : SevenEarlyData U S P a s)
    (hx : IsActualPeriod U S x u) (hy : IsActualPeriod U S y v)
    (huv : u ≤ v) (hs : u + v ≤ s) (hb : 4 * s - 1 ≤ u + v + u)
    (ha : a ≤ u) (ht : 4 * s - 1 ≤ u + v + u / 2 + 3 * a / 4) {β : ℝ}
    (hβ : β = 151 / 600 ∨ β = 1 / 4)
    (hp : P (s - u - v) < (2 * s - 1 / 6) / 7 - β * (u + v)) :
    ∃ e b A B, SevenEarlySat D e b A B
      (2 * s - max 0 (min (3 * a / 4) (4 * s - 1 - 5 * a / 2))) ∧ (β = 1 / 4 ∨ e ≤ 150) := by
  let ell := 2 * s - max 0 (min (3 * a / 4) (4 * s - 1 - 5 * a / 2))
  have htail : 2 * s - u - v - u / 2 ≤ 1 - ell := by
    have h : 4 * s - 1 - u - v - u / 2 ≤ max 0 (min (3 * a / 4) (4 * s - 1 - 5 * a / 2)) :=
      le_max_of_le_right (le_min (by linarith) (by linarith))
    unfold ell
    linarith
  let r := 2 * (P s - P (s - u - v)) / (u + v)
  have hpos := add_pos hx.pos hy.pos
  have hr : 2 * β < r := (lt_div_iff₀ hpos).mpr (by linarith [D.hm])
  have hhalf : 1 / 2 < r := by rcases hβ with h | h <;> linarith
  obtain ⟨e, b, A, B, H, hc⟩ := seven_early_interleaved D hx hy huv hs hb htail hhalf
    (div_mul_cancel₀ _ hpos.ne').le
  refine ⟨e, b, A, B, H, ?_⟩
  rcases hβ with rfl | h
  · have he := H.he
    have he' : (0 : ℝ) < e := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * e)] at hc
    have h := mul_lt_mul_of_pos_right hr (by linarith : (0 : ℝ) < 2 * e)
    right
    exact_mod_cast (show (e : ℝ) ≤ 150 by linarith)
  · exact Or.inl h

end Erdos361.Reciprocal
