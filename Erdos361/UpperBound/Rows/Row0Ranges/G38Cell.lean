module

public import Erdos361.UpperBound.Rows.Row0Ranges.G38Mixed
public import Erdos361.UpperBound.Rows.Row25.HighDonorRows
public import Erdos361.UpperBound.Rows.Row25.HighPureRows

/-! # Exact rational comparisons on a G38 scale interval -/

@[expose] public section

namespace Erdos361.Row0Ranges

open Certificates.Row25High

/-- Upper bounds for the second window, the two lowest prefixes and the donor
of parameter at least three, together with the arity for the second window. -/
structure G38Cell where
  lo : ℚ
  hi : ℚ
  second : ℚ
  short : ℚ
  last : ℚ
  large : ℚ
  arity : ℕ

namespace G38Cell

def box (c : G38Cell) : Cell :=
  ⟨7 / 30, 7 / 30, c.lo * (30 / 7), c.hi * (30 / 7), 5, .empty⟩

def width (c : G38Cell) : ℚ := 7 / 30 - 4 * c.lo

def trim (c : G38Cell) : ℚ := max 0 (7 / 30 - 2 * c.lo - (1 + c.lo) / c.arity)

def pair (c : G38Cell) : ℚ := min (c.hi / 5 + c.second) (max (c.hi / 3) (1 / 15 - c.lo))

def mixed (c : G38Cell) : ℚ := max (67 * c.hi / 64) (67 * c.lo / 64 + 1 / 6 - 3 * c.lo)

def smallOK (c : G38Cell) : Prop :=
  27 * c.hi / 49 + c.short ≤ 1 / 30 ∨ 1 / 20 < c.lo ∧ 9 * c.hi / 17 + c.short ≤ 1 / 30

def growingOK (c : G38Cell) : Prop :=
  c.pair + c.hi / 4 + 3 * c.large / 4 + c.last / 4 ≤ 1 / 30 ∨
  c.hi / 5 + 3 * c.second / 4 + c.mixed / 4 + c.large ≤ 1 / 30

/-- Above order 255 the rank sum has relative inflation at most 3/256. The
two alternatives weight the rank of the short prefix by its host width. -/
def continuousOK (c : G38Cell) : Prop :=
  (c.hi ≤ 4 * c.width ∧
    c.pair + 259 * c.hi / 1024 + (1 - c.hi / (4 * c.width)) * c.short ≤ 1 / 30) ∨
  (4 * c.width ≤ c.hi ∧ c.pair + c.hi / 4 + 3 * c.width / 256 ≤ 1 / 30) ∨
  c.pair + c.hi / 4 + c.short ≤ 1 / 30

def topRank (e b : ℕ) : ℕ := min ((e + 3 - b) / 4) ((e + 2 - (2 - e % 2)) / 4)

def shortRank (e : ℕ) : ℕ :=
  ((Finset.range (e + 1)).filter (fun q => 0 < q ∧ q ∣ e ∧ ¬ q ∣ 60060)).sup
    (fun q => (e / q) * (1 + (q - 2) / 9))

/-- Maximal pairs of top and short densities over orders 64 through 255. -/
def rankHull : List (ℚ × ℚ) :=
  [(1 / 4, 3 / 64), (21 / 85, 4 / 85), (20 / 81, 4 / 81),
    (18 / 73, 4 / 73), (17 / 69, 4 / 69), (21 / 86, 5 / 86),
    (10 / 41, 5 / 82), (9 / 37, 5 / 74), (7 / 29, 2 / 29),
    (20 / 83, 6 / 83), (19 / 79, 6 / 79), (6 / 25, 2 / 25),
    (17 / 71, 6 / 71), (16 / 67, 6 / 67), (9 / 38, 7 / 76),
    (17 / 72, 7 / 72), (4 / 17, 7 / 68), (15 / 64, 7 / 64),
    (17 / 73, 8 / 73), (16 / 69, 8 / 69), (17 / 74, 9 / 74),
    (5 / 22, 1 / 8), (7 / 31, 4 / 31), (13 / 58, 15 / 116),
    (17 / 76, 5 / 38), (32 / 145, 4 / 29)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private theorem rankHull_covers : ∀ E : Fin 256, 64 ≤ E.val → ¬ E.val ∣ 60060 →
    ∀ B : Fin 64, B.val ≤ shortRank E → B.val ≤ topRank E B →
    (rankHull.any fun p => decide (min (1 / 4 : ℚ) ((topRank E B : ℚ) / E.val) ≤ p.1 ∧
      (B.val : ℚ) / E.val ≤ p.2)) = true := by decide +kernel

/-- Each fixed-order pair lies below a member of the same rational list. -/
def finiteOK (c : G38Cell) : Prop :=
  (rankHull.all fun p => decide
    (c.pair + p.1 * c.hi + min c.short (p.2 * c.width) ≤ 1 / 30)) = true

def valid (c : G38Cell) : Prop :=
  2 / 45 ≤ c.lo ∧ c.lo ≤ c.hi ∧ c.hi ≤ 7 / 125 ∧
  pureOK c.box 2 c.arity c.trim c.second = true ∧ donorOK c.box 3 c.short = true ∧
  (7 / 150 ≤ c.lo ∧ 0 ≤ c.last ∨ c.hi ≤ 7 / 150 ∧ donorOK c.box 4 c.last = true) ∧
  c.width / 8 ≤ c.large ∧
  (donorTypes.all fun dk => decide (dk.2 < 3) || donorTypeOK c.box 3 dk.1 dk.2 c.large) = true ∧
  c.smallOK ∧ c.growingOK ∧ c.continuousOK ∧ c.finiteOK

instance (c : G38Cell) : Decidable c.valid := by
  unfold valid smallOK growingOK continuousOK finiteOK
  infer_instance

private theorem short_le {e b : ℕ}
    (h : ∃ q : ℕ, q ∣ e ∧ 0 < q ∧ ¬ q ∣ 60060 ∧ b ≤ (e / q) * (1 + (q - 2) / 9))
    (he : 0 < e) : b ≤ shortRank e := by
  obtain ⟨q, hd, hq, hnd, hb⟩ := h
  refine hb.trans (Finset.le_sup (f := fun q => (e / q) * (1 + (q - 2) / 9)) ?_)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Nat.le_of_dvd he hd; omega), hq, hd, hnd⟩

theorem fixed_le {c : G38Cell} {P : ℝ → ℝ} {a : ℝ} {e r b : ℕ}
    (hl : (c.lo : ℝ) ≤ a) (hu : a ≤ (c.hi : ℝ)) (ha : 0 ≤ a)
    (hlo : c.hi ≤ 7 / 125) (hlu : c.lo ≤ c.hi)
    (H : G38MixedBounds a P e r b) (hcont : c.continuousOK) (hfin : c.finiteOK)
    (htop : windowMass P a (7 / 30) ≤ a / 4) (hshort : P (7 / 30 - 3 * a) ≤ (c.short : ℝ)) :
    (c.pair : ℝ) + windowMass P a (7 / 30) + P (7 / 30 - 3 * a) ≤ 1 / 30 := by
  let m := windowMass P a (7 / 30)
  let p := P (7 / 30 - 3 * a)
  change (c.pair : ℝ) + m + p ≤ 1 / 30
  have hu₀ := ha.trans hu
  have he₀ : 0 < e := by have := H.floor; omega
  have he : (0 : ℝ) < e := Nat.cast_pos.mpr he₀
  have hW : 0 < (c.width : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr (hlu.trans hlo)
    push_cast [width] at h ⊢
    linarith
  have hW' : 7 / 30 - 4 * a ≤ (c.width : ℝ) := by push_cast [width]; linarith
  have hm : m ≤ (r : ℝ) * c.hi / e :=
    (le_div_iff₀ he).mpr (H.top.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg r)))
  have hp : p * e ≤ b * (c.width : ℝ) :=
    H.prefix.trans (mul_le_mul_of_nonneg_left hW' (Nat.cast_nonneg b))
  have hm' : m ≤ (c.hi : ℝ) / 4 := by dsimp [m]; linarith
  have hp' : p ≤ (c.short : ℝ) := hshort
  by_cases hs : e < 256
  · have hr : r ≤ topRank e b := by
      have h₁ := H.full
      have h₂ := H.half
      unfold topRank
      omega
    have hb₆₄ : b < 64 := by have := H.full; have := H.nested; omega
    obtain ⟨R, hmem, hR⟩ := List.any_eq_true.mp (rankHull_covers ⟨e, hs⟩ H.floor H.omits
      ⟨b, hb₆₄⟩ (short_le H.short he₀) (H.nested.trans hr))
    have hRank : min (1 / 4 : ℚ) ((topRank e b : ℚ) / e) ≤ R.1 ∧ (b : ℚ) / e ≤ R.2 :=
      of_decide_eq_true hR
    have h₁ := (Rat.cast_le (K := ℝ)).mpr hRank.1
    have h₂ := (Rat.cast_le (K := ℝ)).mpr hRank.2
    have hf : c.pair + R.1 * c.hi + min c.short (R.2 * c.width) ≤ 1 / 30 :=
      of_decide_eq_true (List.all_eq_true.mp hfin R hmem)
    have hh := (Rat.cast_le (K := ℝ)).mpr hf
    push_cast at hh h₁ h₂
    have hmc : m ≤ min (1 / 4 : ℝ) ((topRank e b : ℝ) / e) * c.hi := by
      rw [min_mul_of_nonneg _ _ hu₀]
      apply le_min (by linarith only [hm'])
      rw [div_mul_eq_mul_div]
      exact hm.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hu₀) he.le)
    have hpc : p ≤ ((b : ℝ) / e) * c.width := by rw [div_mul_eq_mul_div]; exact (le_div_iff₀ he).mpr hp
    exact (add_le_add (add_le_add le_rfl (hmc.trans (mul_le_mul_of_nonneg_right h₁ hu₀)))
      (le_min hp' (hpc.trans (mul_le_mul_of_nonneg_right h₂ hW.le)))).trans hh
  have he₂ : (256 : ℝ) ≤ e := by exact_mod_cast (show 256 ≤ e by omega)
  have hrank : (4 : ℝ) * r + b ≤ e + 3 := by exact_mod_cast H.full
  have hbound : 4 * m + ((b : ℝ) / e) * c.hi ≤ (259 / 256 : ℝ) * c.hi := by
    have hratio : (4 * (r : ℝ) + b) / e ≤ 259 / 256 := (div_le_iff₀ he).mpr (by linarith)
    calc 4 * m + ((b : ℝ) / e) * c.hi ≤ 4 * ((r : ℝ) * c.hi / e) + ((b : ℝ) / e) * c.hi := by linarith
         _ = ((4 * (r : ℝ) + b) / e) * c.hi := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hratio hu₀
  have hpW : p ≤ ((b : ℝ) / e) * c.width := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ he).mpr hp
  rcases hcont with ⟨hside, h⟩ | ⟨hside, h⟩ | h
  · have hh := (Rat.cast_le (K := ℝ)).mpr h
    have hside' := (Rat.cast_le (K := ℝ)).mpr hside
    push_cast at hh hside'
    have hweight : 0 ≤ 1 - (c.hi : ℝ) / (4 * c.width) := by
      have := (div_le_one (by positivity : 0 < 4 * (c.width : ℝ))).mpr hside'
      linarith
    have hpay := mul_le_mul_of_nonneg_left hpW (div_nonneg hu₀ (by positivity : 0 ≤ 4 * (c.width : ℝ)))
    have hid : ((c.hi : ℝ) / (4 * c.width)) * (((b : ℝ) / e) * c.width) =
        ((b : ℝ) / e) * c.hi / 4 := by field_simp [hW.ne']
    rw [hid] at hpay
    nlinarith only [hh, hbound, hpay, mul_le_mul_of_nonneg_left hp' hweight]
  · have hh := (Rat.cast_le (K := ℝ)).mpr h
    have hside' := (Rat.cast_le (K := ℝ)).mpr hside
    push_cast at hh hside'
    rcases le_or_gt ((b : ℝ) / e) (3 / 256) with hz | hz
    · linarith only [hh, hm', hpW, mul_le_mul_of_nonneg_right hz hW.le]
    · nlinarith only [hh, hbound, hpW, mul_nonneg (sub_nonneg.mpr hz.le) (sub_nonneg.mpr hside')]
  · have hh := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hh
    linarith only [hh, hm', hp']

end G38Cell

end Erdos361.Row0Ranges
