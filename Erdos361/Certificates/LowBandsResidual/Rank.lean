module

public import Erdos361.Certificates.BandsScalar.ProfileSound
public import Erdos361.Certificates.BandsScalar.Rank

/-! # Quotient ranks with the even saving

A pure word of arity `h` that misses its target at an order `d` has at most
`1 + (d - 2 - ν)/h` labels, where `ν = 2` when `h` and `d` are both even. The cap at an
arity is checked once at each breakpoint of the profile: the rank bound at a larger arity
implies the rank bound at the breakpoint. Small orders are scanned completely. Large
orders are scanned up to the point beyond which the plain reciprocal tail is below the
cap. -/

@[expose] public section

namespace Erdos361.Certificates.LowBandsResidual

open Erdos361.Certificates.BandsScalar

/-- The saving from the two reflection fixed points for an even arity at an even order. -/
def evenSaving (h d : ℕ) : ℕ := cond (Nat.beq (h % 2) 0 && Nat.beq (d % 2) 0) 2 0

/-- The largest label count allowed by the rank bound with the even saving. -/
def rankCap (h d : ℕ) : ℕ := Nat.add 1 (Nat.div (Nat.sub (Nat.sub d 2) (evenSaving h d)) h)

/-- Check one order by cross multiplication, or discard an order dividing the modulus. -/
def capTest (m i : ℕ) (v : NQ) (d : ℕ) : Bool :=
  Nat.beq (Nat.mod m d) 0 || Nat.ble (Nat.mul (rankCap i d) v.den) (Nat.mul d v.num)

/-- Every order from two up to the threshold. -/
def smallCapOK (m small i : ℕ) (v : NQ) : Bool := scan 2 small (capTest m i v)

/-- The order beyond which the reciprocal tail is below the cap. -/
def tailStart (i : ℕ) (v : NQ) : ℕ :=
  Nat.add (Nat.div (Nat.mul (Nat.sub i 2) v.den) (Nat.sub (Nat.mul i v.num) v.den)) 1

/-- Every order from the threshold: a scan up to the tail, and the tail inequality. -/
def largeCapOK (m small i : ℕ) (v : NQ) : Bool :=
  let stop := tailStart i v
  Nat.ble v.den (Nat.mul i v.num) &&
    Nat.ble (Nat.mul (Nat.add stop (Nat.sub i 2)) v.den) (Nat.mul (Nat.mul i stop) v.num) &&
    scan small stop (capTest m i v)

/-- Check the caps at every later breakpoint. -/
def capChangesOK (m small : ℕ) : List Change → Bool
  | [] => true
  | (i, u) :: xs => smallCapOK m small i u.1 && largeCapOK m small i u.2 &&
    capChangesOK m small xs

/-- Check the caps at every breakpoint of a profile. -/
def capsOK (m small : ℕ) (p : Profile) : Bool :=
  smallCapOK m small p.index p.initial.1 && largeCapOK m small p.index p.initial.2 &&
    capChangesOK m small p.changes

/-- The even saving is two exactly when both arguments are even. -/
theorem evenSaving_eq (h d : ℕ) :
    evenSaving h d = if h % 2 = 0 ∧ d % 2 = 0 then 2 else 0 := by
  unfold evenSaving
  by_cases hh : h % 2 = 0 <;> by_cases hd : d % 2 = 0 <;> simp [hh, hd]

/-- The rank bound at an arity implies the rank bound at every smaller arity. -/
theorem rank_mono {i h j d : ℕ} (hi : i ≤ h) (hd : 4 ≤ d)
    (hr : h * (j - 1) + 2 + evenSaving h d ≤ d) :
    i * (j - 1) + 2 + evenSaving i d ≤ d := by
  have hmul : i * (j - 1) ≤ h * (j - 1) := Nat.mul_le_mul_right _ hi
  rw [evenSaving_eq] at hr ⊢
  split_ifs at hr ⊢ with hiv hhv hhv <;> try omega
  have hhi : i + 1 ≤ h := by omega
  have hstep : (i + 1) * (j - 1) ≤ h * (j - 1) := Nat.mul_le_mul_right _ hhi
  rw [Nat.add_mul, Nat.one_mul] at hstep
  rcases (by omega : j - 1 = 0 ∨ j - 1 = 1 ∨ 2 ≤ j - 1) with h0 | h1 | h2
  · rw [h0] at hmul ⊢
    omega
  · rw [h1] at hstep hr ⊢
    omega
  · omega

/-- A passing test bounds the ratio at an order outside the modulus. -/
private theorem capTest_sound {m i d j : ℕ} {v : NQ} (h : capTest m i v d = true)
    (hm : ¬ d ∣ m) (hi : 0 < i) (hj : 1 ≤ j) (hr : i * (j - 1) + 2 + evenSaving i d ≤ d) :
    j * v.den ≤ d * v.num := by
  simp only [capTest, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  rcases h with hd | h
  · exact absurd (Nat.dvd_of_mod_eq_zero hd) hm
  have hle : j - 1 ≤ (d - 2 - evenSaving i d) / i :=
    (Nat.le_div_iff_mul_le hi).mpr (by rw [Nat.mul_comm]; omega)
  have hjr : j ≤ rankCap i d := by
    have hcap : rankCap i d = 1 + (d - 2 - evenSaving i d) / i := rfl
    omega
  exact (Nat.mul_le_mul_right _ hjr).trans h

/-- Cross multiplication gives the real inequality. -/
private theorem ratio_le_real {j d : ℕ} {v : NQ} (hd : 0 < d) (h : j * v.den ≤ d * v.num) :
    (j : ℝ) / d ≤ real v := by
  simp only [real, NQ.val, Rat.cast_div, Rat.cast_natCast]
  rw [div_le_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast v.den_pos)]
  exact_mod_cast h.trans_eq (Nat.mul_comm _ _)

/-- A passing small scan bounds every small order. -/
theorem smallCapOK_sound {m small i d j : ℕ} {v : NQ} (h : smallCapOK m small i v = true)
    (hm : ¬ d ∣ m) (hi : 0 < i) (hd : 2 ≤ d) (hds : d < small) (hj : 1 ≤ j)
    (hr : i * (j - 1) + 2 + evenSaving i d ≤ d) : (j : ℝ) / d ≤ real v :=
  ratio_le_real (by omega) (capTest_sound (scan_sound h hd hds) hm hi hj hr)

/-- A passing large check bounds every order from the threshold on. -/
theorem largeCapOK_sound {m small i d j : ℕ} {v : NQ} (h : largeCapOK m small i v = true)
    (hm : ¬ d ∣ m) (hi : 2 ≤ i) (hds : small ≤ d) (hj : 1 ≤ j)
    (hr : i * (j - 1) + 2 + evenSaving i d ≤ d) : (j : ℝ) / d ≤ real v := by
  have hd : 0 < d := by omega
  let stop := tailStart i v
  have hh : v.den ≤ i * v.num ∧ (stop + (i - 2)) * v.den ≤ i * stop * v.num ∧
      scan small stop (capTest m i v) = true := by
    simpa only [largeCapOK, stop, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.add_eq,
      Nat.sub_eq, and_assoc] using h
  obtain ⟨hv, htail, hscan⟩ := hh
  apply ratio_le_real hd
  rcases lt_or_ge d stop with hl | hl
  · exact capTest_sound (scan_sound hscan hds hl) hm (by omega) hj hr
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hl
  have hij : i * j ≤ stop + e + (i - 2) := by
    have h₁ : i * (j - 1) + i = i * j := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hj]
    omega
  have hbound : (stop + e + (i - 2)) * v.den ≤ i * (stop + e) * v.num := by
    have he : e * v.den ≤ e * (i * v.num) := Nat.mul_le_mul_left _ hv
    calc (stop + e + (i - 2)) * v.den = (stop + (i - 2)) * v.den + e * v.den := by ring
      _ ≤ i * stop * v.num + e * (i * v.num) := Nat.add_le_add htail he
      _ = i * (stop + e) * v.num := by ring
  have hmul : i * (j * v.den) ≤ i * ((stop + e) * v.num) := by
    calc i * (j * v.den) = (i * j) * v.den := (Nat.mul_assoc _ _ _).symm
      _ ≤ (stop + e + (i - 2)) * v.den := Nat.mul_le_mul_right _ hij
      _ ≤ i * (stop + e) * v.num := hbound
      _ = i * ((stop + e) * v.num) := Nat.mul_assoc _ _ _
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- The caps at the breakpoint in force bound every rank at a larger arity. -/
private theorem caps_lookup {m small h j d i : ℕ} {v : Cap} {cs : List Change}
    (hi : 2 ≤ i) (hih : i ≤ h) (hd : 4 ≤ d) (hm : ¬ d ∣ m) (hj : 1 ≤ j)
    (hr : h * (j - 1) + 2 + evenSaving h d ≤ d)
    (hv : smallCapOK m small i v.1 = true ∧ largeCapOK m small i v.2 = true)
    (hc : changesOK i v cs = true) (hok : capChangesOK m small cs = true) :
    (d < small → (j : ℝ) / d ≤ real (lookup v cs h).1) ∧
      (small ≤ d → (j : ℝ) / d ≤ real (lookup v cs h).2) := by
  induction cs generalizing i v with
  | nil =>
    have hr' := rank_mono hih hd hr
    exact ⟨fun hs => smallCapOK_sound hv.1 hm (by omega) (by omega) hs hj hr',
      fun hs => largeCapOK_sound hv.2 hm hi hs hj hr'⟩
  | cons x xs ih =>
    rcases x with ⟨a, u⟩
    simp only [changesOK, Bool.and_eq_true, Nat.blt_eq] at hc
    simp only [capChangesOK, Bool.and_eq_true] at hok
    simp only [lookup, Nat.blt_eq]
    split <;> rename_i ha
    · have hr' := rank_mono hih hd hr
      exact ⟨fun hs => smallCapOK_sound hv.1 hm (by omega) (by omega) hs hj hr',
        fun hs => largeCapOK_sound hv.2 hm hi hs hj hr'⟩
    · exact ih (by omega) (by omega) hok.1 hc.2 hok.2

/-- Every rank at an arity from the band index is bounded by the profile at that arity: by
the small cap below the threshold and by the large cap from it. -/
theorem capsOK_sound {p : Profile} {m small h j d : ℕ} (hp : profileOK p = true)
    (hok : capsOK m small p = true) (hk : 2 ≤ p.index) (hh : p.index ≤ h) (hd : 4 ≤ d) (hm : ¬ d ∣ m) (hj : 1 ≤ j)
    (hr : h * (j - 1) + 2 + evenSaving h d ≤ d) :
    (d < small → (j : ℝ) / d ≤ profileSmall p h) ∧
      (small ≤ d → (j : ℝ) / d ≤ profileLarge p h) := by
  simp only [capsOK, Bool.and_eq_true] at hok
  simp only [profileOK, Bool.and_eq_true] at hp
  have hb := caps_lookup hk hh hd hm hj hr hok.1 hp.2 hok.2
  simpa only [profileSmall, profileLarge, Profile.atArity, Nat.blt_eq,
    ite_eq_right (Nat.not_lt.mpr hh)] using hb

/-! ## Top caps without the saving -/

/-- The Kneser bound on the labels at arity `i` and order `d`, without the even saving. -/
def plainRankCap (i d : ℕ) : ℕ := Nat.add 1 (Nat.div (Nat.sub d 2) i)

/-- The plain cap holds at an order, or the order divides the modulus. -/
def plainCapTest (m i : ℕ) (v : NQ) (d : ℕ) : Bool :=
  Nat.beq (Nat.mod m d) 0 || Nat.ble (Nat.mul (plainRankCap i d) v.den) (Nat.mul d v.num)

/-- Every order from `top` on: a scan up to the tail, and the tail inequality. -/
def topCapOK (m top i : ℕ) (v : NQ) : Bool :=
  let stop := tailStart i v
  Nat.ble v.den (Nat.mul i v.num) &&
    Nat.ble (Nat.mul (Nat.add stop (Nat.sub i 2)) v.den) (Nat.mul (Nat.mul i stop) v.num) &&
    scan top stop (plainCapTest m i v)

/-- A passing plain test bounds the ratio at an order outside the modulus. -/
private theorem plainCapTest_sound {m i d j : ℕ} {v : NQ} (h : plainCapTest m i v d = true)
    (hm : ¬ d ∣ m) (hi : 0 < i) (hj : 1 ≤ j) (hr : i * (j - 1) + 2 ≤ d) :
    j * v.den ≤ d * v.num := by
  simp only [plainCapTest, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  rcases h with hd | h
  · exact absurd (Nat.dvd_of_mod_eq_zero hd) hm
  have hle : j - 1 ≤ (d - 2) / i :=
    (Nat.le_div_iff_mul_le hi).mpr (by rw [Nat.mul_comm]; omega)
  have hjr : j ≤ plainRankCap i d := by
    have hcap : plainRankCap i d = 1 + (d - 2) / i := rfl
    omega
  exact (Nat.mul_le_mul_right _ hjr).trans h

/-- A passing top check bounds every order from `top` on by the plain rank. -/
theorem topCapOK_sound {m top i d j : ℕ} {v : NQ} (h : topCapOK m top i v = true)
    (hm : ¬ d ∣ m) (hi : 2 ≤ i) (hds : top ≤ d) (hj : 1 ≤ j)
    (hr : i * (j - 1) + 2 ≤ d) : (j : ℝ) / d ≤ real v := by
  have hd : 0 < d := by omega
  let stop := tailStart i v
  have hh : v.den ≤ i * v.num ∧ (stop + (i - 2)) * v.den ≤ i * stop * v.num ∧
      scan top stop (plainCapTest m i v) = true := by
    simpa only [topCapOK, stop, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.add_eq,
      Nat.sub_eq, and_assoc] using h
  obtain ⟨hv, htail, hscan⟩ := hh
  apply ratio_le_real hd
  rcases lt_or_ge d stop with hl | hl
  · exact plainCapTest_sound (scan_sound hscan hds hl) hm (by omega) hj hr
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hl
  have hij : i * j ≤ stop + e + (i - 2) := by
    have h₁ : i * (j - 1) + i = i * j := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hj]
    omega
  have hbound : (stop + e + (i - 2)) * v.den ≤ i * (stop + e) * v.num := by
    have he : e * v.den ≤ e * (i * v.num) := Nat.mul_le_mul_left _ hv
    calc (stop + e + (i - 2)) * v.den = (stop + (i - 2)) * v.den + e * v.den := by ring
      _ ≤ i * stop * v.num + e * (i * v.num) := Nat.add_le_add htail he
      _ = i * (stop + e) * v.num := by ring
  have hmul : i * (j * v.den) ≤ i * ((stop + e) * v.num) := by
    calc i * (j * v.den) = (i * j) * v.den := (Nat.mul_assoc _ _ _).symm
      _ ≤ (stop + e + (i - 2)) * v.den := Nat.mul_le_mul_right _ hij
      _ ≤ i * (stop + e) * v.num := hbound
      _ = i * ((stop + e) * v.num) := Nat.mul_assoc _ _ _
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

end Erdos361.Certificates.LowBandsResidual
