module

public import Erdos361.UpperBound.Rows.Row20.Small
import Erdos361.UpperBound.Rows.T6.ShiftedStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Reverse-window cells on the second small minimum range -/

@[expose] public section

open Filter

namespace Erdos361.Row20

open Shared

/-- The tripled-pair cap for the second small-minimum phase, under excess at the fixed
join and at the order-eleven counting cutoff. -/
def SmallMeshTripledAt (s : ℝ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
    1 / 135 ≤ a → a ≤ shortStart → ramp s < P s → benchmark < P anchor →
    ∀ u v : ℝ, 0 ≤ u → u ≤ anchor → 0 ≤ v → v ≤ anchor → 3 * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v ≤ 3 * a / 8

/-- The pure sixfold cap for an unpaired reverse window. -/
def SmallMeshSixfold : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
    1 / 135 ≤ a → a ≤ shortStart → benchmark < P anchor →
    ∀ t : ℝ, 0 ≤ t → t ≤ anchor → 6 * t ≤ 1 + a → windowMass P a t ≤ 2 * a / 11

/-- The two projected gates needed by the small-minimum mesh at a given cutoff. -/
structure SmallMeshGatesAt (s : ℝ) : Prop where
  /-- The tripled-pair cap. -/
  tripled : SmallMeshTripledAt s
  /-- The pure sixfold cap for an unpaired center. -/
  sixfold : SmallMeshSixfold

/-- The exact rate for `k` reversed windows, with the pure sixfold cap at an odd center. -/
noncomputable def smallMeshRate (k : ℕ) : ℝ :=
  3 * (k : ℝ) / 16 - (3 / 16 - 2 / 11) * (k % 2 : ℕ)

private theorem reversedWindowCharge {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a d : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a) {k : ℕ} (hk : 0 < k)
    (hd₀ : 0 ≤ d) (hd₁ : d ≤ anchor) (hbudget : 3 * (2 * (anchor - d) - ((k : ℝ) - 1) * a) ≤ 1 + a)
    (htripled : ∀ u v : ℝ, 0 ≤ u → u ≤ anchor → 0 ≤ v → v ≤ anchor → 3 * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v ≤ 3 * a / 8)
    (hsixfold : ∀ t : ℝ, 0 ≤ t → t ≤ anchor → 6 * t ≤ 1 + a → windowMass P a t ≤ 2 * a / 11) :
    P (anchor - d) - P (anchor - d - (k : ℝ) * a) ≤ smallMeshRate k * a := by
  let t := anchor - d
  let f (i : ℕ) := windowMass P a (t - (i : ℝ) * a)
  let fee (i : ℕ) : ℝ := if k % 2 = 1 ∧ i = k / 2 then a / 88 else 0
  have ht₀ : 0 ≤ t := sub_nonneg.mpr hd₁
  have hta : t ≤ anchor := sub_le_self _ hd₀
  have ht3 : 3 * t ≤ 1 := by
    have h : anchor ≤ 1 / 3 := by norm_num [anchor]
    linarith
  have gate (u v : ℝ) (hu : 0 ≤ u) (hut : u ≤ t) (hv : 0 ≤ v) (hvt : v ≤ t)
      (hb : (3 : ℝ) * (u + v) ≤ 1 + a) :
      windowMass P a u + windowMass P a v ≤ (3 / 8) * a := by
    have h := htripled u v hu (hut.trans hta) hv (hvt.trans hta) hb
    linarith
  have hpair (i : ℕ) (hi : i ∈ Finset.range k) : f i + f (k - 1 - i) ≤ 3 * a / 8 - fee i := by
    have hi' := Finset.mem_range.mp hi
    have hcast : ((k - 1 - i : ℕ) : ℝ) = (k : ℝ) - 1 - i := by
      rw [Nat.cast_sub (show i ≤ k - 1 by omega), Nat.cast_sub hk, Nat.cast_one]
    have hsum : (t - (i : ℝ) * a) + (t - ((k - 1 - i : ℕ) : ℝ) * a) = 2 * t - ((k : ℝ) - 1) * a := by
      rw [hcast]
      ring
    by_cases hcenter : k % 2 = 1 ∧ i = k / 2
    · have hr : k - 1 - i = i := by omega
      have hbudget₆ : 6 * (t - (i : ℝ) * a) ≤ 1 + a := by
        rw [hr] at hsum
        change 3 * (2 * t - ((k : ℝ) - 1) * a) ≤ 1 + a at hbudget
        linarith
      have htop : t - (i : ℝ) * a ≤ anchor :=
        (sub_le_self _ (mul_nonneg (Nat.cast_nonneg i) ha.le)).trans hta
      have hcap : f i ≤ 2 * a / 11 := by
        by_cases hpos : 0 ≤ t - (i : ℝ) * a
        · exact hsixfold _ hpos htop hbudget₆
        · unfold f windowMass
          rw [profile_of_nonpos hP.toIsProfile (le_of_not_ge hpos),
            profile_of_nonpos hP.toIsProfile (by linarith : t - (i : ℝ) * a - a ≤ 0)]
          linarith
      have hfee : fee i = a / 88 := by simp [fee, hcenter]
      rw [hr, hfee]
      linarith only [hcap]
    · have hbud : 3 * ((t - (i : ℝ) * a) + (t - ((k - 1 - i : ℕ) : ℝ) * a)) ≤ 1 + a := by
        rwa [hsum]
      have hzero : (t - (i : ℝ) * a) + (t - ((k - 1 - i : ℕ) : ℝ) * a) -
          (1 + a) / ((3 : ℕ) : ℝ) ≤ 0 := by
        linarith
      have hzero' : (t - ((k - 1 - i : ℕ) : ℝ) * a) + (t - (i : ℝ) * a) -
          (1 + a) / ((3 : ℕ) : ℝ) ≤ 0 := by
        linarith
      have hcap : f i + f (k - 1 - i) ≤ (3 / 8) * a := by
        rcases le_total i (k - 1 - i) with h | h
        · have hh := T6.shiftedPairGap hP ha (h := 3) (by decide) h ht₀ ht3 gate
          rw [max_eq_left hzero, zero_div, add_zero] at hh
          exact hh
        · have hh := T6.shiftedPairGap hP ha (h := 3) (by decide) h ht₀ ht3 gate
          rw [max_eq_left hzero', zero_div, add_zero] at hh
          rw [add_comm]
          exact hh
      simp only [fee, hcenter, ↓reduceIte, sub_zero]
      linarith
  have hs := Finset.sum_le_sum hpair
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at hs
  have hmass : (∑ i ∈ Finset.range k, f i) = P t - P (t - (k : ℝ) * a) :=
    sum_windowMass_range P a t k
  rw [hmass] at hs
  by_cases ho : k % 2 = 1
  · have hm : k / 2 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have hf : (∑ i ∈ Finset.range k, fee i) = a / 88 := by
      simp [fee, ho, hm]
    rw [hf] at hs
    norm_num [smallMeshRate, ho]
    dsimp [t] at hs
    linarith
  · have ho' : k % 2 = 0 := by omega
    have hf : (∑ i ∈ Finset.range k, fee i) = 0 := by simp [fee, ho]
    rw [hf] at hs
    norm_num [smallMeshRate, ho']
    dsimp [t] at hs
    linarith

/-- The top trim may be priced by site counting or by a centered shifted strip. -/
def SmallMeshTopPrice (a d price : ℝ) : Prop :=
  d ≤ price ∨ ∃ h j : ℕ, 2 ≤ h ∧
    let y := anchor - (1 - (j : ℝ) * a) / (h : ℝ)
    0 ≤ y ∧ y ≤ d ∧ 2 * y ≤ anchor ∧ y ≤ price ∧ d - y ≤ price

private theorem trimCharge {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a d price : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a)
    (hd₀ : 0 ≤ d) (hd₁ : d ≤ anchor) (hprice : SmallMeshTopPrice a d price) :
    P anchor - P (anchor - d) ≤ price := by
  rcases hprice with hsite | ⟨h, j, hh, hy⟩
  · have h := profile_sub_le hP.toIsProfile (sub_le_self anchor hd₀)
    linarith
  · let y := anchor - (1 - (j : ℝ) * a) / (h : ℝ)
    let ρ := max y (d - y)
    let c := (1 - (j : ℝ) * a) / (h : ℝ)
    obtain ⟨hy₀, hyd, hyS, hpy, hpd⟩ := hy
    change 0 ≤ y at hy₀
    change y ≤ d at hyd
    change 2 * y ≤ anchor at hyS
    change y ≤ price at hpy
    change d - y ≤ price at hpd
    have hcy : c = anchor - y := by dsimp [c, y]; ring
    have hρ : 0 ≤ ρ := hy₀.trans (le_max_left _ _)
    have hlo : 0 ≤ c - ρ := by
      have hmax : ρ ≤ c := max_le (by linarith) (by linarith)
      linarith
    have h := T6.shiftedCenteredStrip hP ha (j := j) hh hρ hlo
    change P (c + ρ) - P (c - ρ) ≤ ρ at h
    have h₀ := profile_monotone hP.toIsProfile (show c - ρ ≤ anchor - d by linarith [le_max_right y (d-y)])
    have h₁ := profile_monotone hP.toIsProfile (show anchor ≤ c + ρ by linarith [le_max_left y (d-y)])
    have hprice' : ρ ≤ price := max_le hpy hpd
    linarith

/-- A full scale-cell profile comparison from the projected gates and a residual cap. -/
theorem smallMeshCell_profile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a d price residual : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a)
    {k : ℕ} (hk : 0 < k) (hd₀ : 0 ≤ d) (hd₁ : d ≤ anchor)
    (hbudget : 3 * (2 * (anchor - d) - ((k : ℝ) - 1) * a) ≤ 1 + a)
    (hprice : SmallMeshTopPrice a d price) (hres : P (anchor - d - (k : ℝ) * a) ≤ residual)
    (htripled : ∀ u v : ℝ, 0 ≤ u → u ≤ anchor → 0 ≤ v → v ≤ anchor → 3 * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v ≤ 3 * a / 8)
    (hsixfold : ∀ t : ℝ, 0 ≤ t → t ≤ anchor → 6 * t ≤ 1 + a → windowMass P a t ≤ 2 * a / 11) :
    P anchor ≤ price + smallMeshRate k * a + residual := by
  linarith [trimCharge hP ha hd₀ hd₁ hprice, reversedWindowCharge hP ha hk hd₀ hd₁ hbudget htripled hsixfold]

/-- The exact scalar obligations of the scale cover. The residual in every chosen rule
uses the sparse bound at `1 / 30`. -/
def SmallMeshCover : Prop := ∀ a : ℝ, 1 / 135 ≤ a → a ≤ shortStart →
  ∃ (k : ℕ) (d price : ℝ), 0 < k ∧ 0 ≤ d ∧ d ≤ anchor ∧
    3 * (2 * (anchor - d) - ((k : ℝ) - 1) * a) ≤ 1 + a ∧ SmallMeshTopPrice a d price ∧
    anchor - d - (k : ℝ) * a ≤ 1 / 30 ∧
    price + smallMeshRate k * a + sparseScore (1 / 30) ≤ benchmark

/-- The checked mesh, the tripled-pair cap and the pure sixfold cap give the complete
second small-minimum scale interval. -/
theorem smallReverseWindowsAt_of_mesh {s : ℝ} (hs : left ≤ s) (hcover : SmallMeshCover)
    (htripled : SmallMeshTripledAt s) (hsixfold : SmallMeshSixfold) : SmallReverseWindowsAt s := by
  intro U S P a hP hS ha₀ ha₁ hex hexA hSparse
  obtain ⟨k, d, price, hk, hd₀, hd₁, hbud, hprice, hq, hscore⟩ := hcover a ha₀ ha₁
  have ha : 0 < a := by linarith
  have htrip := htripled U S P a hP hS ha₀ ha₁ hex hexA
  have hsix := hsixfold U S P a hP hS ha₀ ha₁ hexA
  have hb := (profile_monotone hP.toIsProfile hq).trans
    (hSparse (1 / 30) le_rfl ((by norm_num [left] : (1 / 30 : ℝ) ≤ left).trans hs))
  exact (smallMeshCell_profile_le hP ha hk hd₀ hd₁ hbud hprice hb htrip hsix).trans hscore

/-- One endpoint with its trim width and charged mass, all stored exactly. -/
structure SmallMeshEnd where
  scale : ℚ
  trim : ℚ
  price : ℚ

/-- A scale interval using a fixed number of windows and an optional shifted center. -/
structure SmallMeshPiece where
  lo : SmallMeshEnd
  hi : SmallMeshEnd
  windows : ℕ
  center : Option (ℕ × ℕ)

/-- The rational rate used in the endpoint calculation. -/
def exactMeshRate (k : ℕ) : ℚ := 3 * (k : ℚ) / 16 - (3 / 16 - 2 / 11) * (k % 2 : ℕ)

/-- The distance from the shifted center to the fixed join. -/
def exactMeshCenter (a : ℚ) (h j : ℕ) : ℚ := 921 / 3080 - (1 - (j : ℚ) * a) / (h : ℚ)

/-- Rational endpoint conditions for the site or centered strip charge. -/
def SmallMeshEnd.centerOK (e : SmallMeshEnd) (center : Option (ℕ × ℕ)) : Prop :=
  match center with
  | none => e.trim ≤ e.price
  | some (h, j) =>
    let y := exactMeshCenter e.scale h j
    2 ≤ h ∧ 0 ≤ y ∧ y ≤ e.trim ∧ 2 * y ≤ 921 / 3080 ∧ y ≤ e.price ∧ e.trim - y ≤ e.price

instance (e : SmallMeshEnd) (center : Option (ℕ × ℕ)) : Decidable (e.centerOK center) := by
  rcases center with _ | ⟨h, j⟩ <;> unfold SmallMeshEnd.centerOK <;> infer_instance

/-- The rational budget, trim, residual and score checks at an endpoint. -/
def SmallMeshEnd.Valid (e : SmallMeshEnd) (k : ℕ) (center : Option (ℕ × ℕ)) : Prop :=
  0 ≤ e.trim ∧ e.trim ≤ 921 / 3080 ∧
    3 * (2 * (921 / 3080 - e.trim) - ((k : ℚ) - 1) * e.scale) ≤ 1 + e.scale ∧
    e.centerOK center ∧ 921 / 3080 - e.trim - (k : ℚ) * e.scale ≤ 1 / 30 ∧
    e.price + exactMeshRate k * e.scale + 4 / 3719 ≤ 3 / 56

instance (e : SmallMeshEnd) (k : ℕ) (center : Option (ℕ × ℕ)) : Decidable (e.Valid k center) := by
  unfold SmallMeshEnd.Valid
  infer_instance

/-- The rational checker verifies the affine inequalities at the two endpoints. -/
def SmallMeshPiece.Valid (c : SmallMeshPiece) : Prop :=
  c.lo.scale < c.hi.scale ∧ 0 < c.windows ∧
    SmallMeshEnd.Valid c.lo c.windows c.center ∧ SmallMeshEnd.Valid c.hi c.windows c.center

instance (c : SmallMeshPiece) : Decidable c.Valid := by
  unfold SmallMeshPiece.Valid
  infer_instance

private theorem exactMeshRate_cast (k : ℕ) : (exactMeshRate k : ℝ) = smallMeshRate k := by
  unfold exactMeshRate smallMeshRate
  push_cast
  ring

private theorem smallMeshSparse_const : sparseScore (1 / 30) = 4 / 3719 := by norm_num [sparseScore]

private theorem SmallMeshPiece.validOn {c : SmallMeshPiece} (hc : c.Valid) {a : ℝ}
    (ha₀ : (c.lo.scale : ℝ) ≤ a) (ha₁ : a ≤ (c.hi.scale : ℝ)) :
    ∃ (k : ℕ) (d price : ℝ), 0 < k ∧ 0 ≤ d ∧ d ≤ anchor ∧
      3 * (2 * (anchor - d) - ((k : ℝ) - 1) * a) ≤ 1 + a ∧ SmallMeshTopPrice a d price ∧
      anchor - d - (k : ℝ) * a ≤ 1 / 30 ∧
      price + smallMeshRate k * a + sparseScore (1 / 30) ≤ benchmark := by
  obtain ⟨hends, hk, hlo, hhi⟩ := hc
  let lo := (c.lo.scale : ℝ)
  let hi := (c.hi.scale : ℝ)
  have hspan : 0 < hi - lo := by
    change 0 < (c.hi.scale : ℝ) - (c.lo.scale : ℝ)
    apply sub_pos.mpr
    exact_mod_cast hends
  let v := (a - lo) / (hi - lo)
  let u := 1 - v
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr ha₀) hspan.le
  have hv₁ : v ≤ 1 := (div_le_one hspan).mpr (by linarith)
  have hu : 0 ≤ u := sub_nonneg.mpr hv₁
  let mix (x y : ℝ) := u * x + v * y
  have hmono {x y z w : ℝ} (hl : x ≤ y) (hr : z ≤ w) : mix x z ≤ mix y w :=
    add_le_add (mul_le_mul_of_nonneg_left hl hu) (mul_le_mul_of_nonneg_left hr hv)
  have hconst (x : ℝ) : mix x x = x := by dsimp [mix, u]; ring
  have ha : mix lo hi = a := by
    have hvEq : v * (hi - lo) = a - lo := (div_mul_cancel₀ _ hspan.ne')
    calc
      mix lo hi = lo + v * (hi - lo) := by dsimp [mix, u]; ring
      _ = a := by rw [hvEq]; ring
  let d := mix c.lo.trim c.hi.trim
  let price := mix c.lo.price c.hi.price
  obtain ⟨hdLo, hdLoA, hbudLo, hcenterLo, hresLo, hscoreLo⟩ := hlo
  obtain ⟨hdHi, hdHiA, hbudHi, hcenterHi, hresHi, hscoreHi⟩ := hhi
  refine ⟨c.windows, d, price, hk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hconst 0]
    exact hmono (by exact_mod_cast hdLo) (by exact_mod_cast hdHi)
  · rw [← hconst anchor]
    have h₀ := (Rat.cast_le (K := ℝ)).mpr hdLoA
    have h₁ := (Rat.cast_le (K := ℝ)).mpr hdHiA
    push_cast at h₀ h₁
    exact hmono (by simpa only [anchor] using h₀) (by simpa only [anchor] using h₁)
  · have h₀ : 3 * (2 * (anchor - (c.lo.trim : ℝ)) - ((c.windows : ℝ) - 1) * lo) ≤ 1 + lo := by
      have hb := (Rat.cast_le (K := ℝ)).mpr hbudLo
      push_cast at hb
      simpa only [anchor, lo] using hb
    have h₁ : 3 * (2 * (anchor - (c.hi.trim : ℝ)) - ((c.windows : ℝ) - 1) * hi) ≤ 1 + hi := by
      have hb := (Rat.cast_le (K := ℝ)).mpr hbudHi
      push_cast at hb
      simpa only [anchor, hi] using hb
    have hm := hmono h₀ h₁
    rw [← ha]
    dsimp [d, mix, u] at hm ⊢
    nlinarith only [hm]
  · cases hcenter : c.center with
    | none =>
      apply Or.inl
      simp only [SmallMeshEnd.centerOK, hcenter] at hcenterLo hcenterHi
      exact hmono (by exact_mod_cast hcenterLo) (by exact_mod_cast hcenterHi)
    | some pair =>
      obtain ⟨h, j⟩ := pair
      simp only [SmallMeshEnd.centerOK, hcenter] at hcenterLo hcenterHi
      obtain ⟨hh, hy₀, hyd₀, hyA₀, hyp₀, hdyp₀⟩ := hcenterLo
      obtain ⟨-, hy₁, hyd₁, hyA₁, hyp₁, hdyp₁⟩ := hcenterHi
      let y (t : ℝ) := anchor - (1 - (j : ℝ) * t) / (h : ℝ)
      refine Or.inr ⟨h, j, hh, ?_⟩
      have hyCast (e : SmallMeshEnd) : (exactMeshCenter e.scale h j : ℝ) = y e.scale := by
        dsimp [exactMeshCenter, anchor, y]
        push_cast
        ring
      have hyMix : y a = mix (y lo) (y hi) := by
        rw [← ha]
        dsimp [y, mix, u]
        ring
      change 0 ≤ y a ∧ y a ≤ d ∧ 2 * y a ≤ anchor ∧ y a ≤ price ∧ d - y a ≤ price
      rw [hyMix]
      have hy₀' : 0 ≤ y lo := by rw [← hyCast]; exact_mod_cast hy₀
      have hy₁' : 0 ≤ y hi := by rw [← hyCast]; exact_mod_cast hy₁
      have hyd₀' : y lo ≤ (c.lo.trim : ℝ) := by rw [← hyCast]; exact_mod_cast hyd₀
      have hyd₁' : y hi ≤ (c.hi.trim : ℝ) := by rw [← hyCast]; exact_mod_cast hyd₁
      have hyA₀' : 2 * y lo ≤ anchor := by
        rw [← hyCast]
        have hb := (Rat.cast_le (K := ℝ)).mpr hyA₀
        push_cast at hb
        simpa only [anchor] using hb
      have hyA₁' : 2 * y hi ≤ anchor := by
        rw [← hyCast]
        have hb := (Rat.cast_le (K := ℝ)).mpr hyA₁
        push_cast at hb
        simpa only [anchor] using hb
      have hyp₀' : y lo ≤ (c.lo.price : ℝ) := by rw [← hyCast]; exact_mod_cast hyp₀
      have hyp₁' : y hi ≤ (c.hi.price : ℝ) := by rw [← hyCast]; exact_mod_cast hyp₁
      have hdyp₀' : (c.lo.trim : ℝ) - y lo ≤ (c.lo.price : ℝ) := by rw [← hyCast]; exact_mod_cast hdyp₀
      have hdyp₁' : (c.hi.trim : ℝ) - y hi ≤ (c.hi.price : ℝ) := by rw [← hyCast]; exact_mod_cast hdyp₁
      refine ⟨?_, hmono hyd₀' hyd₁', ?_, hmono hyp₀' hyp₁', ?_⟩
      · rw [← hconst 0]
        exact hmono hy₀' hy₁'
      · have hm := hmono hyA₀' hyA₁'
        dsimp [mix, u] at hm ⊢
        nlinarith only [hm]
      · have hm := hmono hdyp₀' hdyp₁'
        dsimp [mix, d, price] at hm ⊢
        nlinarith only [hm]
  · have h₀ : anchor - (c.lo.trim : ℝ) - (c.windows : ℝ) * lo ≤ 1 / 30 := by
      have hb := (Rat.cast_le (K := ℝ)).mpr hresLo
      push_cast at hb
      simpa only [anchor, lo] using hb
    have h₁ : anchor - (c.hi.trim : ℝ) - (c.windows : ℝ) * hi ≤ 1 / 30 := by
      have hb := (Rat.cast_le (K := ℝ)).mpr hresHi
      push_cast at hb
      simpa only [anchor, hi] using hb
    have hm := hmono h₀ h₁
    rw [← ha]
    dsimp [d, mix, u] at hm ⊢
    nlinarith only [hm]
  · have h₀ : (c.lo.price : ℝ) + smallMeshRate c.windows * lo + sparseScore (1 / 30) ≤ benchmark := by
      rw [← exactMeshRate_cast, smallMeshSparse_const]
      have hb := (Rat.cast_le (K := ℝ)).mpr hscoreLo
      push_cast at hb
      simpa only [benchmark, lo] using hb
    have h₁ : (c.hi.price : ℝ) + smallMeshRate c.windows * hi + sparseScore (1 / 30) ≤ benchmark := by
      rw [← exactMeshRate_cast, smallMeshSparse_const]
      have hb := (Rat.cast_le (K := ℝ)).mpr hscoreHi
      push_cast at hb
      simpa only [benchmark, hi] using hb
    have hm := hmono h₀ h₁
    rw [← ha]
    dsimp [price, mix, u] at hm ⊢
    nlinarith only [hm]

/-- Check the union of ordered closed scale intervals. -/
def checkSmallMeshCover (start finish : ℚ) : List SmallMeshPiece → Bool
  | [] => false
  | p :: ps => decide (p.lo.scale ≤ start ∧ start ≤ p.hi.scale) &&
      (decide (finish ≤ p.hi.scale) || checkSmallMeshCover p.hi.scale finish ps)

private theorem checkSmallMeshCover_sound {pieces : List SmallMeshPiece} {start finish : ℚ} {a : ℝ}
    (hcheck : checkSmallMeshCover start finish pieces = true) (ha₀ : (start : ℝ) ≤ a) (ha₁ : a ≤ finish) :
    ∃ p ∈ pieces, (p.lo.scale : ℝ) ≤ a ∧ a ≤ p.hi.scale := by
  induction pieces generalizing start with
  | nil => simp [checkSmallMeshCover] at hcheck
  | cons p ps ih =>
    simp only [checkSmallMeshCover, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hcheck
    have hlo : (p.lo.scale : ℝ) ≤ start := by exact_mod_cast hcheck.1.1
    by_cases hhi : a ≤ (p.hi.scale : ℝ)
    · exact ⟨p, by simp, hlo.trans ha₀, hhi⟩
    · have htail : checkSmallMeshCover p.hi.scale finish ps = true := by
        rcases hcheck.2 with h | h
        · exact (hhi (ha₁.trans (by exact_mod_cast h))).elim
        · exact h
      obtain ⟨q, hq, hq₀, hq₁⟩ := ih htail (le_of_not_ge hhi)
      exact ⟨q, List.mem_cons_of_mem p hq, hq₀, hq₁⟩

/-- Rational endpoint checks and the closed interval union prove the entire small mesh. -/
theorem smallMeshCover_of_checked (pieces : List SmallMeshPiece)
    (hvalid : pieces.all (fun p => decide p.Valid) = true)
    (hcover : checkSmallMeshCover (1 / 135) (414127999 / 32541250000) pieces = true) : SmallMeshCover := by
  intro a ha₀ ha₁
  obtain ⟨p, hp, hp₀, hp₁⟩ := checkSmallMeshCover_sound hcover
    (by norm_num; exact ha₀) (by norm_num [shortStart] at ha₁ ⊢; exact ha₁)
  exact SmallMeshPiece.validOn (of_decide_eq_true (List.all_eq_true.mp hvalid p hp) : p.Valid) hp₀ hp₁

end Erdos361.Row20
