module

public import Erdos361.UpperBound.Rows.Row6.O1GapRows
import all Erdos361.UpperBound.General.ForbiddenScales
import all Erdos361.Certificates.Row6Mid.Holes
import all Erdos361.UpperBound.Rows.Row6.O1GapRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Open forbidden intervals for the parity branch at equality -/

@[expose] public section

open Filter Topology
namespace Erdos361
open Shared

theorem forbidden_family2_eq {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s B : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a) (hcap : WindowPairCap P a)
    (hB : B ≤ P s) {K : ℕ} {T : ℝ} (hT₀ : 0 ≤ T) (hTs : T ≤ s) (hT₁ : 2 * T ≤ 1 + a)
    (hT₂ : T ≤ (K + 1) * a) (hT₃ : 4 * T - 1 ≤ (2 * K - 1) * a) :
    ForbiddenInterval U S (1 - 2 * T - 2 * (B - K * a / 4)) (1 - 2 * s + 2 * (B - K * a / 4)) := by
  have hPT := pairedPrefix hP ha.le hcap hT₁ (by linarith) hT₃
  have hx := leastPositive_actualPeriod hP ha
  refine forbiddenInterval_of_limits hP.le_atTop fun z ζ h₁ h₂ hz hlim => ?_
  have hsh := Erdos361.shell_signedTarget hP.toIsProfile hP.omits hz hx.mem hlim hx.tendsto
    1 0 hT₀ hTs
  simp only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, sub_zero] at hsh
  have hmax : max ((1 - ζ) / 2 - T) (s - (1 - ζ) / 2) < B - K * a / 4 :=
    max_lt (by linarith) (by linarith)
  linarith

namespace Certificates.Row6Mid

theorem limitFree_family3s_short_eq {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s B : ℝ} (hP : StandingProfile U S P a) (hcaps : ShortCaps U S P) (hB : B ≤ P s)
    (hs : 1 < 4 * s) (hB4 : 4 * B < 1) {K : ℕ} {ζ : ℝ} (hζ : 0 < ζ) (g₁ : 2 * s ≤ 1 + ζ)
    (g₂ : s - K * ζ ≤ a) (g₃ : 4 * s - 1 ≤ (2 * K - 1) * ζ) (g₄ : K * ζ / 4 < B) :
    LimitFree U S ζ := by
  have hK : (1 : ℝ) ≤ K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h, Nat.cast_zero] at g₃
      linarith
    · exact_mod_cast h
  have hζ1 : ζ < 1 := by nlinarith
  intro z hz hlim
  have := pairedPrefix hP hζ.le (hcaps z ζ ⟨hz, hlim, hζ⟩ hζ1) g₁ g₂ g₃
  linarith

/-- **Family 3 with reflected shells and caps below `1`.** When `2B < s`, the shell gates of
family 3 keep `ζ` below `1`, so the cap at `ζ` suffices. -/
theorem limitFree_family3t_short_eq {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s B : ℝ} (hP : StandingProfile U S P a) (ha : 0 < a) (hcaps : ShortCaps U S P)
    (hB : B ≤ P s) (hBs : 2 * B < s) {K j p : ℕ} {ζ : ℝ} (hζ : 0 < ζ)
    (g₀ : 0 ≤ 1 + (2 * K - 1) * ζ) (g₁ : (1 + (2 * K - 1) * ζ) / 4 ≤ s)
    (g₂ : (1 + (2 * K - 1) * ζ) / 2 ≤ 1 + ζ) (g₃ : (1 + (2 * K - 1) * ζ) / 4 - K * ζ ≤ a)
    (g₄ : K * ζ / 4 + ((1 - j * ζ - p * a) / 2 - (1 + (2 * K - 1) * ζ) / 4) < B)
    (g₅ : K * ζ / 4 + (s - (1 - j * ζ - p * a) / 2) < B) : LimitFree U S ζ := by
  have hζ1 : ζ < 1 := by linarith
  have hx := leastPositive_actualPeriod hP ha
  intro z hz hlim
  have hPT := pairedPrefix hP hζ.le (hcaps z ζ ⟨hz, hlim, hζ⟩ hζ1)
    (T := (1 + (2 * K - 1) * ζ) / 4) (by linarith) g₃ (by linarith)
  have hsh := Erdos361.shell_signedTarget hP.toIsProfile hP.omits hz hx.mem hlim hx.tendsto j p
    (by linarith) g₁
  rcases max_choice ((1 - j * ζ - p * a) / 2 - (1 + (2 * K - 1) * ζ) / 4)
    (s - (1 - j * ζ - p * a) / 2) with h | h <;> rw [h] at hsh <;> linarith
end Certificates.Row6Mid

namespace Row6
open Certificates Certificates.Row6O1

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The O1 family 2 gap before the arithmetic pullback. -/
theorem o1_forbidden_family2_eq (hP : StandingProfile U S P a) (ha : 0 < a)
    (hcap : WindowPairCap P a) (hexcess : 3 / 28 ≤ P (37 / 84)) {K : ℕ} (hK : 1 ≤ K) :
    let s : ℝ := 37 / 84
    let δ : ℝ := 3 / 28 - K * a / 4
    let T := min s (min ((1 + (2 * K - 1) * a) / 4) ((K + 1) * a))
    ForbiddenInterval U S (1 - 2 * T - 2 * δ) (1 - 2 * s + 2 * δ) := by
  dsimp only
  set T := min (37 / 84 : ℝ) (min ((1 + (2 * (K : ℝ) - 1) * a) / 4) ((K + 1) * a))
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hT₀ : 0 ≤ T := le_min (by norm_num) (le_min (by nlinarith) (by nlinarith))
  have hTs : T ≤ 37 / 84 := min_le_left _ _
  have hT₂ : T ≤ ((K : ℝ) + 1) * a := (min_le_right _ _).trans (min_le_right _ _)
  have hT₃ : T ≤ (1 + (2 * (K : ℝ) - 1) * a) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  exact forbidden_family2_eq hP ha hcap hexcess hT₀ hTs (by linarith) hT₂ (by linarith)

/-- The O1 family 3 gap at the row cutoff, with `K = 5`. -/
theorem o1_forbidden_family3s_eq (hP : StandingProfile U S P a) (_ha : 0 < a)
    (hcaps : Certificates.Row6Mid.ShortCaps U S P) (hexcess : 3 / 28 ≤ P (37 / 84)) :
    ForbiddenInterval U S (max a (max (16 / 189) ((37 / 84 - a) / 5))) (3 / 35) := by
  refine forbiddenInterval_of_limitFree hP.le_atTop fun ζ hL hR => ?_
  have hζ₁ := (le_max_left a _).trans_lt hL
  have hζ₂ := ((le_max_left (16 / 189 : ℝ) _).trans (le_max_right a _)).trans_lt hL
  have hζ₃ := ((le_max_right (16 / 189 : ℝ) _).trans (le_max_right a _)).trans_lt hL
  apply Certificates.Row6Mid.limitFree_family3s_short_eq hP hcaps hexcess (K := 5)
    (by norm_num) (by norm_num) (by linarith)
  all_goals norm_num
  all_goals linarith

/-- The O1 family 3 reflected gap, with `K = 4`. -/
theorem o1_forbidden_family3t_eq (hP : StandingProfile U S P a) (ha : 0 < a)
    (hcaps : Certificates.Row6Mid.ShortCaps U S P) (hexcess : 3 / 28 ≤ P (37 / 84)) (j p : ℕ) :
    ForbiddenInterval U S (max a (max ((1 - 4 * a) / 9) ((4 / 7 - 2 * p * a) / (3 + 2 * j))))
      (min (16 / 147) ((2 / 3 - 2 * p * a) / (4 + 2 * j))) := by
  refine forbiddenInterval_of_limitFree hP.le_atTop fun ζ hL hR => ?_
  have hζ₁ := (le_max_left a _).trans_lt hL
  have hζ₂ := ((le_max_left ((1 - 4 * a) / 9) _).trans (le_max_right a _)).trans_lt hL
  have hζ₃ := ((le_max_right ((1 - 4 * a) / 9) _).trans (le_max_right a _)).trans_lt hL
  have hζ₄ := hR.trans_le (min_le_left _ _)
  have hζ₅ := hR.trans_le (min_le_right _ _)
  rw [div_lt_iff₀ (by positivity : 0 < (3 : ℝ) + 2 * j)] at hζ₃
  rw [lt_div_iff₀ (by positivity : 0 < (4 : ℝ) + 2 * j)] at hζ₅
  apply Certificates.Row6Mid.limitFree_family3t_short_eq hP ha hcaps hexcess (K := 4) (j := j)
    (p := p) (by norm_num) (by linarith)
  all_goals norm_num
  all_goals nlinarith

/-- Family 2 with any positive pullback multiplier and the three affine lower gates. -/
private theorem o1_gap_family2_eq (hP : StandingProfile U S P a) (ha : 0 < a)
    (hcap : WindowPairCap P a) (hexcess : 3 / 28 ≤ P (37 / 84)) (prm : ℕ × ℕ × ℕ)
    {u v : Pt} {K m i : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m) (huv : u.real a ≤ v.real a)
    (h₀ : (1 - 2 * (37 / 84) - 2 * (3 / 28 - K * a / 4) - i * a) / m ≤ u.real a)
    (h₁ : (1 - 2 * ((1 + (2 * K - 1) * a) / 4) - 2 * (3 / 28 - K * a / 4) - i * a) / m ≤ u.real a)
    (h₂ : (1 - 2 * ((K + 1) * a) - 2 * (3 / 28 - K * a / 4) - i * a) / m ≤ u.real a)
    (h₃ : v.real a ≤ (1 - 2 * (37 / 84) + 2 * (3 / 28 - K * a / 4) - i * a) / m) :
    (Row.gap u v 2 K 0 0 m i).Holds P a prm := by
  have hF := o1_forbidden_family2_eq hP ha hcap hexcess hK
  have hx := leastPositive_actualPeriod hP ha
  dsimp only at hF
  have hpull := ForbiddenInterval.pullback hP.le_atTop hx.mem hx.tendsto hF hm i
  refine o1_gap_holds hP prm huv (hpull.mono ?_ h₃)
  rcases min_choice (37 / 84 : ℝ) (min ((1 + (2 * K - 1) * a) / 4) ((K + 1) * a)) with h | h
  · rwa [h]
  · rw [h]
    rcases min_choice ((1 + (2 * (K : ℝ) - 1) * a) / 4) ((K + 1) * a) with h' | h'
    · rwa [h']
    · rwa [h']

/-- The physical gap rules for the parameter choices in the checked O1 tables. -/
theorem o1_gap_eq (hP : StandingProfile U S P a) (ha : 0 < a) (ha' : a < 1)
    (hcaps : Row6Mid.ShortCaps U S P) (hexcess : 3 / 28 ≤ P (37 / 84)) (prm : ℕ × ℕ × ℕ)
    {u v : Pt} {kind K j p m i : ℕ} (hkind : (kind, K, j, p, m, i) ∈ o1GapTypes)
    (hg : ∀ g ∈ (Row.gap u v kind K j p m i).gates, 0 ≤ g.real a) :
    (Row.gap u v kind K j p m i).Holds P a prm := by
  have hx := leastPositive_actualPeriod hP ha
  simp only [o1GapTypes, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hkind
  rcases hkind with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    norm_num [Row.gates, gapPieces, SQ.val_ofNat, SQ.val_add, SQ.val_sub, SQ.val_mul,
      Cert8A.val_frac] at hg
  rotate_left 4
  · refine o1_gap_holds hP prm (kind := 3) (by linarith [hg.1])
      ((o1_forbidden_family3s_eq hP ha hcaps hexcess).mono ?_ ?_)
    · exact max_le (by linarith [hg.2.1])
        (max_le (by linarith [hg.2.2.1]) (by linarith [hg.2.2.2.1]))
    · linarith [hg.2.2.2.2]
  · refine o1_gap_holds hP prm (kind := 4) (j := 1) (by linarith [hg.1])
      ((o1_forbidden_family3t_eq hP ha hcaps hexcess 1 1).mono ?_ ?_)
    · exact max_le (by linarith [hg.2.1])
        (max_le (by linarith [hg.2.2.1])
          (by norm_num; linarith only [hg.2.2.2.1]))
    · exact le_min (by linarith [hg.2.2.2.2.1]) (by norm_num; linarith only [hg.2.2.2.2.2])
  · refine o1_gap_holds hP prm (kind := 4) (j := 2) (by linarith [hg.1])
      ((o1_forbidden_family3t_eq hP ha hcaps hexcess 2 0).mono ?_ ?_)
    · exact max_le (by linarith [hg.2.1])
        (max_le (by linarith [hg.2.2.1])
          (by norm_num; linarith only [hg.2.2.2.1]))
    · exact le_min (by linarith [hg.2.2.2.2.1]) (by norm_num; linarith only [hg.2.2.2.2.2])
  all_goals
    refine o1_gap_family2_eq hP ha (hcaps _ _ hx ha') hexcess prm (by norm_num) (by norm_num)
      (by linarith [hg.1]) (by norm_num; linarith only [hg.2.1])
      (by norm_num; linarith only [hg.2.2.1]) (by norm_num; linarith only [hg.2.2.2.1])
      (by norm_num; linarith only [hg.2.2.2.2.1])

end Row6
end Erdos361
