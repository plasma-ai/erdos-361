module

public import Erdos361.UpperBound.Rows.Row20.Basic
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The reflected comparison for the exceptional late order-eleven support -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row20

open Shared
open OpenMathAgents (sumFinset)

/-- Reflected sums occupy missing positions in the receiver's residue interval. -/
theorem reflection_charge {S : AddSubmonoid ℕ} {n L H k : ℕ}
    {A R : Finset ℕ} {a r : ZMod 11} (hn : n ∉ S) (hLH : L ≤ H) (hk : 1 ≤ k)
    (hres : (k : ZMod 11) * a + r = n)
    (hA : ∀ x ∈ A, x ∈ S ∧ n ≤ k * x + H ∧ k * x + L ≤ n ∧ (x : ZMod 11) = a)
    (hR : ∀ z ∈ R, z ∈ S ∧ L ≤ z ∧ z ≤ H ∧ (z : ZMod 11) = r) :
    (11 : ℤ) * ((k : ℤ) * A.card + R.card) ≤ (H : ℤ) - L + 11 * k := by
  classical
  let F := sumFinset (fun _ : Fin k => A)
  have hgrow : k * A.card ≤ F.card + (k - 1) := by
    by_cases hne : A.Nonempty
    · simpa [F] using sumsetGrowth k (fun _ => A) hk (fun _ => hne)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  have hF (x : ℕ) (hx : x ∈ F) :
      x ∈ S ∧ n ≤ x + H ∧ x + L ≤ n ∧ (x : ZMod 11) + r = n := by
    obtain ⟨f, hf, rfl⟩ := (OpenMathAgents.mem_sumFinset_iff (fun _ : Fin k => A) x).mp hx
    have hne : A.Nonempty := ⟨f ⟨0, hk⟩, hf _⟩
    have hlo : k * A.min' hne ≤ ∑ i, f i := calc
      _ = ∑ _ : Fin k, A.min' hne := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => A.min'_le (f i) (hf i)
    have hhi : ∑ i, f i ≤ k * A.max' hne := calc
      _ ≤ ∑ _ : Fin k, A.max' hne := Finset.sum_le_sum fun i _ => A.le_max' (f i) (hf i)
      _ = _ := by simp
    refine ⟨S.sum_mem fun i _ => (hA _ (hf i)).1, ?_, ?_, ?_⟩
    · exact (hA _ (A.min'_mem hne)).2.1.trans (Nat.add_le_add_right hlo H)
    · exact (Nat.add_le_add_right hhi L).trans (hA _ (A.max'_mem hne)).2.2.1
    · have hsum : (∑ i, (f i : ZMod 11)) = (k : ZMod 11) * a := by
        simp [(fun i => (hA _ (hf i)).2.2.2)]
      rwa [Nat.cast_sum, hsum]
  let G := F.image (fun x => n - x)
  have hG (z : ℕ) (hz : z ∈ G) : z ∉ S ∧ L ≤ z ∧ z ≤ H ∧ (z : ZMod 11) = r := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hxS, hxlo, hxhi, hxres⟩ := hF x hx
    have hxn : x ≤ n := by omega
    refine ⟨fun h => hn ?_, by omega, by omega, ?_⟩
    · simpa [Nat.add_sub_of_le hxn] using S.add_mem (x := x) (y := n - x) hxS h
    · rw [Nat.cast_sub hxn, ← hxres]
      ring
  have hGcard : G.card = F.card := Finset.card_image_iff.mpr fun x hx y hy hxy => by
    have hxn := (hF x hx).2.2.1
    have hyn := (hF y hy).2.2.1
    omega
  have hdisj : Disjoint G R := Finset.disjoint_left.mpr fun z hzG hzR =>
    (hG z hzG).1 (hR z hzR).1
  have hFR (z : ℕ) (hz : z ∈ G ∪ R) : L ≤ z ∧ z ≤ H ∧ (z : ZMod 11) = r := by
    rcases Finset.mem_union.mp hz with hz | hz
    · exact (hG z hz).2
    · exact (hR z hz).2
  have hpack := mul_card_le_of_modEq (F := G ∪ R) (A := L) (B := H)
    (fun z hz => ⟨by exact_mod_cast (hFR z hz).1, by exact_mod_cast (hFR z hz).2.1⟩)
    (fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' 11).mp
      ((hFR z hz).2.2.trans (hFR z' hz').2.2.symm))
  rw [Finset.card_union_of_disjoint hdisj, hGcard, max_eq_right (by omega)] at hpack
  push_cast at hpack
  have hgrow' : (k : ℤ) * A.card ≤ F.card + k - 1 := by
    have h := Int.ofNat_le.mpr hgrow
    push_cast [Nat.cast_sub hk] at h
    linarith
  linarith

/-- The zero-class tail used for the reflected comparison. Its onset at `n/10`
is above the order-eleven conductor. -/
def HasReflectionTail (S : AddSubmonoid ℕ) (n : ℕ) : Prop :=
  ∀ z : ℕ, n ≤ 10 * z → z < n → (z : ZMod 11) = 0 → z ∈ S

private theorem lower_target_height {S : AddSubmonoid ℕ} {n x k : ℕ} (hn : n ∉ S)
    (htail : HasReflectionTail S n) (hx : x ∈ S) (hx0 : 1 ≤ x) (hk : 1 ≤ k)
    (hres : (k : ZMod 11) * (x : ZMod 11) = n) :
    9 * n ≤ 10 * (k * x) := by
  by_contra! h
  have hxkn : k * x ≤ n := by omega
  have hxk0 : 0 < k * x := Nat.mul_pos hk hx0
  have hzero : ((n - k * x : ℕ) : ZMod 11) = 0 := by
    rw [Nat.cast_sub hxkn, Nat.cast_mul, hres, sub_self]
  have hz := htail (n - k * x) (by omega) (by omega) hzero
  have hkx : k * x ∈ S := by simpa [nsmul_eq_mul] using nsmul_mem hx k
  exact hn (by simpa [Nat.add_sub_of_le hxkn] using S.add_mem hkx hz)

/-- Through cutoff `T`, only the normalized labels 0, 8, 9 and 10 occur. -/
def HasLateEightSupport (S : AddSubmonoid ℕ) (n T : ℕ) : Prop :=
  ∀ x : ℕ, 1 ≤ x → x ≤ T → x ∈ S →
    (x : ZMod 11) = 0 ∨ (x : ZMod 11) = 8 * (n : ZMod 11) ∨
      (x : ZMod 11) = 9 * (n : ZMod 11) ∨ (x : ZMod 11) = 10 * (n : ZMod 11)

/-- In the late label 8 case, reflected sums of classes 8 and 10 charge class 10,
while fourfold sums of early class 9 charge class 9. An integer margin on the start
of class 8 costs only that margin in the resulting count. The zero class also
loses the interval below the least positive member. -/
theorem late_eight_card_with_zero_loss {S : AddSubmonoid ℕ} {n T m : ℕ} (hn : n ∉ S)
    (hT₀ : 28 * n ≤ 100 * T) (hT₁ : 10 * T ≤ 3 * n)
    (htail : HasReflectionTail S n) (hsupport : HasLateEightSupport S n T)
    (hstart : ∀ x : ℕ, 1 ≤ x → x ≤ T → x ∈ S →
      (x : ZMod 11) = 8 * (n : ZMod 11) → n ≤ 3 * x + T + m) :
    110 * semigroupPrefixCard S T + 3 * n + 10 * min (leastPositive S) T ≤
      30 * T + 10 * m + 1560 := by
  classical
  let A₀ := labelMembers S T 11 0
  let A₈ := labelMembers S T 11 (8 * (n : ZMod 11))
  let A₉ := labelMembers S T 11 (9 * (n : ZMod 11))
  let A₁₀ := labelMembers S T 11 (10 * (n : ZMod 11))
  let L₉ := n / 5
  let L₁₀ := n / 10
  let E₉ := A₉.filter (· < L₉)
  let E₁₀ := A₁₀.filter (· < L₁₀)
  let R₉ := A₉.filter (L₉ ≤ ·)
  let R₁₀ := A₁₀.filter (L₁₀ ≤ ·)
  let Z := min (leastPositive S) T
  have hZT : Z ≤ T := min_le_right _ _
  have hA₀ : (11 : ℤ) * A₀.card ≤ (T : ℤ) - Z + 11 := by
    have h := mul_card_le_of_modEq (F := A₀) (A := Z) (B := T)
      (fun z hz => by
        obtain ⟨⟨hz₀, hzT⟩, hzS, -⟩ := mem_labelMembers.mp hz
        have hZz := (min_le_left (leastPositive S) T).trans
          (Nat.sInf_le (show z ∈ {x | 0 < x ∧ x ∈ S} from ⟨hz₀, hzS⟩))
        exact ⟨by exact_mod_cast hZz, by exact_mod_cast hzT⟩)
      (fun z hz z' hz' => (ZMod.natCast_eq_natCast_iff z z' 11).mp
        ((mem_labelMembers.mp hz).2.2.trans (mem_labelMembers.mp hz').2.2.symm))
    rw [max_eq_right (by omega)] at h
    simpa using h
  have hR₉ (z : ℕ) (hz : z ∈ R₉) :
      z ∈ S ∧ L₉ ≤ z ∧ z ≤ T ∧ (z : ZMod 11) = 9 * (n : ZMod 11) := by
    obtain ⟨hzA, hzL⟩ := Finset.mem_filter.mp hz
    obtain ⟨⟨-, hzT⟩, hzS, hzr⟩ := mem_labelMembers.mp hzA
    exact ⟨hzS, hzL, hzT, hzr⟩
  have hR₁₀ (z : ℕ) (hz : z ∈ R₁₀) :
      z ∈ S ∧ L₁₀ ≤ z ∧ z ≤ T + m ∧ (z : ZMod 11) = 10 * (n : ZMod 11) := by
    obtain ⟨hzA, hzL⟩ := Finset.mem_filter.mp hz
    obtain ⟨⟨-, hzT⟩, hzS, hzr⟩ := mem_labelMembers.mp hzA
    exact ⟨hzS, hzL, by omega, hzr⟩
  have cond₉ : (4 : ZMod 11) * (9 * n) + 9 * n = n := by
    have h : (45 : ZMod 11) = 1 := by decide
    calc _ = 45 * (n : ZMod 11) := by ring
         _ = _ := by rw [h, one_mul]
  have cond₁₀ : (9 : ZMod 11) * (10 * n) + 10 * n = n := by
    have h : (100 : ZMod 11) = 1 := by decide
    calc _ = 100 * (n : ZMod 11) := by ring
         _ = _ := by rw [h, one_mul]
  have cond₈ : (3 : ZMod 11) * (8 * n) + 10 * n = n := by
    have h : (34 : ZMod 11) = 1 := by decide
    calc _ = 34 * (n : ZMod 11) := by ring
         _ = _ := by rw [h, one_mul]
  have hcharge₉ := reflection_charge hn (L := L₉) (H := T) (k := 4)
    (by dsimp [L₉]; omega) (by decide) cond₉ (A := E₉) (R := R₉)
    (fun x hx => by
      obtain ⟨hxA, hxL⟩ := Finset.mem_filter.mp hx
      obtain ⟨⟨hx₀, -⟩, hxS, hxres⟩ := mem_labelMembers.mp hxA
      have hxword : (5 : ZMod 11) * (x : ZMod 11) = n := calc
        _ = 4 * (9 * (n : ZMod 11)) + 9 * n := by rw [hxres]; ring
        _ = _ := cond₉
      have hxlower := lower_target_height (k := 5) hn htail hxS hx₀ (by decide) hxword
      norm_num [← Nat.mul_assoc] at hxlower
      dsimp [L₉] at hxL ⊢
      exact ⟨hxS, by omega, by omega, hxres⟩) hR₉
  have hcharge₁₀ := reflection_charge hn (L := L₁₀) (H := T + m) (k := 9)
    (by dsimp [L₁₀]; omega) (by decide) cond₁₀ (A := E₁₀) (R := R₁₀)
    (fun x hx => by
      obtain ⟨hxA, hxL⟩ := Finset.mem_filter.mp hx
      obtain ⟨⟨hx₀, -⟩, hxS, hxres⟩ := mem_labelMembers.mp hxA
      have hxword : (10 : ZMod 11) * (x : ZMod 11) = n := calc
        _ = 9 * (10 * (n : ZMod 11)) + 10 * n := by rw [hxres]; ring
        _ = _ := cond₁₀
      have hxlower := lower_target_height (k := 10) hn htail hxS hx₀ (by decide) hxword
      norm_num [← Nat.mul_assoc] at hxlower
      dsimp [L₁₀] at hxL ⊢
      exact ⟨hxS, by omega, by omega, hxres⟩) hR₁₀
  have hcharge₈ := reflection_charge hn (L := L₁₀) (H := T + m) (k := 3)
    (by dsimp [L₁₀]; omega) (by decide) cond₈ (A := A₈) (R := R₁₀)
    (fun x hx => by
      obtain ⟨⟨hx₀, hxT⟩, hxS, hxres⟩ := mem_labelMembers.mp hx
      dsimp [L₁₀]
      exact ⟨hxS, by have := hstart x hx₀ hxT hxS hxres; omega, by omega, hxres⟩) hR₁₀
  have h10 : (11 : ℤ) * (A₈.card + E₁₀.card + R₁₀.card) ≤ (T : ℤ) + m - L₁₀ + 99 := by
    rcases le_total (3 * A₈.card) (9 * E₁₀.card) with h | h
    · push_cast at hcharge₁₀
      omega
    · push_cast at hcharge₈
      omega
  have hsplit₉ : E₉.card + R₉.card = A₉.card := by
    simpa [E₉, R₉, not_lt] using Finset.card_filter_add_card_filter_not (s := A₉) (· < L₉)
  have hsplit₁₀ : E₁₀.card + R₁₀.card = A₁₀.card := by
    simpa [E₁₀, R₁₀, not_lt] using Finset.card_filter_add_card_filter_not (s := A₁₀) (· < L₁₀)
  have hcover : ((Finset.Icc 1 T).filter (· ∈ S)) ⊆ A₀ ∪ A₈ ∪ A₉ ∪ A₁₀ := by
    intro x hx
    obtain ⟨hxI, hxS⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx₀, hxT⟩ := Finset.mem_Icc.mp hxI
    rcases hsupport x hx₀ hxT hxS with h | h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (mem_labelMembers.mpr ⟨⟨hx₀, hxT⟩, hxS, h⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (mem_labelMembers.mpr ⟨⟨hx₀, hxT⟩, hxS, h⟩)))
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ (mem_labelMembers.mpr ⟨⟨hx₀, hxT⟩, hxS, h⟩))
    · exact Finset.mem_union_right _ (mem_labelMembers.mpr ⟨⟨hx₀, hxT⟩, hxS, h⟩)
  have hcount : semigroupPrefixCard S T ≤ A₀.card + A₈.card + A₉.card + A₁₀.card := by
    have ho := Finset.card_le_card hcover
    have h₁ := Finset.card_union_le A₀ A₈
    have h₂ := Finset.card_union_le (A₀ ∪ A₈) A₉
    have h₃ := Finset.card_union_le (A₀ ∪ A₈ ∪ A₉) A₁₀
    change semigroupPrefixCard S T ≤ (A₀ ∪ A₈ ∪ A₉ ∪ A₁₀).card at ho
    omega
  dsimp [L₉, L₁₀] at hcharge₉ h10
  change 110 * semigroupPrefixCard S T + 3 * n + 10 * Z ≤ _
  omega

/-- The late order-eleven comparison with the zero-class loss omitted. -/
theorem late_eight_card {S : AddSubmonoid ℕ} {n T m : ℕ} (hn : n ∉ S)
    (hT₀ : 28 * n ≤ 100 * T) (hT₁ : 10 * T ≤ 3 * n)
    (htail : HasReflectionTail S n) (hsupport : HasLateEightSupport S n T)
    (hstart : ∀ x : ℕ, 1 ≤ x → x ≤ T → x ∈ S →
      (x : ZMod 11) = 8 * (n : ZMod 11) → n ≤ 3 * x + T + m) :
    110 * semigroupPrefixCard S T + 3 * n ≤ 30 * T + 10 * m + 1560 := by
  have hcard := late_eight_card_with_zero_loss hn hT₀ hT₁ htail hsupport hstart
  omega

/-- The reflected charge passes to profiles whose first heights of class 8 tend
to a point at or above `(1 - s) / 3`, retaining the zero-class loss. -/
theorem late_eight_profile_with_zero_loss {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s first : ℝ} {f : ℕ → ℕ} (hP : StandingProfile l S P a)
    (hl : left ≤ s) (hr : s ≤ right)
    (htail : ∀ᶠ n in l, HasReflectionTail (S n) n)
    (hsupport : ∀ᶠ n : ℕ in l, HasLateEightSupport (S n) n ⌊s * n⌋₊)
    (hf : Tendsto (fun n => (f n : ℝ) / n) l (𝓝 first))
    (hfirst : ∀ᶠ n : ℕ in l, ∀ x : ℕ, 1 ≤ x → x ≤ ⌊s * n⌋₊ → x ∈ S n →
      (x : ZMod 11) = 8 * (n : ZMod 11) → f n ≤ x)
    (hheight : 1 - s ≤ 3 * first) :
    P s ≤ ramp s - min a s / 11 := by
  let T (n : ℕ) := ⌊s * n⌋₊
  let m (n : ℕ) := n - (3 * f n + T n)
  let Z (n : ℕ) := min (leastPositive (S n)) (T n)
  have hs₀ : 0 ≤ s := (by norm_num [left] : 0 ≤ left).trans hl
  have hT : Tendsto (fun n => (T n : ℝ) / n) l (𝓝 s) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hs₀))
  have hZ : Tendsto (fun n => (Z n : ℝ) / n) l (𝓝 (min a s)) := by
    refine (hP.scale.min hT).congr' (Eventually.of_forall fun n => ?_)
    dsimp [Z]
    rw [Nat.cast_min, min_div_div_right (Nat.cast_nonneg n)]
  have hm : Tendsto (fun n => (m n : ℝ) / n) l (𝓝 0) := by
    have hdiff := ((tendsto_const_nhds (x := (1 : ℝ))).sub (hf.const_mul 3)).sub hT
    have hmax := (tendsto_const_nhds (x := (0 : ℝ))).max hdiff
    rw [max_eq_left (by linarith : 1 - 3 * first - s ≤ 0)] at hmax
    refine hmax.congr' ?_
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hmcast : (m n : ℝ) = max 0 ((n : ℝ) - (↑(3 * f n + T n) : ℝ)) := by
      by_cases h : 3 * f n + T n ≤ n
      · have h' : (↑(3 * f n + T n) : ℝ) ≤ n := by exact_mod_cast h
        simp only [m, Nat.cast_sub h, max_eq_right (sub_nonneg.mpr h')]
      · have h' : (n : ℝ) ≤ (↑(3 * f n + T n) : ℝ) := by
          exact_mod_cast (le_of_not_ge h)
        simp only [m, Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.cast_zero,
          max_eq_left (sub_nonpos.mpr h')]
    rw [hmcast, ← max_div_div_right hn'.le, zero_div, sub_div, div_self hn'.ne']
    push_cast
    rw [add_div, mul_div_assoc]
    congr 1
    ring
  have hlow : ∀ᶠ n in l, 28 * n ≤ 100 * T n := by
    filter_upwards [hP.le_atTop (eventually_ge_atTop 100)] with n hn
    have hlow := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) n)
    have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
    have hfloor := Nat.lt_floor_add_one (s * n)
    change s * n < (T n : ℝ) + 1 at hfloor
    norm_num [left] at hlow
    exact_mod_cast (show (28 : ℝ) * n ≤ 100 * T n by linarith)
  have hhigh : ∀ᶠ n in l, 10 * T n ≤ 3 * n := Eventually.of_forall fun n => by
    have hhigh := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) n)
    have hfloor : (T n : ℝ) ≤ s * n := Nat.floor_le (by positivity)
    norm_num [right] at hhigh
    exact_mod_cast (show (10 : ℝ) * T n ≤ 3 * n by linarith)
  have hcount : ∀ᶠ n in l,
      110 * prefixDensity (S n) n s + 3 + 10 * ((Z n : ℝ) / n) ≤
        30 * ((T n : ℝ) / n) + 10 * ((m n : ℝ) / n) + 1560 / n := by
    filter_upwards [hP.omits, hlow, hhigh, htail, hsupport, hfirst,
      hP.le_atTop (eventually_gt_atTop 0)] with n hn hlo hhi htail hsupport hmin hn₀
    have hcard := late_eight_card_with_zero_loss (T := T n) (m := m n) hn hlo hhi htail hsupport
      (fun x hx₀ hxT hxS hxres => by
        have hx := hmin x hx₀ hxT hxS hxres
        dsimp [m]
        omega)
    have hc : (110 : ℝ) * semigroupPrefixCard (S n) (T n) + 3 * n + 10 * Z n ≤
        30 * T n + 10 * m n + 1560 := by exact_mod_cast hcard
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn₀.ne'
    have hdiv := div_le_div_of_nonneg_right hc (Nat.cast_nonneg n)
    simpa [prefixDensity, T, add_div, mul_div_assoc, hn'] using hdiv
  have herror : Tendsto (fun n : ℕ => (1560 : ℝ) / n) l (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1560).mono_left hP.le_atTop
  have hlim := le_of_tendsto_of_tendsto
    ((((hP.tendsto s).const_mul 110).add tendsto_const_nhds).add (hZ.const_mul 10))
    (((hT.const_mul 30).add (hm.const_mul 10)).add herror) hcount
  unfold ramp
  linarith

/-- The late order-eleven support contributes at most the moving ramp. -/
theorem late_eight_profile {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s first : ℝ} {f : ℕ → ℕ} (hP : StandingProfile l S P a)
    (hl : left ≤ s) (hr : s ≤ right)
    (htail : ∀ᶠ n in l, HasReflectionTail (S n) n)
    (hsupport : ∀ᶠ n : ℕ in l, HasLateEightSupport (S n) n ⌊s * n⌋₊)
    (hf : Tendsto (fun n => (f n : ℝ) / n) l (𝓝 first))
    (hfirst : ∀ᶠ n : ℕ in l, ∀ x : ℕ, 1 ≤ x → x ≤ ⌊s * n⌋₊ → x ∈ S n →
      (x : ZMod 11) = 8 * (n : ZMod 11) → f n ≤ x)
    (hheight : 1 - s ≤ 3 * first) :
    P s ≤ ramp s := by
  have ha : 0 ≤ a := le_of_tendsto_of_tendsto tendsto_const_nhds hP.scale
    (Eventually.of_forall fun _ => by positivity)
  have hs : 0 ≤ s := (by norm_num [left] : 0 ≤ left).trans hl
  have h := late_eight_profile_with_zero_loss hP hl hr htail hsupport hf hfirst hheight
  linarith [le_min ha hs]

end Erdos361.Row20
