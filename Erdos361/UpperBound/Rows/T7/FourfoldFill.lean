module

public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.General.QuarterBridge
import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Physical fourfold filling

Suppose every member of
`S_n` through `T n ~ t n` has a label in a set `A` modulo a fixed `e`, and the target's label is
a sum of four labels of `A`. Each label progression on `[x_n, T n]` has about `(t - a) n / e`
positions, and all of them together miss about `D n / e` of their positions, where
`D = |A| (t - a) - e P(t)`. Two-interval counting fills the pair sums, and their sum fills the
target's progression on the interior of `(4 a + 4 D, 4 t - 4 D)`. If this interval contains `1`
then the target is a member.

Kneser's theorem supplies the four labels when `3 |A| > e`, `0 ∈ A` and the target is divisible
by 60: otherwise the stabilizer quotient of `4 A` would have order below six.

So on multiples of 420 a saturated triple `(t, t, t)` within the budget `3 t ≤ 1 + a`, whose
support has `3 |A| = e + 1`, represents the target once `P(t) > (t - a)/3` and
`8 a + 4 t ≤ 3 ≤ 8 t + 4 a`: the top window of such a cutoff carries at most `a/3`. -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.T7

open Shared
open OpenMathAgents (sumFinset)

/-- **Run of four fibers.** Four subsets of `[0, φ)` whose two pairs each miss fewer than `φ`
values sum to every integer `g` with `D ≤ g` and `g + D + 4 ≤ 4 φ`, where `D` is the total
number of missing values. -/
theorem run_four {G : Fin 4 → Finset ℕ} {φ g : ℕ} (hG : ∀ i, G i ⊆ Finset.range φ)
    (h01 : φ - (G 0).card + (φ - (G 1).card) < φ) (h23 : φ - (G 2).card + (φ - (G 3).card) < φ)
    (hg : φ - (G 0).card + (φ - (G 1).card) + (φ - (G 2).card + (φ - (G 3).card)) ≤ g)
    (hg' : g + (φ - (G 0).card + (φ - (G 1).card) + (φ - (G 2).card + (φ - (G 3).card))) + 4 ≤
      4 * φ) :
    ∃ i₀ ∈ G 0, ∃ i₁ ∈ G 1, ∃ i₂ ∈ G 2, ∃ i₃ ∈ G 3, i₀ + i₁ + (i₂ + i₃) = g := by
  set D₀ := φ - (G 0).card + (φ - (G 1).card)
  set D₁ := φ - (G 2).card + (φ - (G 3).card)
  set m := min (2 * φ - 2 - D₀) (g - D₁)
  obtain ⟨i₀, h₀, i₁, h₁, hm⟩ := exists_add_eq_of_holes (g := m) (hG 0) (hG 1) h01 h01
    (by omega) (by omega)
  obtain ⟨i₂, h₂, i₃, h₃, hm'⟩ := exists_add_eq_of_holes (g := g - m) (hG 2) (hG 3) h23 h23
    (by omega) (by omega)
  exact ⟨i₀, h₀, i₁, h₁, i₂, h₂, i₃, h₃, by omega⟩

/-- The least integer at least `x` in the class `c` modulo `e`. -/
def classStart (x e : ℕ) (c : ZMod e) : ℕ :=
  x + (c - (x : ZMod e)).val

theorem classStart_cast {x e : ℕ} [NeZero e] (c : ZMod e) :
    ((classStart x e c : ℕ) : ZMod e) = c := by
  simp [classStart]

theorem classStart_lt {x e : ℕ} [NeZero e] (c : ZMod e) : classStart x e c < x + e := by
  have := ZMod.val_lt (c - (x : ZMod e))
  unfold classStart
  omega

/-- A member at least `x` of the class `c` is at least its class start. -/
theorem classStart_le {x e z : ℕ} [NeZero e] {c : ZMod e} (hxz : x ≤ z) (hz : (z : ZMod e) = c) :
    classStart x e c ≤ z ∧ e ∣ z - classStart x e c := by
  have hmod : classStart x e c ≡ z [MOD e] := by
    rw [← ZMod.natCast_eq_natCast_iff, classStart_cast, hz]
  have hlt := classStart_lt (x := x) c
  have hle : classStart x e c ≤ z := by
    by_contra! h
    have h' : z ≡ classStart x e c [MOD e] := hmod.symm
    have hd := (Nat.modEq_iff_dvd' h.le).mp h'
    obtain ⟨k, hk⟩ := hd
    rcases k with _ | k
    · omega
    · have : e ≤ classStart x e c - z := by rw [hk]; exact Nat.le_mul_of_pos_right e (by omega)
      omega
  exact ⟨hle, (Nat.modEq_iff_dvd' hle).mp hmod⟩

/-- The positions `k < φ` of the class `c` above `x` that hold members. -/
noncomputable def classFiber (S : AddSubmonoid ℕ) (x e φ : ℕ) (c : ZMod e) : Finset ℕ := by
  classical
  exact (Finset.range φ).filter (fun k => classStart x e c + e * k ∈ S)

theorem classFiber_subset (S : AddSubmonoid ℕ) (x e φ : ℕ) (c : ZMod e) :
    classFiber S x e φ c ⊆ Finset.range φ := by
  classical
  exact Finset.filter_subset _ _

/-- **Label count.** If every positive member through `T` is at least `x` and has a label in
`A`, and `T < x + e (φ + 2)`, then the members through `T` number at most
`∑_{c ∈ A} (|F_c| + 2)`, where `F_c` is the fiber of the class `c` on `φ` positions. -/
theorem prefixCard_le_fibers {S : AddSubmonoid ℕ} {x e T φ : ℕ} [NeZero e]
    {A : Finset (ZMod e)} (hx : ∀ z ∈ S, 0 < z → x ≤ z)
    (hlab : ∀ z ∈ S, 0 < z → z ≤ T → (z : ZMod e) ∈ A) (hT : T < x + e * (φ + 2)) :
    semigroupPrefixCard S T ≤ ∑ c ∈ A, ((classFiber S x e φ c).card + 2) := by
  classical
  let X := (Finset.Icc 1 T).filter (· ∈ S)
  have hX : ∀ z ∈ X, (z : ZMod e) ∈ A := fun z hz => by
    obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hz
    obtain ⟨h1, hT'⟩ := Finset.mem_Icc.mp hzI
    exact hlab z hzS h1 hT'
  change X.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hX]
  refine Finset.sum_le_sum fun c _ => ?_
  -- Each member of the class is `classStart + e k` with `k < φ + 2`.
  let F := (Finset.range (φ + 2)).filter (fun k => classStart x e c + e * k ∈ S)
  have hsub : X.filter (fun z : ℕ => (z : ZMod e) = c) ⊆
      F.image (fun k => classStart x e c + e * k) := by
    intro z hz
    obtain ⟨hzX, hzc⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzI, hzS⟩ := Finset.mem_filter.mp hzX
    obtain ⟨h1, hT'⟩ := Finset.mem_Icc.mp hzI
    obtain ⟨hle, k, hk⟩ := classStart_le (hx z hzS h1) hzc
    have hlt := classStart_lt (x := x) (e := e) c
    refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, by omega⟩
    · by_contra! hk2
      have : e * (φ + 2) ≤ e * k := Nat.mul_le_mul_left e hk2
      have hx' : x ≤ classStart x e c := Nat.le_add_right _ _
      omega
    · rwa [show classStart x e c + e * k = z by omega]
  have hF : F ⊆ classFiber S x e φ c ∪ {φ, φ + 1} := by
    intro k hk
    obtain ⟨hkr, hkS⟩ := Finset.mem_filter.mp hk
    have hk' := Finset.mem_range.mp hkr
    by_cases hkφ : k < φ
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkφ, hkS⟩)
    · refine Finset.mem_union_right _ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
  calc (X.filter (fun z : ℕ => (z : ZMod e) = c)).card
      ≤ (F.image (fun k => classStart x e c + e * k)).card := Finset.card_le_card hsub
    _ ≤ F.card := Finset.card_image_le
    _ ≤ (classFiber S x e φ c ∪ {φ, φ + 1}).card := Finset.card_le_card hF
    _ ≤ (classFiber S x e φ c).card + ({φ, φ + 1} : Finset ℕ).card := Finset.card_union_le _ _
    _ ≤ (classFiber S x e φ c).card + 2 := by
        have := Finset.card_le_two (a := φ) (b := φ + 1)
        omega

/-- **The finite fourfold filling.** Let every positive member through `T` be at least `x` and
have a label in `A`, with `T < x + e (φ + 2)`, and let the target's label be the sum of four
labels of `A`. Write `D = |A| (φ + 2) - |S ∩ [1, T]|`. If `4 (x + e) + 4 e D ≤ n` and
`n + 4 e D + 4 e ≤ 4 x + 4 e φ`, then `n ∈ S`. -/
theorem mem_of_fourfold {S : AddSubmonoid ℕ} {n x e T φ : ℕ} [NeZero e]
    {A : Finset (ZMod e)} (hx : ∀ z ∈ S, 0 < z → x ≤ z)
    (hlab : ∀ z ∈ S, 0 < z → z ≤ T → (z : ZMod e) ∈ A) (hT : T < x + e * (φ + 2))
    {r : Fin 4 → ZMod e} (hr : ∀ i, r i ∈ A) (hn : (n : ZMod e) = r 0 + r 1 + (r 2 + r 3))
    (hlo : 4 * (x + e) + e * (4 * (A.card * (φ + 2) - semigroupPrefixCard S T)) ≤ n)
    (hhi : n + e * (4 * (A.card * (φ + 2) - semigroupPrefixCard S T)) + 4 * e ≤
      4 * x + 4 * e * φ) : n ∈ S := by
  classical
  have he : 0 < e := Nat.pos_of_neZero e
  have hcount := prefixCard_le_fibers hx hlab hT
  -- Each chosen class misses at most `D` positions.
  have hle (c : ZMod e) : (classFiber S x e φ c).card ≤ φ := by
    simpa using Finset.card_le_card (classFiber_subset S x e φ c)
  have hmiss (c : ZMod e) (hc : c ∈ A) :
      φ - (classFiber S x e φ c).card ≤ A.card * (φ + 2) - semigroupPrefixCard S T := by
    have hsplit := Finset.add_sum_erase A (fun c' => (classFiber S x e φ c').card + 2) hc
    have hrest : ∑ c' ∈ A.erase c, ((classFiber S x e φ c').card + 2) ≤
        (A.card - 1) * (φ + 2) := by
      calc ∑ c' ∈ A.erase c, ((classFiber S x e φ c').card + 2)
          ≤ ∑ c' ∈ A.erase c, (φ + 2) := Finset.sum_le_sum fun c' _ => by have := hle c'; omega
        _ = (A.card - 1) * (φ + 2) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hc, smul_eq_mul]
    have hA1 : 1 ≤ A.card := Finset.card_pos.mpr ⟨c, hc⟩
    have hAφ : (A.card - 1) * (φ + 2) + (φ + 2) = A.card * (φ + 2) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hA1]
    have := hle c
    omega
  -- The class starts and the quotient offset of the target.
  have hw (i : Fin 4) : x ≤ classStart x e (r i) ∧ classStart x e (r i) < x + e :=
    ⟨Nat.le_add_right _ _, classStart_lt (r i)⟩
  have hw0 := hw 0; have hw1 := hw 1; have hw2 := hw 2; have hw3 := hw 3
  have hW : classStart x e (r 0) + classStart x e (r 1) +
      (classStart x e (r 2) + classStart x e (r 3)) ≤ n := by
    have : 0 ≤ e * (4 * (A.card * (φ + 2) - semigroupPrefixCard S T)) := Nat.zero_le _
    omega
  have hWn : ((classStart x e (r 0) + classStart x e (r 1) +
      (classStart x e (r 2) + classStart x e (r 3)) : ℕ) : ZMod e) = n := by
    simp only [Nat.cast_add, classStart_cast, hn]
  obtain ⟨g, hg⟩ := (Nat.modEq_iff_dvd' hW).mp ((ZMod.natCast_eq_natCast_iff _ n e).mp hWn)
  -- The four fibers reach the offset `g`.
  have hgD : 4 * (A.card * (φ + 2) - semigroupPrefixCard S T) ≤ g := by
    refine Nat.le_of_mul_le_mul_left ?_ he
    rw [← hg]
    omega
  have hgφ : g + 4 * (A.card * (φ + 2) - semigroupPrefixCard S T) + 4 ≤ 4 * φ := by
    refine Nat.le_of_mul_le_mul_left ?_ he
    rw [Nat.mul_add, Nat.mul_add, ← hg]
    have : e * (4 * φ) = 4 * e * φ := by ring
    omega
  have hd0 := hmiss (r 0) (hr 0); have hd1 := hmiss (r 1) (hr 1)
  have hd2 := hmiss (r 2) (hr 2); have hd3 := hmiss (r 3) (hr 3)
  obtain ⟨i₀, h₀, i₁, h₁, i₂, h₂, i₃, h₃, hsum⟩ :=
    run_four (G := fun i => classFiber S x e φ (r i)) (φ := φ) (g := g)
      (fun i => classFiber_subset S x e φ (r i)) (by omega) (by omega) (by omega) (by omega)
  have hmem (i : Fin 4) {k : ℕ} (hk : k ∈ classFiber S x e φ (r i)) :
      classStart x e (r i) + e * k ∈ S :=
    (Finset.mem_filter.mp hk).2
  have hn' : n = (classStart x e (r 0) + e * i₀) + (classStart x e (r 1) + e * i₁) +
      ((classStart x e (r 2) + e * i₂) + (classStart x e (r 3) + e * i₃)) := by
    have : n = classStart x e (r 0) + classStart x e (r 1) +
        (classStart x e (r 2) + classStart x e (r 3)) + e * g := by omega
    rw [this, ← hsum]
    ring
  rw [hn']
  exact S.add_mem (S.add_mem (hmem 0 h₀) (hmem 1 h₁)) (S.add_mem (hmem 2 h₂) (hmem 3 h₃))

/-- **Four labels by Kneser.** If `0 ∈ A ⊆ ℤ/e`, `3 |A| > e`, and `b` reduces to zero modulo
every divisor of `e` below six, then `b` is a sum of four labels of `A`. Otherwise the
stabilizer quotient of `4 A`, of order `q`, has an image `A'` with `3 |A'| > q` and
`4 |A'| ≤ q + 2`, so `q < 6`. -/
theorem exists_four_of_three {e : ℕ} [NeZero e] {A : Finset (ZMod e)} (h0 : (0 : ZMod e) ∈ A)
    (hcard : e < 3 * A.card) {b : ZMod e} (hb : ∀ q : ℕ, q ∣ e → q < 6 → (b.cast : ZMod q) = 0) :
    ∃ r : Fin 4 → ZMod e, (∀ i, r i ∈ A) ∧ b = r 0 + r 1 + (r 2 + r 3) := by
  classical
  by_contra hno
  have hb4 : b ∉ sumFinset (fun _ : Fin 4 => A) := by
    intro hmem
    change b ∈ (((0 + A) + A) + A) + A at hmem
    rw [zero_add] at hmem
    obtain ⟨u, hu, r₃, hr₃, rfl⟩ := Finset.mem_add.mp hmem
    obtain ⟨v, hv, r₂, hr₂, rfl⟩ := Finset.mem_add.mp hu
    obtain ⟨r₀, hr₀, r₁, hr₁, rfl⟩ := Finset.mem_add.mp hv
    refine hno ⟨![r₀, r₁, r₂, r₃], fun i => ?_, by simp [add_assoc]⟩
    fin_cases i <;> assumption
  obtain ⟨q, hqe, hq0, hiff, -, -, hrank, hcap⟩ :=
    kneserZModQuotient e 4 (fun _ => A) (by decide) fun _ => ⟨0, h0⟩
  set A' := A.image (ZMod.cast : ZMod e → ZMod q)
  have hr := hrank b hb4
  simp only [Fin.sum_const, smul_eq_mul] at hr
  have hc := hcap 0
  -- The image has more than a third of the quotient.
  have hthird : q < 3 * A'.card := by
    refine Nat.lt_of_mul_lt_mul_left (a := e) ?_
    calc e * q < 3 * A.card * q := Nat.mul_lt_mul_of_pos_right hcard hq0
      _ = 3 * (A.card * q) := by ring
      _ ≤ 3 * (A'.card * e) := Nat.mul_le_mul_left 3 hc
      _ = e * (3 * A'.card) := by ring
  have hq6 : q < 6 := by omega
  have hbq := hb q hqe hq6
  apply hb4
  rw [hiff, hbq]
  have hA'0 : (0 : ZMod q) ∈ A' := Finset.mem_image.mpr ⟨0, h0, ZMod.cast_zero⟩
  change (0 : ZMod q) ∈ (((0 + A') + A') + A') + A'
  simpa using Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add
    (Finset.add_mem_add (Finset.mem_zero.mpr rfl) hA'0) hA'0) hA'0) hA'0

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **Fourfold filling in the limit.** On a standing profile of scale `a`, let every positive
member through `T n ~ t n` have a label in `A` modulo `e`, and let the target's label eventually
be the sum of four labels of `A`. With `D = |A| (t - a) - e P(t)`, the gates
`4 a + 4 D₊ < 1` and `1 + 4 D₊ < 4 t` cannot both hold. -/
theorem fourfold_false (hP : StandingProfile U S P a) {e : ℕ} [NeZero e]
    {A : Finset (ZMod e)} {r : Fin 4 → ZMod e} (hr : ∀ i, r i ∈ A)
    (hn : ∀ᶠ n : ℕ in U, (n : ZMod e) = r 0 + r 1 + (r 2 + r 3)) {T : ℕ → ℕ} {t : ℝ}
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hlab : ∀ᶠ n in U, ∀ z ∈ S n, 0 < z → z ≤ T n → (z : ZMod e) ∈ A)
    (hlo : 4 * a + 4 * max 0 ((A.card : ℝ) * (t - a) - e * P t) < 1)
    (hhi : 1 + 4 * max 0 ((A.card : ℝ) * (t - a) - e * P t) < 4 * t) : False := by
  classical
  have hl := hP.le_atTop
  have he : 0 < e := Nat.pos_of_neZero e
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  set D := (A.card : ℝ) * (t - a) - e * P t
  have hD0 := le_max_left 0 D
  have hDD := le_max_right 0 D
  obtain ⟨x, hxdef⟩ : ∃ x : ℕ → ℕ, ∀ n, x n = leastPositive (S n) := ⟨_, fun _ => rfl⟩
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℕ → ℕ, ∀ n, φ n = (T n - x n) / e - 1 := ⟨_, fun _ => rfl⟩
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ → ℕ, ∀ n, N n = semigroupPrefixCard (S n) (T n) :=
    ⟨_, fun _ => rfl⟩
  have hx : Tendsto (fun n => (x n : ℝ) / n) U (𝓝 a) := by simpa only [hxdef] using hP.scale
  have hxS (n : ℕ) : ∀ z ∈ S n, 0 < z → x n ≤ z := fun z hz hz0 => by
    rw [hxdef]; exact Nat.sInf_le ⟨hz0, hz⟩
  have hTφ (n : ℕ) : T n < x n + e * (φ n + 2) := by
    have h1 := Nat.lt_mul_div_succ (T n - x n) he
    have h2 : e * ((T n - x n) / e + 1) ≤ e * (φ n + 2) :=
      Nat.mul_le_mul_left e (by rw [hφdef]; omega)
    omega
  have hzero (c : ℝ) : Tendsto (fun n : ℕ => c / n) U (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat c).mono_left hl
  have hat : a < t := by linarith
  -- The positions per class grow like `(t - a)/e`.
  have hφ : Tendsto (fun n => (φ n : ℝ) / n) U (𝓝 ((t - a) / e)) := by
    have hmain : Tendsto (fun n => ((T n : ℝ) / n - (x n : ℝ) / n) / e) U (𝓝 ((t - a) / e)) :=
      (hT.sub hx).div_const _
    have herr : Tendsto (fun n => ((φ n : ℝ) - ((T n : ℝ) - x n) / e) / n) U (𝓝 0) := by
      refine tendsto_div_of_abs_sub_le hl (K := 2) ?_
      filter_upwards [(hT.sub hx).eventually (lt_mem_nhds (sub_pos.mpr hat)),
        hl (eventually_gt_atTop 0)] with n hn hnpos
      have hn' : (0 : ℝ) < n := by exact_mod_cast hnpos
      have hxT : x n ≤ T n := by
        have h' : (x n : ℝ) / n < (T n : ℝ) / n := by linarith
        have := (div_lt_div_iff_of_pos_right hn').mp h'
        exact_mod_cast this.le
      have hq1 : e * ((T n - x n) / e) ≤ T n - x n := Nat.mul_div_le _ _
      have hq2 : T n - x n < e * ((T n - x n) / e + 1) := Nat.lt_mul_div_succ _ he
      have hφq : φ n ≤ (T n - x n) / e ∧ (T n - x n) / e ≤ φ n + 1 := by
        rw [hφdef]; generalize (T n - x n) / e = q; omega
      have hTx : ((T n - x n : ℕ) : ℝ) = (T n : ℝ) - x n := Nat.cast_sub hxT
      have r1 : (e : ℝ) * (((T n - x n) / e : ℕ) : ℝ) ≤ (T n : ℝ) - x n := by
        rw [← hTx]; exact_mod_cast hq1
      have r2 : (T n : ℝ) - x n < e * ((((T n - x n) / e : ℕ) : ℝ) + 1) := by
        rw [← hTx]; exact_mod_cast hq2
      have r3 : (φ n : ℝ) ≤ (((T n - x n) / e : ℕ) : ℝ) := by exact_mod_cast hφq.1
      have r4 : (((T n - x n) / e : ℕ) : ℝ) ≤ φ n + 1 := by exact_mod_cast hφq.2
      have d1 : (((T n - x n) / e : ℕ) : ℝ) ≤ ((T n : ℝ) - x n) / e := by
        rw [le_div_iff₀ he']; linarith
      have d2 : ((T n : ℝ) - x n) / e ≤ (((T n - x n) / e : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ he']; linarith
      rw [zero_mul, sub_zero, abs_le]
      constructor <;> linarith
    have h := hmain.add herr
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hl (eventually_gt_atTop 0)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring
  have hN : Tendsto (fun n => (N n : ℝ) / n) U (𝓝 (P t)) := by
    simpa only [hNdef] using profileAlongCutoffs U S P hP.toIsProfile T t hT
  -- The total missing count `Dr n` grows like `D/e`.
  obtain ⟨Dr, hDrdef⟩ : ∃ Dr : ℕ → ℝ, ∀ n, Dr n = A.card * ((φ n : ℝ) + 2) - N n :=
    ⟨_, fun _ => rfl⟩
  have hDr : Tendsto (fun n => Dr n / n) U (𝓝 (D / e)) := by
    have h := ((hφ.const_mul (A.card : ℝ)).add ((hzero 2).const_mul (A.card : ℝ))).sub hN
    have hval : (A.card : ℝ) * ((t - a) / e) + (A.card : ℝ) * 0 - P t = D / e := by
      simp only [D]
      field_simp
      ring
    rw [hval] at h
    refine h.congr fun n => ?_
    rw [hDrdef]
    ring
  have hcast (n : ℕ) : ((A.card * (φ n + 2) - N n : ℕ) : ℝ) = max (Dr n) 0 := by
    rw [natCast_sub_eq_max, hDrdef]
    push_cast
    rfl
  have hmaxdiv (n : ℕ) : max (Dr n / n) 0 = max (Dr n) 0 / n := by
    rw [← max_div_div_right (Nat.cast_nonneg _), zero_div]
  have hmaxlim : 4 * (e : ℝ) * max (D / e) 0 = 4 * max 0 D := by
    rcases le_total D 0 with h | h
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h he'.le), max_eq_left h]
      ring
    · rw [max_eq_left (div_nonneg h he'.le), max_eq_right h]
      field_simp
  -- The two gates hold eventually.
  have hlo' : Tendsto (fun n : ℕ => (4 * (x n : ℝ) + 4 * e + 4 * e * max (Dr n) 0 - n) / n) U
      (𝓝 (4 * a + 4 * max 0 D - 1)) := by
    have h := ((((hx.const_mul 4).add ((hzero e).const_mul 4)).add
      (((hDr.max (tendsto_const_nhds (x := (0 : ℝ)))).const_mul (4 * (e : ℝ))))).sub
      (tendsto_const_nhds (x := (1 : ℝ))))
    rw [hmaxlim, mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [hl (eventually_gt_atTop 0)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [hmaxdiv]
    field_simp
  have hhi' : Tendsto (fun n : ℕ => ((n : ℝ) + 4 * e * max (Dr n) 0 + 4 * e - 4 * x n -
      4 * e * φ n) / n) U (𝓝 (1 + 4 * max 0 D - 4 * t)) := by
    have h := ((((tendsto_const_nhds (x := (1 : ℝ))).add
      ((hDr.max (tendsto_const_nhds (x := (0 : ℝ)))).const_mul (4 * (e : ℝ)))).add
        ((hzero e).const_mul 4)).sub
      (hx.const_mul 4)).sub (hφ.const_mul (4 * (e : ℝ)))
    have hval : 1 + 4 * max 0 D + 4 * 0 - 4 * a - 4 * (e : ℝ) * ((t - a) / e) =
        1 + 4 * max 0 D - 4 * t := by
      field_simp
      ring
    rw [hmaxlim, hval] at h
    refine h.congr' ?_
    filter_upwards [hl (eventually_gt_atTop 0)] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [hmaxdiv]
    field_simp
  obtain ⟨n, ⟨⟨⟨hlab_n, hn_n⟩, hlo_n, hhi_n⟩, hpos⟩, homit⟩ :=
    ((((hlab.and hn).and ((hlo'.eventually
      (gt_mem_nhds (show 4 * a + 4 * max 0 D - 1 < 0 by linarith))).and
      (hhi'.eventually (gt_mem_nhds (show 1 + 4 * max 0 D - 4 * t < 0 by linarith))))).and
      (hl (eventually_gt_atTop 0))).and hP.omits).exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hpos
  have hlo_r : 4 * (x n : ℝ) + 4 * e + 4 * e * max (Dr n) 0 < n := by
    have := (div_lt_iff₀ hn').mp hlo_n
    linarith
  have hhi_r : (n : ℝ) + 4 * e * max (Dr n) 0 + 4 * e < 4 * x n + 4 * e * φ n := by
    have := (div_lt_iff₀ hn').mp hhi_n
    linarith
  apply homit
  have hNn := hNdef n
  refine mem_of_fourfold (hxS n) hlab_n (hTφ n) hr hn_n ?_ ?_ <;> rw [← hNn]
  · have : ((4 * (x n + e) + e * (4 * (A.card * (φ n + 2) - N n)) : ℕ) : ℝ) ≤ n := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hcast]
      push_cast
      linarith
    exact_mod_cast this
  · have : ((n + e * (4 * (A.card * (φ n + 2) - N n)) + 4 * e : ℕ) : ℝ) ≤
        ((4 * x n + 4 * e * φ n : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hcast]
      push_cast
      linarith
    exact_mod_cast this

/-- **The unsaturated top triple.** On multiples of 420, for an actual period `y` of scale `Y`, a
cutoff `t` with `3 t ≤ 1 + Y`, `P(t) > (t - a)/3` and `8 a + 4 t ≤ 3 ≤ 8 t + 4 a` has
`Z_Y(t) ≤ Y/3`. -/
theorem topTriple_le (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) {y : ℕ → ℕ}
    {Y : ℝ} (hy : IsActualPeriod U S y Y) {t : ℝ} (hbudget : 3 * t ≤ 1 + Y)
    (hmass : (t - a) / 3 < P t) (hlo : 8 * a + 4 * t ≤ 3) (hhi : 3 ≤ 8 * t + 4 * a) :
    3 * windowMass P Y t ≤ Y := by
  classical
  by_contra! hsat
  have hl := hP.le_atTop
  have hY := hy.pos
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun n => by positivity
  have hzero := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale
  have hat : a < t := by
    by_contra! h
    rw [windowMass, hzero t h, hzero (t - Y) (by linarith)] at hsat
    linarith
  set tt : Fin 3 → ℝ := fun _ => t with httdef
  have htsum : ∑ i, tt i = 3 * t := by
    simp only [tt, Fin.sum_const, nsmul_eq_mul]
    norm_num
  obtain ⟨T, -, hTlim, hTbud, hTnest, -⟩ := inwardTrim U S P y Y (fun n => n) 1 3 tt
    hP.toIsProfile hy (tendsto_natCast_div_self hl) (by linarith)
    (fun _ => by simp only [tt]; linarith) (by rw [htsum]; exact hbudget)
  set δ := 3 * windowMass P Y t - Y with hδdef
  have hδ : 0 < δ := by linarith
  have hsum : ∑ i, windowMass P Y (tt i) = Y + δ := by
    simp only [tt, Fin.sum_const, nsmul_eq_mul, δ]
    push_cast
    ring
  obtain ⟨e, b, A, θ, he, -, -, hev, -, ⟨h0, hcardA, -, hnest⟩, -, -, -⟩ :=
    saturatedTriple U S P a y Y δ tt T hP h420 hy hTlim hTbud
      (fun i j h => Eventually.of_forall (hTnest i j h)) hsum hδ
  have : NeZero e := ⟨he.ne'⟩
  have hA (i : Fin 3) : A i = A 0 :=
    Finset.Subset.antisymm (hnest i 0 le_rfl) (hnest 0 i le_rfl)
  rw [Fin.sum_univ_three, hA 1, hA 2] at hcardA
  -- Every member through the cutoff has a label in the common support.
  have hlab : ∀ᶠ n in U, ∀ z ∈ S n, 0 < z → z ≤ T 0 n → (z : ZMod e) ∈ A 0 := by
    filter_upwards [hev] with n hn z hz _ hzT
    rw [← hn.2.2.1 0, ← ZMod.cast_natCast hn.1 z]
    exact Finset.mem_image_of_mem _ (natCast_mem_rowResidues hz hzT)
  -- The target's label is a sum of four labels of the support.
  obtain ⟨n₀, hn₀, h420₀⟩ := (hev.and h420).exists
  obtain ⟨r, hr, hb⟩ := exists_four_of_three (h0 0) (by omega) (b := b) fun q hq hq6 => by
    rw [← hn₀.2.1, ZMod.cast_natCast hq, ZMod.natCast_eq_zero_iff]
    have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hq he
    exact Nat.dvd_trans (by interval_cases q <;> decide) h420₀
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hcard' : 3 * ((A 0).card : ℝ) = e + 1 := by
    exact_mod_cast (by omega : 3 * (A 0).card = e + 1)
  -- The missing count is below a third of the width.
  have hD : max 0 (((A 0).card : ℝ) * (t - a) - e * P t) < (t - a) / 3 := by
    refine max_lt (by linarith) ?_
    nlinarith
  exact fourfold_false hP hr (hev.mono fun n hn => hn.2.1.trans hb) (hTlim 0) hlab
    (by linarith) (by linarith)

end Erdos361.T7
