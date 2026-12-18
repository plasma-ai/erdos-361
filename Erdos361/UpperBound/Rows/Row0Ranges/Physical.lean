module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.ChargedFibers
import Erdos361.UpperBound.Rows.Row0Ranges.WordRanks
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! # The physical bound of a window at a fixed order

Take an actual period `Y` and a fixed order `e ∣ Y`, and let
the labels `C` of the prefix through `T` have rank `ρ`. Each label of `C` has a fiber of
`φ = Y / e` integers in the last window through `T`, and the window counts the members of these
fibers: `ρ φ` less the holes `G` of the fibers (`card_add_sum_windowHoles`).

When `H` copies of `C` reach the target `n` (Kneser's quotient under the forcing condition,
`mem_sumFinset_of_forcing`) and `2 G < φ`, two fibers fill the tail of the sum of their labels
from the height of their holes (`mem_of_two_fibers`), and each other copy takes the least member
of its fiber (`exists_mem_le_of_holes`). The target is then reached unless
`n < H (T - Y + e + e G)` (`lt_of_physical_tail`). In the limit, the window through `t` holds
at most `(ρ - 1/2) y/e`, or at most `(t + (ρ - 1) y - 1/H)/e` (`physOrder_le`). -/

@[expose] public section

open Filter Topology
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Row0Ranges

open Shared

/-! ## Filled tails from two fibers -/

/-- **A cyclic run of two fibers.** Two subsets of `[0, φ)` with `d₀ + d₁ < φ` missing values
sum, up to a multiple of `φ`, to every integer of `[d₀ + d₁, d₀ + d₁ + φ)`: inside the interval
of sums of `exists_add_eq_of_holes`, and above it through the residues modulo `φ`, where the two
sets meet every class. -/
theorem run_two_cyclic {G₀ G₁ : Finset ℕ} {φ r : ℕ} (h₀ : G₀ ⊆ Finset.range φ)
    (h₁ : G₁ ⊆ Finset.range φ) (hD : φ - G₀.card + (φ - G₁.card) + 1 ≤ φ) (hr : r < φ) :
    ∃ i ∈ G₀, ∃ j ∈ G₁, ∃ c : ℕ, i + j + φ * c = φ - G₀.card + (φ - G₁.card) + r := by
  classical
  have hc₀ : G₀.card ≤ φ := by simpa using Finset.card_le_card h₀
  have hc₁ : G₁.card ≤ φ := by simpa using Finset.card_le_card h₁
  set D := φ - G₀.card + (φ - G₁.card) with hDdef
  by_cases hlow : D + r + D + 2 ≤ φ + φ
  · obtain ⟨i, hi, j, hj, hij⟩ := exists_add_eq_of_holes (g := D + r) h₀ h₁ (by omega)
      (by omega) (by omega) (by omega)
    exact ⟨i, hi, j, hj, 0, by omega⟩
  -- Above the interval, the residues of the two sets modulo `φ` meet every class.
  have hφ : 0 < φ := by omega
  have : NeZero φ := ⟨hφ.ne'⟩
  have hinj {G : Finset ℕ} (hG : G ⊆ Finset.range φ) :
      (G.image (fun i : ℕ => (i : ZMod φ))).card = G.card := by
    refine Finset.card_image_of_injOn fun i hi j hj hij => ?_
    have hi' := Finset.mem_range.mp (hG hi)
    have hj' := Finset.mem_range.mp (hG hj)
    have := (ZMod.natCast_eq_natCast_iff' i j φ).mp hij
    rwa [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at this
  obtain ⟨a, ha, b, hb, hij⟩ := exists_add_eq_of_card_lt
    (A := G₀.image (fun i : ℕ => (i : ZMod φ))) (B := G₁.image (fun i : ℕ => (i : ZMod φ)))
    (by rw [ZMod.card, hinj h₀, hinj h₁]; omega) ((D + r : ℕ) : ZMod φ)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
  have hi' := Finset.mem_range.mp (h₀ hi)
  have hj' := Finset.mem_range.mp (h₁ hj)
  rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff'] at hij
  have hq₁ : (i + j) / φ < 2 := (Nat.div_lt_iff_lt_mul hφ).mpr (by omega)
  have hq₂ : 1 ≤ (D + r) / φ := (Nat.le_div_iff_mul_le hφ).mpr (by omega)
  obtain ⟨c, hc⟩ : ∃ c, (D + r) / φ = (i + j) / φ + c := ⟨(D + r) / φ - (i + j) / φ, by omega⟩
  refine ⟨i, hi, j, hj, c, ?_⟩
  have h₁ := Nat.div_add_mod (i + j) φ
  have h₂ := Nat.div_add_mod (D + r) φ
  rw [hc, Nat.mul_add] at h₂
  omega

/-- The offsets `g < φ` of a label at which the fiber from `w` has a member of `S`. -/
private noncomputable def offsets (S : AddSubmonoid ℕ) (e φ : ℕ) (w : ℤ) : Finset ℕ := by
  classical
  exact (Finset.range φ).filter (fun g : ℕ => ∃ m ∈ S, (m : ℤ) = w + e * g)

/-- The offsets of `offsets` are those below `φ` with a member. -/
private theorem mem_offsets {S : AddSubmonoid ℕ} {e φ g : ℕ} {w : ℤ} :
    g ∈ offsets S e φ w ↔ g < φ ∧ ∃ m ∈ S, (m : ℤ) = w + e * g := by
  classical
  unfold offsets
  rw [Finset.mem_filter, Finset.mem_range]

/-- A fiber misses at least as many offsets as it has holes. -/
private theorem sub_card_offsets_le {S : AddSubmonoid ℕ} {y e T : ℕ} {α : ZMod e} {w : ℤ}
    (he : 0 < e) (hey : e ∣ y)
    (hw : ((w : ℤ) : ZMod e) = α ∧ (T : ℤ) - y < w ∧ w ≤ (T : ℤ) - y + e) :
    y / e - (offsets S e (y / e) w).card ≤ windowHoles S y e T α := by
  classical
  have := card_windowFiber_le (S := S) (T := T) (G := offsets S e (y / e) w) he hey hw
    fun g hg hm => mem_offsets.mpr ⟨hg, hm⟩
  unfold windowHoles
  omega

/-- **Two fibers fill a tail**. If the fibers of two labels in the last window of
`y ∈ S` through `T` miss fewer than `y / e` integers in total, every `z ≡ α₀ + α₁` from
`w₀ + w₁ + e (d₀ + d₁)` is in `S`, where `w` are the least integers of the labels in the window
and `d` their holes. -/
theorem mem_of_two_fibers {S : AddSubmonoid ℕ} {y e T : ℕ} {α₀ α₁ : ZMod e} {w₀ w₁ : ℤ}
    (hy : y ∈ S) (he : 0 < e) (hey : e ∣ y)
    (hw₀ : ((w₀ : ℤ) : ZMod e) = α₀ ∧ (T : ℤ) - y < w₀ ∧ w₀ ≤ (T : ℤ) - y + e)
    (hw₁ : ((w₁ : ℤ) : ZMod e) = α₁ ∧ (T : ℤ) - y < w₁ ∧ w₁ ≤ (T : ℤ) - y + e)
    (hholes : windowHoles S y e T α₀ + windowHoles S y e T α₁ < y / e) {z : ℕ}
    (hz : (z : ZMod e) = α₀ + α₁)
    (hzw : w₀ + w₁ + e * ((windowHoles S y e T α₀ + windowHoles S y e T α₁ : ℕ) : ℤ) ≤ z) :
    z ∈ S := by
  classical
  have hyφ : e * (y / e) = y := Nat.mul_div_cancel' hey
  have hd₀ := sub_card_offsets_le (S := S) he hey hw₀
  have hd₁ := sub_card_offsets_le (S := S) he hey hw₁
  set φ := y / e with hφdef
  have hdvd : (e : ℤ) ∣ (z : ℤ) - (w₀ + w₁) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, hz, Int.cast_add, hw₀.1,
      hw₁.1]
  refine mem_of_run hy hyφ (by omega) he
    (D := φ - (offsets S e φ w₀).card + (φ - (offsets S e φ w₁).card)) (fun r hr => ?_) hdvd ?_
  · have hsub (w : ℤ) : offsets S e φ w ⊆ Finset.range φ := fun g hg =>
      Finset.mem_range.mpr (mem_offsets.mp hg).1
    obtain ⟨i, hi, j, hj, c, hij⟩ := run_two_cyclic (hsub w₀) (hsub w₁) (by omega) hr
    obtain ⟨-, m₀, hm₀S, hm₀⟩ := mem_offsets.mp hi
    obtain ⟨-, m₁, hm₁S, hm₁⟩ := mem_offsets.mp hj
    refine ⟨m₀ + m₁ + c * y, S.add_mem (S.add_mem hm₀S hm₁S)
      (by simpa only [smul_eq_mul] using S.nsmul_mem hy c), ?_⟩
    have hij' : (i : ℤ) + j + φ * c =
        ((φ - (offsets S e φ w₀).card + (φ - (offsets S e φ w₁).card) + r : ℕ) : ℤ) := by
      exact_mod_cast hij
    have hyφ' : (e : ℤ) * φ = y := by exact_mod_cast hyφ
    push_cast at hij' ⊢
    linear_combination hm₀ + hm₁ + e * hij' - c * hyφ'
  · refine le_trans ?_ hzw
    have hD : ((φ - (offsets S e φ w₀).card + (φ - (offsets S e φ w₁).card) : ℕ) : ℤ) ≤
        ((windowHoles S y e T α₀ + windowHoles S y e T α₁ : ℕ) : ℤ) := by
      exact_mod_cast (by omega : φ - (offsets S e φ w₀).card + (φ - (offsets S e φ w₁).card) ≤
        windowHoles S y e T α₀ + windowHoles S y e T α₁)
    have he' : (0 : ℤ) ≤ e := by positivity
    have := mul_le_mul_of_nonneg_left hD he'
    linarith

/-- **The least member of a fiber.** A label whose fiber in the last window through `T` misses
`d < y / e` integers has a member of `S` at most `w + e d`, where `w` is its least integer in
the window. -/
theorem exists_mem_le_of_holes {S : AddSubmonoid ℕ} {y e T : ℕ} {α : ZMod e} {w : ℤ}
    (he : 0 < e) (hey : e ∣ y)
    (hw : ((w : ℤ) : ZMod e) = α ∧ (T : ℤ) - y < w ∧ w ≤ (T : ℤ) - y + e)
    (hholes : windowHoles S y e T α < y / e) :
    ∃ m ∈ S, (m : ZMod e) = α ∧ (m : ℤ) ≤ w + e * windowHoles S y e T α := by
  classical
  have hG := sub_card_offsets_le (S := S) he hey hw
  -- Some offset at most the number of holes is occupied.
  obtain ⟨g, hg, hgd⟩ : ∃ g ∈ offsets S e (y / e) w, g ≤ windowHoles S y e T α := by
    by_contra hnone
    push Not at hnone
    have hsub : offsets S e (y / e) w ⊆ Finset.Ico (windowHoles S y e T α + 1) (y / e) :=
      fun g hg => Finset.mem_Ico.mpr ⟨by have := hnone g hg; omega, (mem_offsets.mp hg).1⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Ico] at this
    omega
  obtain ⟨-, m, hmS, hm⟩ := mem_offsets.mp hg
  refine ⟨m, hmS, ?_, ?_⟩
  · have h := congrArg (fun z : ℤ => (z : ZMod e)) hm
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero] at h
    rw [h, hw.1]
  · have : (e : ℤ) * g ≤ e * windowHoles S y e T α := by
      exact_mod_cast Nat.mul_le_mul_left e hgd
    linarith

/-- **A window by all its fibers.** With `e ∣ Y`, the last window through `T` counts the members
of the fibers of its labels: `Y / e` for each label, less the holes of all fibers. -/
theorem card_add_sum_windowHoles {S : AddSubmonoid ℕ} {Y e T : ℕ} (hYS : Y ∈ S) (hY : 0 < Y)
    (he : 0 < e) (hey : e ∣ Y) :
    (rowResidues S Y T).card + ∑ c ∈ rowResidues S e T, windowHoles S Y e T c =
      (rowResidues S e T).card * (Y / e) := by
  classical
  set A := rowResidues S e T
  have hmaps : ((rowResidues S Y T : Finset (ZMod Y)) : Set (ZMod Y)).MapsTo
      (ZMod.cast : ZMod Y → ZMod e) A := by
    intro r hr
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr)
    obtain ⟨hzT, hzS⟩ := Finset.mem_filter.mp hz
    rw [ZMod.cast_natCast hey]
    exact natCast_mem_rowResidues hzS (Nat.lt_succ_iff.mp (Finset.mem_range.mp hzT))
  have hcount : (rowResidues S Y T).card = ∑ c ∈ A, (windowFiber S Y e T c).card :=
    (Finset.card_eq_sum_card_fiberwise hmaps).trans
      (Finset.sum_congr rfl fun c _ =>
        (card_windowFiber_eq_card_rowResidues_filter hYS hY hey c).symm)
  have hfull : ∀ c ∈ A, (windowFiber S Y e T c).card + windowHoles S Y e T c = Y / e :=
    fun c _ => by
      have := card_windowFiber_le_period (S := S) (T := T) hY he hey c
      unfold windowHoles
      omega
  rw [hcount, ← Finset.sum_add_distrib, Finset.sum_congr rfl hfull, Finset.sum_const,
    smul_eq_mul]

/-! ## The forcing arity and the physical tail -/

/-- **Forcing arity**. Labels `C ∋ 0` of rank `ρ` modulo `e` reach every multiple of
`60060` in `H` copies when each divisor `q` of `e` not dividing `60060` has
`q + H < H ⌈ρ q / e⌉ + 2`. Otherwise Kneser's quotient of order `q` would hold `H` copies of at
least `⌈ρ q / e⌉` labels each, within the bound `q + H - 2`; a quotient order dividing `60060`
divides the target. -/
theorem mem_sumFinset_of_forcing {e H ρ : ℕ} [NeZero e] {C : Finset (ZMod e)}
    (h0 : (0 : ZMod e) ∈ C) (hC : C.card = ρ) (hH : 1 ≤ H)
    (hforce : ∀ q ∈ Nat.divisors e, ¬ q ∣ 60060 → q + H < H * ((ρ * q + e - 1) / e) + 2)
    {n : ℕ} (hn : 60060 ∣ n) : (n : ZMod e) ∈ sumFinset (fun _ : Fin H => C) := by
  classical
  by_contra hmiss
  obtain ⟨q, hqe, hq0, hiff, -, -, hcard, hscale⟩ :=
    Shared.kneserZModQuotient e H (fun _ => C) hH (fun _ => ⟨0, h0⟩)
  by_cases hq : q ∣ 60060
  · -- The target is zero in the quotient, where the copies of `0` reach it.
    refine hmiss ((hiff _).mpr ?_)
    rw [ZMod.cast_natCast hqe, (ZMod.natCast_eq_zero_iff n q).mpr (dvd_trans hq hn)]
    exact (mem_sumFinset_iff _ _).mpr
      ⟨fun _ => 0, fun _ => Finset.mem_image.mpr ⟨0, h0, ZMod.cast_zero⟩, by simp⟩
  · have hsum := hcard _ hmiss
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    have hsc := hscale ⟨0, by omega⟩
    rw [hC] at hsc
    have he : 0 < e := Nat.pos_of_ne_zero (NeZero.ne e)
    have hceil : (ρ * q + e - 1) / e ≤ (C.image (ZMod.cast : ZMod e → ZMod q)).card := by
      refine Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul he).mpr ?_)
      rw [Nat.succ_mul]
      omega
    have := hforce q (Nat.mem_divisors.mpr ⟨hqe, NeZero.ne e⟩) hq
    have := Nat.mul_le_mul_left H hceil
    omega

/-- **The physical tail**. Let `H ≥ 2` copies of the labels through `T` reach the
target `n ∉ S` modulo `e ∣ Y`, for `Y ∈ S`, and let the fibers of these labels in the last window
through `T` miss `G` integers with `2 G < Y / e`. Two copies fill the tail of their label from
the holes of their fibers, and each other copy takes the least member of its fiber, so
`n < H (T - Y + e + e G)`. -/
theorem lt_of_physical_tail {S : AddSubmonoid ℕ} {n Y e T H : ℕ} (hYS : Y ∈ S) (he : 0 < e)
    (hey : e ∣ Y) (hn : n ∉ S) (hH : 2 ≤ H)
    (hmem : (n : ZMod e) ∈ sumFinset (fun _ : Fin H => rowResidues S e T))
    (hhalf : 2 * ∑ c ∈ rowResidues S e T, windowHoles S Y e T c < Y / e) :
    (n : ℤ) < H * ((T : ℤ) - Y + e +
      e * ((∑ c ∈ rowResidues S e T, windowHoles S Y e T c : ℕ) : ℤ)) := by
  classical
  obtain ⟨K, rfl⟩ : ∃ K, H = K + 2 := ⟨H - 2, by omega⟩
  obtain ⟨f, hf, hsum⟩ := (mem_sumFinset_iff _ _).mp hmem
  set C := rowResidues S e T
  set G := ∑ c ∈ C, windowHoles S Y e T c
  have hd (c : ZMod e) (hc : c ∈ C) : windowHoles S Y e T c ≤ G :=
    Finset.single_le_sum (f := fun c => windowHoles S Y e T c) (fun _ _ => Nat.zero_le _) hc
  -- The least integer of each label in the window, and the least member of each fiber.
  choose w hw using fun c : ZMod e => exists_windowStart he T Y c
  have hleast (c : ZMod e) (hc : c ∈ C) :
      ∃ m ∈ S, (m : ZMod e) = c ∧ (m : ℤ) ≤ w c + e * windowHoles S Y e T c :=
    exists_mem_le_of_holes he hey (hw c) (by have := hd c hc; omega)
  choose! m hm using hleast
  set B : ℤ := (T : ℤ) - Y + e + e * G with hB
  have hcopy (c : ZMod e) (hc : c ∈ C) : w c + e * windowHoles S Y e T c ≤ B := by
    have := (hw c).2.2
    have : (e : ℤ) * windowHoles S Y e T c ≤ e * G := by
      exact_mod_cast Nat.mul_le_mul_left e (hd c hc)
    linarith
  by_contra hlt
  push Not at hlt
  push_cast at hlt
  -- The copies after the first two take their least members.
  set rest : ℕ := ∑ i : Fin K, m (f i.succ.succ) with hrest
  have hrestB : (rest : ℤ) ≤ K * B := by
    rw [hrest, Nat.cast_sum]
    calc ∑ i : Fin K, (m (f i.succ.succ) : ℤ) ≤ ∑ _i : Fin K, B :=
          Finset.sum_le_sum fun i _ =>
            ((hm _ (hf _)).2.2).trans (hcopy _ (hf _))
      _ = K * B := by simp
  have hpair : w (f 0) + w (f 1) +
      e * ((windowHoles S Y e T (f 0) + windowHoles S Y e T (f 1) : ℕ) : ℤ) ≤ 2 * B := by
    have h₀ := hcopy _ (hf 0)
    have h₁ := hcopy _ (hf 1)
    push_cast
    linarith
  have hlow (i : Fin (K + 2)) : 0 ≤ w (f i) + e * windowHoles S Y e T (f i) := by
    have := (hm _ (hf i)).2.2
    have : (0 : ℤ) ≤ m (f i) := Nat.cast_nonneg _
    linarith
  have hle : rest ≤ n := by
    have := hlow 0
    have := hlow 1
    have : (rest : ℤ) ≤ n := by push_cast at hpair; linarith
    exact_mod_cast this
  -- The first two copies fill the tail of their label, which holds `n - rest`.
  have hz : ((n - rest : ℕ) : ZMod e) = f 0 + f 1 := by
    have hcast : ∑ i : Fin K, ((m (f i.succ.succ) : ℕ) : ZMod e) = ∑ i : Fin K, f i.succ.succ :=
      Finset.sum_congr rfl fun i _ => (hm _ (hf _)).2.1
    rw [Nat.cast_sub hle, ← hsum, hrest, Nat.cast_sum, hcast, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.succ_zero_eq_one]
    ring
  have hzS : n - rest ∈ S := by
    refine mem_of_two_fibers hYS he hey (hw (f 0)) (hw (f 1)) ?_ hz ?_
    · have := hd _ (hf 0)
      have := hd _ (hf 1)
      omega
    · rw [Nat.cast_sub hle]
      linarith
  have hrestS : rest ∈ S := AddSubmonoid.sum_mem _ fun i _ => (hm _ (hf _)).1
  exact hn (by simpa [Nat.sub_add_cancel hle] using S.add_mem hzS hrestS)

/-! ## The physical bound in the limit -/

/-- **The physical bound**. Under omission on multiples of `60060`, let the labels
through `t` at a fixed order `e` dividing the actual period `Y` have rank at most `ρ`, and let
`H ≥ 2` copies of `ρ` labels reach every multiple of `60060` by the forcing condition. Then the
window of `Y` through `t` holds at most `(ρ - 1/2) y/e`, or at most
`(t + (ρ - 1) y - 1/H)/e`. -/
theorem physOrder_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n : ℕ in U, 60060 ∣ n) {Y : ℕ → ℕ} {y : ℝ}
    (hY : IsActualPeriod U S Y y) {t : ℝ} (ht : 0 ≤ t) {e ρ H : ℕ} (he : 0 < e) (hH : 2 ≤ H)
    (hey : ∀ᶠ n : ℕ in U, e ∣ Y n)
    (hrank : ∀ᶠ n : ℕ in U, (rowResidues (S n) e ⌊t * n⌋₊).card ≤ ρ)
    (hforce : ∀ q ∈ Nat.divisors e, ¬ q ∣ 60060 → q + H < H * ((ρ * q + e - 1) / e) + 2) :
    windowMass P y t ≤ max ((2 * ρ - 1) * y / (2 * e)) ((t + (ρ - 1) * y - 1 / H) / e) := by
  classical
  have hU := hP.le_atTop
  have hy : 0 < y := hY.pos
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have : NeZero e := ⟨he.ne'⟩
  set T : ℕ → ℕ := fun n => ⌊t * n⌋₊ with hTdef
  have hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) :=
    tendsto_div_of_abs_sub_le hU (Eventually.of_forall (abs_floor_sub_le ht))
  -- The window count `R` and the holes `G` of the fibers of its labels.
  obtain ⟨R, hR⟩ : ∃ R : ℕ → ℕ, ∀ n, R n = (rowResidues (S n) (Y n) (T n)).card :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ,
      ∀ n, G n = ∑ c ∈ rowResidues (S n) e (T n), windowHoles (S n) (Y n) e (T n) c :=
    ⟨_, fun _ => rfl⟩
  have hm : Tendsto (fun n => (R n : ℝ) / n) U (𝓝 (windowMass P y t)) := by
    simpa only [← hR] using projectedPrefixLimit U S P Y y hP.toIsProfile hY T t hT
  have hYpos : ∀ᶠ n in U, 0 < Y n := by
    filter_upwards [hY.tendsto.eventually (lt_mem_nhds hy)] with n hn
    exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at hn
  -- The window counts the fibers of its labels, less their holes.
  have hcount : ∀ᶠ n in U, R n + G n = (rowResidues (S n) e (T n)).card * (Y n / e) := by
    filter_upwards [hY.mem, hYpos, hey] with n hYn hY0 hen
    rw [hR, hG]
    exact card_add_sum_windowHoles hYn hY0 he hen
  have hrank' : ∀ᶠ n in U, (rowResidues (S n) e (T n)).card ≤ ρ := hrank
  have hn0 : ∀ᶠ n : ℕ in U, (0 : ℝ) < n := by
    filter_upwards [hU (eventually_gt_atTop 0)] with n hn
    exact_mod_cast hn
  by_cases hfew : ∀ᶠ n in U, 2 * R n + Y n / e ≤ 2 * (ρ * (Y n / e))
  · -- At most `ρ - 1/2` full fibers: `2 e Z + y ≤ 2 ρ y`.
    have hlim : 2 * e * windowMass P y t + y ≤ 2 * ρ * y := by
      refine le_of_tendsto_of_tendsto ((hm.const_mul (2 * (e : ℝ))).add hY.tendsto)
        (hY.tendsto.const_mul (2 * (ρ : ℝ))) ?_
      filter_upwards [hfew, hey, hn0] with n hn hen hn'
      obtain ⟨φ, hφ⟩ := hen
      have hYφ : (Y n : ℝ) = e * φ := by exact_mod_cast hφ
      rw [hφ, Nat.mul_div_cancel_left φ he] at hn
      have hreal : (2 * R n + φ : ℝ) ≤ 2 * (ρ * φ) := by exact_mod_cast hn
      have := mul_le_mul_of_nonneg_left hreal he'.le
      have key : (2 * e * R n + Y n : ℝ) ≤ 2 * ρ * Y n := by
        rw [hYφ]
        linarith
      have := div_le_div_of_nonneg_right key hn'.le
      convert this using 1 <;> ring
    refine le_max_of_le_left ?_
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- Otherwise the rank is `ρ` and the fibers miss less than half a fiber.
  have hmany := Ultrafilter.eventually_not.mpr hfew
  have hfull : ∀ᶠ n in U, (rowResidues (S n) e (T n)).card = ρ ∧ 2 * G n < Y n / e := by
    filter_upwards [hmany, hcount, hrank'] with n hn hcn hrn
    generalize Y n / e = φ at hn hcn ⊢
    generalize (rowResidues (S n) e (T n)).card = r at hcn hrn ⊢
    have hr : r = ρ := by
      by_contra hne
      have hlt : r + 1 ≤ ρ := by omega
      have := Nat.mul_le_mul_right φ hlt
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    subst hr
    exact ⟨rfl, by omega⟩
  have htail : ∀ᶠ n : ℕ in U,
      (n : ℝ) < H * ((T n : ℝ) - Y n + e + ρ * Y n - e * R n) := by
    filter_upwards [hfull, hcount, hY.mem, hey, hP.omits, hdiv] with n ⟨hr, hhalf⟩ hcn hYn hen
      hnS h60
    have hmem := mem_sumFinset_of_forcing (zero_mem_rowResidues _ _ _) hr (by omega) hforce h60
    have h := lt_of_physical_tail hYn he hen hnS hH hmem (by rw [← hG]; exact hhalf)
    rw [← hG] at h
    obtain ⟨φ, hφ⟩ := hen
    have hφ' : (Y n : ℤ) = e * φ := by exact_mod_cast hφ
    rw [hr, hφ, Nat.mul_div_cancel_left φ he] at hcn
    have hcn' : (R n : ℤ) + G n = ρ * φ := by exact_mod_cast hcn
    have hGe : (e : ℤ) * G n = ρ * Y n - e * R n := by
      rw [hφ']
      linear_combination e * hcn'
    rw [hGe] at h
    have hint : (n : ℤ) < H * ((T n : ℤ) - Y n + e + ρ * Y n - e * R n) := by linarith
    exact_mod_cast hint
  -- A tail of the target's label: `1 ≤ H (t - y + ρ y - e Z)`.
  have hlim : 1 ≤ H * (t - y + 0 + ρ * y - e * windowMass P y t) := by
    have he0 : Tendsto (fun n : ℕ => (e : ℝ) / n) U (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (e : ℝ)).mono_left hU
    refine ge_of_tendsto (((((hT.sub hY.tendsto).add he0).add
      (hY.tendsto.const_mul (ρ : ℝ))).sub (hm.const_mul (e : ℝ))).const_mul (H : ℝ)) ?_
    filter_upwards [htail, hn0] with n hn hn'
    have := (one_lt_div hn').mpr hn
    refine le_of_lt (this.trans_eq ?_)
    ring
  refine le_max_of_le_right ?_
  have hH' : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  rw [le_div_iff₀ he']
  have : 1 / (H : ℝ) ≤ t - y + ρ * y - e * windowMass P y t := by
    rw [div_le_iff₀ hH']
    linarith
  linarith

end Erdos361.Row0Ranges
