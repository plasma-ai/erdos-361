module

public import Erdos361.UpperBound.Outer.LowBands.Band5Top
public import Erdos361.UpperBound.Outer.LowBands.Band5Nine
import Erdos361.UpperBound.Outer.LowBands.Band5PeriodicEight
import Erdos361.UpperBound.Outer.LowBands.Exceptional
import Erdos361.UpperBound.Outer.LowBands.Sparse
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.IntervalCases

/-! # Band five at the join

At the join `u = 4/21`, on targets divisible by `420`, Kneser's quotient for the sums of five
labels misses the target. When no missing order through 37 has a half-full fiber, a quotient
through 37 is sparse and its labels give a profile bound of `1/42`. The bounded comparison
takes orders 38 through 51, leaving a top quotient of order at least 52. A least missing order
with a half-full fiber gives either a special prime or a shifted quotient of the threefold row.
-/

@[expose] public section

open Filter

namespace Erdos361

open Certificates.LowBandsDense

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **Sparse top quotient.** Through order 37 the label count of the quotient of five copies,
together with half fullness, bounds the join profile by `1/42`. -/
theorem band5_sparse_top_le (hP : StandingProfile U S P a) (hn : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) {d : ℕ} (hd0 : 0 < d) (hd : d < 38)
    (hrow : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      Support d 5 (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊))
    (hhalf : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) → ¬ d ∣ n →
      ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(4 / 21 : ℝ) * n⌋₊ r).card ≤
        leastPositive (S n) / d) :
    P (4 / 21) ≤ 1 / 42 := by
  obtain ⟨n, hn420, -, hdn, -⟩ := (hn.and hrow).exists
  have hd420 : ¬ d ∣ 420 := fun h => hdn (h.trans hn420)
  have hm : 4 * ((d + 3) / 5) ≤ d := by
    by_cases hd12 : 12 ≤ d
    · omega
    · interval_cases d <;> norm_num <;> omega
  have hmR : 4 * (((d + 3) / 5 : ℕ) : ℝ) ≤ d := by exact_mod_cast hm
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  refine (profile_le_of_sparse (m := (d + 3) / 5) hP.toIsProfile (by norm_num) hd0 ?_).trans ?_
  · filter_upwards [hx, hrow, hhalf] with n hxn ⟨hdx, hdn, hS⟩ hfib
    exact ⟨hxn, hdx, by have := hS.card; omega, hfib hdx hdn⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith

/-- **Top split with sparse small orders.** If every missing order through 37 is at most half
full, then the profile at the join is at most `1/42` or a quotient for the sums of five labels
has order at least 52 along the ultrafilter. -/
theorem band5_top_cases (hP : StandingProfile U S P a) (ha : a ≤ 4 / 21)
    (hn : ∀ᶠ n : ℕ in U, 420 ∣ n) (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (hhalf : ∀ d : ℕ, 0 < d → d < 38 → ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) → ¬ d ∣ n →
      ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(4 / 21 : ℝ) * n⌋₊ r).card ≤
        leastPositive (S n) / d) :
    P (4 / 21) ≤ 1 / 42 ∨
      ∀ᶠ n : ℕ in U, ∃ d, 52 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
        Support d 5 (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) ∧
        ¬ WordSum (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) 5 (n : ZMod d) := by
  -- At the join, five representatives fit within the padding budget.
  have hex (n : ℕ) : ∃ d, n ∉ S n → 0 < leastPositive (S n) →
      d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧ 0 < d ∧
        Support d 5 (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) ∧
        ¬ WordSum (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) 5 (n : ZMod d) := by
    by_cases h : n ∉ S n ∧ 0 < leastPositive (S n)
    · have hbudget : 5 * ⌊(4 / 21 : ℝ) * n⌋₊ < n + leastPositive (S n) := by
        have hfl := Nat.floor_le (by positivity : (0 : ℝ) ≤ 4 / 21 * n)
        have hlt : ((5 * ⌊(4 / 21 : ℝ) * n⌋₊ : ℕ) : ℝ) < n + leastPositive (S n) := by
          push_cast
          have : (0 : ℝ) < leastPositive (S n) := by exact_mod_cast h.2
          linarith [Nat.cast_nonneg (α := ℝ) n]
        exact_mod_cast hlt
      obtain ⟨d, hd⟩ := exists_rowQuotient h.1 (leastPositive_mem h.2) h.2 (by norm_num) hbudget
      exact ⟨d, fun _ _ => hd⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose D hD using hex
  have hq := (hP.omits.and hx).mono fun n h => hD n h.1 h.2
  rcases U.em fun n => 52 ≤ D n with hbig | hsmall
  · refine Or.inr ((hq.and hbig).mono fun n h => ?_)
    obtain ⟨⟨hdx, hdn, -, hS, hmiss⟩, hd⟩ := h
    exact ⟨D n, hd, hdx, hdn, hS, hmiss⟩
  obtain ⟨d, hd, hconst⟩ := Shared.boundedEventuallyConst U D 51 (hsmall.mono fun n h => by omega)
  have hrow : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧ 0 < d ∧
      Support d 5 (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) 5 (n : ZMod d) :=
    (hq.and hconst).mono fun _ h => h.2 ▸ h.1
  obtain ⟨_, -, -, hd0, -, -⟩ := hrow.exists
  rcases lt_or_ge d 38 with hd38 | hd38
  · exact Or.inl (band5_sparse_top_le hP hn hx hd0 hd38
      (hrow.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2.1⟩) (hhalf d hd0 hd38))
  have hrow' : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      Support d 5 (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) 5 (n : ZMod d) :=
    hrow.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩
  rcases lt_or_ge d 40 with hd40 | hd40
  · exact Or.inl (band5_top_edge_le hP ha hn (by omega) hrow')
  · exact Or.inl (band5_top_le hP ha hn hx hd40 (by omega) hrow'
      (hhalf 22 (by norm_num) (by norm_num)))

/-- **Proper shifted quotients.** A proper divisor of a missing order through 37 is at most five
or is one of the listed orders. -/
theorem band5_shifted_divisors {d e : ℕ} (hd : d < 38) (hd420 : ¬ d ∣ 420)
    (he0 : 0 < e) (hed : e ∣ d) (he : e < d) :
    e ≤ 5 ∨ e ∈ ({6, 8, 9, 11, 12, 13, 16, 17, 18} : Finset ℕ) := by
  have he18 : e ≤ 18 := by
    obtain ⟨q, hq⟩ := hed
    have hq2 : 2 ≤ q := by
      by_contra! hq2
      interval_cases q <;> simp_all
    have := Nat.mul_le_mul_left e hq2
    omega
  interval_cases e <;> simp
  all_goals interval_cases d <;> omega

/-- **Shifted quotient of a half-full fiber.** At the join, a half-full fiber at order `d`
gives a fixed aperiodic quotient of order `e ∣ d` missing the target less twice the projected
fiber label. Every order at most five divides the target and would hit the shifted target. -/
theorem band5_exists_shifted_quotient (hP : StandingProfile U S P a)
    (hn : ∀ᶠ n : ℕ in U, 420 ∣ n) {d : ℕ} {r : ZMod d}
    (hfib : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧
      leastPositive (S n) / d <
        2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(4 / 21 : ℝ) * n⌋₊ r).card) :
    ∃ e, 6 ≤ e ∧ e ∣ d ∧ ∀ᶠ n : ℕ in U, e ∣ leastPositive (S n) ∧
      (ZMod.cast r : ZMod e) ∈ rowResidues (S n) e ⌊(4 / 21 : ℝ) * n⌋₊ ∧
      Support e 3 (rowResidues (S n) e ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) e ⌊(4 / 21 : ℝ) * n⌋₊) 3
        ((n : ZMod e) - (ZMod.cast r + ZMod.cast r)) := by
  obtain ⟨_, hx, hdx, -⟩ := hfib.exists
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdx hx
  let : NeZero d := ⟨hd0.ne'⟩
  have hmiss := eventually_not_wordSum_of_halfFull hP (by norm_num) (k := 3) hd0 (by norm_num) hfib
  have hex (n : ℕ) : ∃ e, ¬ WordSum (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) 3
      ((n : ZMod d) - (r + r)) → e ∣ d ∧ 0 < e ∧
        Support e 3 ((rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊).image
          (ZMod.cast : ZMod d → ZMod e)) ∧
        ¬ WordSum ((rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊).image
          (ZMod.cast : ZMod d → ZMod e)) 3 (ZMod.cast ((n : ZMod d) - (r + r))) := by
    by_cases h : ¬ WordSum (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) 3 ((n : ZMod d) - (r + r))
    · obtain ⟨e, he⟩ := exists_supportQuotient (by norm_num) (zero_mem_rowResidues _ _ _) h
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose E hE using hex
  obtain ⟨e, -, hconst⟩ := Shared.boundedEventuallyConst U E d
    (hmiss.mono fun n h => Nat.le_of_dvd hd0 (hE n h).1)
  have hrow : ∀ᶠ n : ℕ in U, e ∣ d ∧ e ∣ leastPositive (S n) ∧
      (ZMod.cast r : ZMod e) ∈ rowResidues (S n) e ⌊(4 / 21 : ℝ) * n⌋₊ ∧
      Support e 3 (rowResidues (S n) e ⌊(4 / 21 : ℝ) * n⌋₊) ∧
      ¬ WordSum (rowResidues (S n) e ⌊(4 / 21 : ℝ) * n⌋₊) 3
        ((n : ZMod e) - (ZMod.cast r + ZMod.cast r)) := by
    filter_upwards [hmiss, hconst, hfib] with n hmissn hEn hfn
    obtain ⟨-, hdx, hcard⟩ := hfn
    obtain ⟨hed, -, hS, hW⟩ := hE n hmissn
    rw [hEn] at hed hS hW
    rw [image_cast_rowResidues hed] at hS hW
    rw [ZMod.cast_sub hed, ZMod.cast_add hed, ZMod.cast_natCast hed] at hW
    refine ⟨hed, hed.trans hdx, ?_, hS, hW⟩
    rw [← image_cast_rowResidues hed]
    have hcard0 : 0 < (windowFiber (S n) (leastPositive (S n)) d ⌊(4 / 21 : ℝ) * n⌋₊ r).card := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at hcard
      exact (Nat.not_lt_zero _) hcard
    have hr := mem_rowResidues_of_windowFiber hcard0
    exact Finset.mem_image_of_mem _ hr
  obtain ⟨n, hn420, hed, -, hr, hS, hW⟩ := (hn.and hrow).exists
  refine ⟨e, ?_, hed, hrow.mono fun _ h => h.2⟩
  have he2 : 2 ≤ e := by have := hS.card; omega
  by_contra! he
  have he420 : e ∣ 420 := by interval_cases e <;> norm_num
  exact hW (wordSum_sub_two_of_dvd he2 (by omega) hr (he420.trans hn420))

/-- Choose the least missing order through 37 with a half-full fiber, or establish the sparse
premise at all missing orders through 37. In the first case the same premise holds at all
strictly smaller missing orders. -/
theorem band5_least_halfFull_cases (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) :
    (∀ d : ℕ, 0 < d → d < 38 → ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) → ¬ d ∣ n →
      ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(4 / 21 : ℝ) * n⌋₊ r).card ≤
        leastPositive (S n) / d) ∨
      ∃ d < 38, ∃ r : ZMod d, (∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧
        d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧ leastPositive (S n) / d <
          2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(4 / 21 : ℝ) * n⌋₊ r).card) ∧
        ∀ e : ℕ, 0 < e → e < d → ∀ᶠ n : ℕ in U, e ∣ leastPositive (S n) → ¬ e ∣ n →
          ∀ r : ZMod e, 2 * (windowFiber (S n) (leastPositive (S n)) e ⌊(4 / 21 : ℝ) * n⌋₊ r).card ≤
            leastPositive (S n) / e := by
  classical
  let Majority (d : ℕ) : Prop := ∃ r : ZMod d, ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧
    d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧ leastPositive (S n) / d <
      2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(4 / 21 : ℝ) * n⌋₊ r).card
  have hsparse (d : ℕ) (hd0 : 0 < d) (h : ¬ Majority d) :
      ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) → ¬ d ∣ n →
        ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(4 / 21 : ℝ) * n⌋₊ r).card ≤
          leastPositive (S n) / d := by
    let : NeZero d := ⟨hd0.ne'⟩
    rcases U.em fun n => d ∣ leastPositive (S n) ∧ ¬ d ∣ n with hdiv | hdiv
    · rcases sparse_or_exists_halfFull U S (4 / 21) d with hhalf | ⟨r, hr⟩
      · exact hhalf.mono fun _ h _ _ => h
      · exact False.elim (h ⟨r, (hx.and (hdiv.and hr)).mono fun _ h =>
          ⟨h.1, h.2.1.1, h.2.1.2, h.2.2⟩⟩)
    · exact hdiv.mono fun _ h hdx hdn => absurd ⟨hdx, hdn⟩ h
  by_cases h : ∃ d, d < 38 ∧ Majority d
  · obtain ⟨hd38, r, hr⟩ := Nat.find_spec h
    exact Or.inr ⟨Nat.find h, hd38, r, hr, fun e he0 he => hsparse e he0 fun hm =>
      Nat.find_min h he ⟨he.trans hd38, hm⟩⟩
  · exact Or.inl fun d hd0 hd => hsparse d hd0 fun hm => h ⟨d, hd, hm⟩

/-- The data of a shifted quotient at a least missing order with a half-full fiber. -/
structure Band5ShiftedCase (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (d e : ℕ) (r : ZMod d) :
    Prop where
  order_lt : d < 38
  order_missing : ¬ d ∣ 420
  order_ne_eleven : d ≠ 11
  order_ne_thirteen : d ≠ 13
  quotient_ge : 6 ≤ e
  quotient_dvd : e ∣ d
  proper_order : e < d → e ∈ ({6, 8, 9, 11, 12, 13, 16, 17, 18} : Finset ℕ)
  fiber : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
    leastPositive (S n) / d <
      2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(4 / 21 : ℝ) * n⌋₊ r).card
  sparse : ∀ j : ℕ, 0 < j → j < d → ∀ᶠ n : ℕ in U, j ∣ leastPositive (S n) → ¬ j ∣ n →
    ∀ c : ZMod j, 2 * (windowFiber (S n) (leastPositive (S n)) j ⌊(4 / 21 : ℝ) * n⌋₊ c).card ≤
      leastPositive (S n) / j
  row : ∀ᶠ n : ℕ in U, e ∣ leastPositive (S n) ∧
    (ZMod.cast r : ZMod e) ∈ rowResidues (S n) e ⌊(4 / 21 : ℝ) * n⌋₊ ∧
    Support e 3 (rowResidues (S n) e ⌊(4 / 21 : ℝ) * n⌋₊) ∧
    ¬ WordSum (rowResidues (S n) e ⌊(4 / 21 : ℝ) * n⌋₊) 3
      ((n : ZMod e) - (ZMod.cast r + ZMod.cast r))

/-- A missing special prime has a fiber above half fullness at the band-five join. -/
def Band5SpecialFiber (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) : Prop :=
  ∃ p, (p = 11 ∨ p = 13) ∧ ∃ r : ZMod p, ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧
    p ∣ leastPositive (S n) ∧ ¬ p ∣ n ∧ leastPositive (S n) / p <
      2 * (windowFiber (S n) (leastPositive (S n)) p ⌊(4 / 21 : ℝ) * n⌋₊ r).card

/-- The large top quotient and the half-full bounds needed for the band-five residual. -/
def Band5LargeTop (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) : Prop :=
  (∀ᶠ n : ℕ in U, ∃ d, 52 ≤ d ∧ d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
    Support d 5 (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) ∧
    ¬ WordSum (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊) 5 (n : ZMod d)) ∧
  ∀ d : ℕ, 0 < d → d < 38 → ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n) → ¬ d ∣ n →
    ∀ r : ZMod d, 2 * (windowFiber (S n) (leastPositive (S n)) d ⌊(4 / 21 : ℝ) * n⌋₊ r).card ≤
      leastPositive (S n) / d

/-- **Band-five join split.** The least missing order with a half-full fiber is special or gives
a shifted quotient. With no such order through 37, only a large top quotient can exceed the
join bound. -/
theorem band5_join_cases_of_shifted (hP : StandingProfile U S P a) (ha : a ≤ 4 / 21)
    (hn : ∀ᶠ n : ℕ in U, 420 ∣ n) (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (hshifted : ∀ d e r, Band5ShiftedCase U S d e r → P (4 / 21) ≤ 1 / 42) :
    P (4 / 21) ≤ 1 / 42 ∨ Band5SpecialFiber U S ∨ Band5LargeTop U S := by
  rcases band5_least_halfFull_cases hx with hsparse | ⟨d, hd, r, hfib, hsparse⟩
  · rcases band5_top_cases hP ha hn hx hsparse with h | htop
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨htop, hsparse⟩)
  by_cases hprime : d = 11 ∨ d = 13
  · exact Or.inr (Or.inl ⟨d, hprime, r, hfib⟩)
  push Not at hprime
  obtain ⟨e, he, hed, hrow⟩ := band5_exists_shifted_quotient hP hn
    (hfib.mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩)
  obtain ⟨n, hn420, hx, hdx, hdn, -⟩ := (hn.and hfib).exists
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdx hx
  have hd420 : ¬ d ∣ 420 := fun h => hdn (h.trans hn420)
  -- Quotient 6 is dividing and has a direct span-dense bound.
  by_cases he6 : e = 6
  · subst e
    exact Or.inl (band5_six_shifted_le hP ha (hn.mono fun _ h => (by norm_num : 6 ∣ 420).trans h) hrow)
  -- Order 8 with its own half-full fiber is bounded by the four-copy words.
  by_cases hd8 : d = 8
  · subst d
    have he8 : e = 8 := by have := Nat.le_of_dvd (by norm_num : 0 < 8) hed; interval_cases e <;> omega
    subst e
    exact Or.inl (band5_eight_shifted_le hP ha (hn.mono fun _ h => (by norm_num : 4 ∣ 420).trans h)
      ((hfib.and hrow).mono fun _ h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2.2.2.1⟩))
  -- The direct order-9 comparison uses its actual majority fiber.
  by_cases hd9 : d = 9
  · subst d
    have he9 : e = 9 := by have := Nat.le_of_dvd (by norm_num : 0 < 9) hed; interval_cases e <;> omega
    subst e
    exact Or.inl (band5_nine_shifted_le hP ha (hn.mono fun _ h => (by norm_num : 3 ∣ 420).trans h)
      ((hfib.and hrow).mono fun _ h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2.2.2.1⟩))
  have hcase : Band5ShiftedCase U S d e r := ⟨hd, hd420, hprime.1, hprime.2, he, hed,
    fun hj => (band5_shifted_divisors hd hd420 (by omega) hed hj).resolve_left (by omega),
    hfib, hsparse, hrow⟩
  -- At proper order 8, a dividing target permits at most two labels, and a missing
  -- target has sparse fibers by minimality.
  by_cases he8 : e = 8
  · subst e
    rcases U.em fun n : ℕ => 8 ∣ n with h8 | h8
    · exact Or.inl (band5_periodic_eight_dividing_le hP ha h8 (r := ZMod.cast r) hrow)
    have heLt : 8 < d := lt_of_le_of_ne (Nat.le_of_dvd hd0 hed) (Ne.symm hd8)
    exact Or.inl (band5_periodic_eight_le hP (r := ZMod.cast r)
      ((hn.and h8).mono fun _ h => ⟨(by norm_num : 4 ∣ 420).trans h.1, h.2⟩)
      ((hfib.and hrow).mono fun _ h => ⟨h.1.1, h.2⟩)
      (((hsparse 8 (by norm_num) heLt).and (hrow.and h8)).mono fun _ h => h.1 h.2.1.1 h.2.2))
  -- A missing order 9 with two labels is bounded by the zero-class conductor.
  by_cases he9 : e = 9
  · subst e
    rcases U.em fun n : ℕ => ¬ 9 ∣ n ∧ (rowResidues (S n) 9 ⌊(4 / 21 : ℝ) * n⌋₊).card ≤ 2 with h | h
    · exact Or.inl (band5_nine_twoLabels_le hP ha (hn.mono fun _ h => (by norm_num : 3 ∣ 420).trans h)
        ((hrow.and h).mono fun _ h => ⟨h.1.1, h.2.1, h.2.2⟩))
    · exact Or.inl (hshifted d 9 r hcase)
  exact Or.inl (hshifted d e r hcase)

/-- **Band-five join from its two comparisons.** The shifted quotient bounds and the residual
bound give the baseline or a missing special prime with a half-full fiber. -/
theorem band5_join_of_branches (hP : StandingProfile U S P a) (ha : a ≤ 4 / 21)
    (hn : ∀ᶠ n : ℕ in U, 420 ∣ n) (hx : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (hshifted : ∀ d e r, Band5ShiftedCase U S d e r → P (4 / 21) ≤ 1 / 42)
    (hresidual : Band5LargeTop U S → P (4 / 21) ≤ 1 / 42) :
    P (4 / 21) ≤ 1 / 42 ∨ Band5SpecialFiber U S := by
  rcases band5_join_cases_of_shifted hP ha hn hx hshifted with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl (hresidual h)

end Erdos361
