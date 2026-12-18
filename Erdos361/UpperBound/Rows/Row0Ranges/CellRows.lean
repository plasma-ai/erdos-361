module

public import Erdos361.Certificates.Row0SmallCells.Rows
public import Erdos361.UpperBound.Rows.Row0Ranges.SmallRows
import Erdos361.UpperBound.Anchors.A11.Floor
import Erdos361.UpperBound.Rows.Row0Ranges.Physical
import Erdos361.UpperBound.Rows.Row0Ranges.WordRanks
import Erdos361.UpperBound.Shared.KneserQuotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The word rows of the small-scale cells from `1/250`

The rows of `Erdos361/Certificates/Row0SmallCells/Rows.lean` for one window. At a fixed order a
word has at most `wordRank` (`ranks_le_wordRank`): `rankBound`, the ordinary rank at four and
four slots, and a single label at order `9` for six or more slots of one prefix
(`card_le_one_of_nine`). With the fees, each counted order gives at most `wordCap`
(`wordRow_le_cap`). The orders below `64` are not counted for four or more slots of the full
prefix at a period of at most four minima, by A11 (`fixedOrder_ge_64`). A word of eight slots
takes at the orders `19`, `36` and `43` the physical bound instead (`physRow_le`). -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row0Ranges

open Certificates.Row0SmallCells
open Certificates.SmallScale (orders conductor)

/-! ## Ranks -/

/-- A label of a set containing zero lies, `j` times over, in every multiple of at least `j`
copies. -/
private theorem nsmul_mem_nsmul_of_le {G : Type} [AddCommGroup G] [DecidableEq G]
    {C : Finset G} (h0 : (0 : G) ∈ C) {x : G} (hx : x ∈ C) {j h : ℕ} (hjh : j ≤ h) :
    j • x ∈ h • C := by
  have hzero (k : ℕ) : (0 : G) ∈ k • C := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul]
      exact Finset.mem_add.mpr ⟨0, ih, 0, h0, zero_add 0⟩
  obtain ⟨k, rfl⟩ : ∃ k, h = j + k := ⟨h - j, by omega⟩
  rw [add_nsmul]
  exact Finset.mem_add.mpr ⟨j • x, Finset.nsmul_mem_nsmul hx, 0, hzero k, add_zero _⟩

/-- **Order nine**. Six or more copies of labels `C ∋ 0` modulo
`9` that omit the target `3` or `6` leave only the label `0`: every nonzero label reaches both
targets in at most six copies. -/
theorem card_le_one_of_nine {C : Finset (ZMod 9)} (h0 : (0 : ZMod 9) ∈ C) {h : ℕ} (hh : 6 ≤ h)
    {b : ZMod 9} (hb : b = 3 ∨ b = 6) (hmiss : b ∉ h • C) : C.card ≤ 1 := by
  by_contra hcard
  obtain ⟨x, hx, hx0⟩ := Finset.exists_mem_ne (by omega : 1 < C.card) 0
  have hreach : ∀ x : ZMod 9, x ≠ 0 → ∀ b : ZMod 9, b = 3 ∨ b = 6 →
      ∃ j ∈ Finset.range 7, j • x = b := by decide
  obtain ⟨j, hj, hjx⟩ := hreach x hx0 b hb
  exact hmiss (hjx ▸ nsmul_mem_nsmul_of_le h0 hx (by have := Finset.mem_range.mp hj; omega))

/-- A multiple of `60060` not divisible by `9` is `3` or `6` modulo `9`. -/
theorem nine_target {n : ℕ} (h60 : 60060 ∣ n) (hn : ¬ 9 ∣ n) :
    (n : ZMod 9) = 3 ∨ (n : ZMod 9) = 6 := by
  have h3 : 3 ∣ n := dvd_trans (by norm_num) h60
  clear h60
  have hmod : n % 9 = 3 ∨ n % 9 = 6 := by omega
  rw [← ZMod.natCast_mod n 9]
  rcases hmod with hm | hm <;> simp [hm]

/-- **The ranks of a cell's word.** At an order with the `WordFacts`, a word with `h ≥ 1` slots
has weighted rank at most `wordRank`. -/
theorem ranks_le_wordRank {S : AddSubmonoid ℕ} {n Y e h k I E T : ℕ} (hh : 1 ≤ h)
    (hfacts : WordFacts S n Y e h k I E T) :
    h * (rowResidues S e E).card + k * (rowResidues S e T).card ≤ wordRank e h k I := by
  obtain ⟨-, -, hen, h60, hkn, hnst, hmiss, -⟩ := hfacts
  unfold wordRank
  split_ifs with h9 h44
  · obtain ⟨hk0, hh6, he9⟩ := h9
    subst hk0
    rw [zero_nsmul, add_zero] at hmiss
    have hC : (rowResidues S e E).card ≤ 1 := by
      subst he9
      exact card_le_one_of_nine (zero_mem_rowResidues S 9 E) hh6 (nine_target h60 hen) hmiss
    calc h * (rowResidues S e E).card + 0 * (rowResidues S e T).card
        = h * (rowResidues S e E).card := by rw [Nat.zero_mul, Nat.add_zero]
      _ ≤ h * 1 := Nat.mul_le_mul_left h hC
      _ = h := Nat.mul_one h
  · obtain ⟨rfl, rfl⟩ := h44
    exact ranks_le_literalRank hkn
  · exact ranks_le_rankBound hh (Finset.card_pos.mpr ⟨0, zero_mem_rowResidues _ _ _⟩) hkn hnst
      fun h' => h44 ⟨h'.1, h'.2.1⟩

/-! ## The caps of the counted orders -/

/-- The normalized rank at an order is the rank less the fee, in periods of the order. -/
private theorem wordTerm_eq (u v y : ℚ) (h k I e : ℕ) :
    wordTerm u v y h k I e = ((wordRank e h k I : ℚ) - orderFee u v y h k e) / e := by
  unfold wordTerm orderFee
  cases conductor e <;> simp [sub_div]

/-- The full-period rate of the large orders is at most `wordCap`. -/
theorem high_le_wordCap (lower : ℕ) (skip : Bool) (u v y : ℚ) (h k I : ℕ) :
    1 + ((h : ℚ) + k - 2) / 144 ≤ wordCap lower skip u v y h k I := by
  unfold wordCap
  exact (le_foldl_max (wordTerm u v y h k I) _ _).1

/-- The normalized rank at a counted order is at most `wordCap`. -/
theorem wordTerm_le_wordCap {lower : ℕ} {skip : Bool} {u v y : ℚ} {h k I e : ℕ}
    (he : e ∈ orders) (hc : counted lower skip e = true) :
    wordTerm u v y h k I e ≤ wordCap lower skip u v y h k I := by
  unfold wordCap
  exact (le_foldl_max (wordTerm u v y h k I) _ _).2 e (List.mem_filter.mpr ⟨he, hc⟩)

/-- The orders of the certificate's list are at least `8`. -/
private theorem le_of_mem_orders {e : ℕ} (he : e ∈ orders) : 8 ≤ e := by
  have := (List.mem_filter.mp he).1
  rw [List.mem_range'_1] at this
  exact this.1

/-- A word at a fixed order `e₀` of the list, counted by its cap: at most `y` times the cap. -/
private theorem fixedOrder_le_wordCap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n : ℕ in U, 60060 ∣ n)
    (hexcess : 1 / 30 < P (7 / 30)) {Y : ℕ → ℕ} {y : ℝ} (hY : IsActualPeriod U S Y y)
    {h k I : ℕ} (hh : 1 ≤ h) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) {u v l : ℚ}
    (hu : t₁ ≤ u) (hv : t₂ ≤ v) (hl : 0 < l) (hly : l ≤ y) {lower : ℕ} {skip : Bool}
    {e₀ : ℕ} (he₀ : e₀ ∈ orders) (hc : counted lower skip e₀ = true)
    (hfacts : ∀ᶠ n : ℕ in U, WordFacts (S n) n (Y n) e₀ h k I ⌊t₁ * n⌋₊ ⌊t₂ * n⌋₊) :
    h * windowMass P y t₁ + k * windowMass P y t₂ ≤ y * wordCap lower skip u v l h k I := by
  have hlim := fixedOrder_le hP hdiv hexcess hY ht₁ ht₂ hu hv hl hly hfacts
    (hfacts.mono fun n hn => ranks_le_wordRank hh hn)
  have hterm := (Rat.cast_le (K := ℝ)).mpr
    ((wordTerm_eq u v l h k I e₀).symm.le.trans (wordTerm_le_wordCap he₀ hc))
  push_cast at hterm
  exact hlim.trans (mul_le_mul_of_nonneg_left hterm hY.pos.le)

/-- Four copies of a set containing zero lie in the word of `h ≥ 4` copies and `k` more. -/
private theorem four_nsmul_add {G : Type} [AddCommGroup G] [DecidableEq G] (C D : Finset G)
    {h : ℕ} (hh : 4 ≤ h) (k : ℕ) :
    h • C + k • D = ((C + C) + (C + C)) + ((h - 4) • C + k • D) := by
  obtain ⟨j, rfl⟩ : ∃ j, h = 4 + j := ⟨h - 4, by omega⟩
  rw [Nat.add_sub_cancel_left, add_nsmul, add_assoc]
  congr 1
  change (2 + 2 : ℕ) • C = _
  rw [add_nsmul, two_nsmul]

/-- **The order floor of four full slots** (A11). Under strict excess with the least positive
member of scale `a ∈ [1/250, 7/30]`, a word of `h ≥ 4` slots of the full prefix `7/30` at an
actual period of scale at most `4 a` has no fixed order below `64`. -/
theorem fixedOrder_ge_64 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n : ℕ in U, 60060 ∣ n)
    (hexcess : 1 / 30 < P (7 / 30)) (ha₀ : 1 / 250 ≤ a) (ha₁ : a ≤ 7 / 30) {Y : ℕ → ℕ}
    {y : ℝ} (hY : IsActualPeriod U S Y y) (hya : y ≤ 4 * a) {h k I : ℕ} (hh : 4 ≤ h)
    {t₂ : ℝ} {e₀ : ℕ}
    (hfacts : ∀ᶠ n : ℕ in U,
      WordFacts (S n) n (Y n) e₀ h k I ⌊(7 / 30 : ℝ) * n⌋₊ ⌊t₂ * n⌋₊) :
    64 ≤ e₀ := by
  have h64 := A11.fourFull_order_floor_eventually A11.fourFullWidthBound_row0 (e := fun _ => e₀)
    hP hdiv ha₀ ha₁ hY hya hexcess (by
      filter_upwards [hfacts] with n ⟨he0, hey, _, _, _, _, hmiss, hap, _⟩
      rw [four_nsmul_add _ _ hh] at hmiss hap
      refine ⟨he0, hey, fun hmem => hmiss (Finset.mem_add.mpr ⟨_, hmem, 0, ?_, add_zero _⟩),
        Shared.Aperiodic.of_add hap⟩
      have hzero (C : Finset (ZMod e₀)) (hC : (0 : ZMod e₀) ∈ C) (m : ℕ) :
          (0 : ZMod e₀) ∈ m • C := by
        simpa using nsmul_mem_nsmul_of_le hC hC (Nat.zero_le m)
      exact Finset.mem_add.mpr ⟨0, hzero _ (zero_mem_rowResidues _ _ _) _, 0,
        hzero _ (zero_mem_rowResidues _ _ _) _, add_zero 0⟩)
  obtain ⟨n, hn⟩ := h64.exists
  exact hn

/-- **A pure or pair row of a cell**. Under strict excess on multiples of `60060`, a word of
`h ≥ 1` slots through `t₁ ≤ u` and `k` slots through `t₂ ≤ v`, with `h + k ≥ 2`, nested
`min(k, I) t₂ ≤ t₁` and within its budget `h t₁ + k t₂ < 1 + y`, has window masses at most `y`
times `wordCap` from the order floor `lower`, at an actual period `y ≥ l`. The floor is `8`,
or `64` for four or more slots of the full prefix `7/30` at a period of at most four minima of
scale `a ∈ [1/250, 7/30]`. -/
theorem wordRow_le_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n : ℕ in U, 60060 ∣ n)
    (hexcess : 1 / 30 < P (7 / 30)) {Y : ℕ → ℕ} {y : ℝ} (hY : IsActualPeriod U S Y y)
    {h k I : ℕ} (hh : 1 ≤ h) (hhk : 2 ≤ h + k) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (hnest : ((min k I : ℕ) : ℝ) * t₂ ≤ t₁) (hbudget : h * t₁ + k * t₂ < 1 + y) {u v l : ℚ}
    (hu : t₁ ≤ u) (hv : t₂ ≤ v) (hl : 0 < l) (hly : l ≤ y) {lower : ℕ}
    (hfloor : lower = 8 ∨
      lower = 64 ∧ t₁ = 7 / 30 ∧ 4 ≤ h ∧ y ≤ 4 * a ∧ 1 / 250 ≤ a ∧ a ≤ 7 / 30) :
    h * windowMass P y t₁ + k * windowMass P y t₂ ≤ y * wordCap lower false u v l h k I := by
  refine wordRow_reduce hP hdiv hY hh hhk ht₁ ht₂ hnest hbudget ?_ fun e₀ he₀ hfacts => ?_
  · -- Large orders: at most `1 + (h + k - 2)/144` periods.
    have hcap := (Rat.cast_le (K := ℝ)).mpr (high_le_wordCap lower false u v l h k I)
    push_cast at hcap
    exact mul_le_mul_of_nonneg_left hcap hY.pos.le
  by_cases hc : lower ≤ e₀
  · exact fixedOrder_le_wordCap hP hdiv hexcess hY hh ht₁ ht₂ hu hv hl hly he₀
      (by simp [counted, hc]) hfacts
  -- An order below the floor `64` contradicts A11.
  have he8 := le_of_mem_orders he₀
  rcases hfloor with rfl | ⟨rfl, rfl, hh4, hya, ha₀, ha₁⟩
  · omega
  · have := fixedOrder_ge_64 hP hdiv hexcess ha₀ ha₁ hY hya hh4 hfacts
    omega

/-! ## The physical row -/

/-- The physical terms in the reals. -/
private theorem physTerm_cast (t y : ℚ) (e ρ : ℕ) :
    (physTerm t y e ρ : ℝ) =
      max ((2 * ρ - 1) * (y : ℝ) / (2 * e)) ((t + (ρ - 1) * (y : ℝ) - 1 / 9) / e) := by
  unfold physTerm
  push_cast
  rfl

/-- The physical orders of eight slots with their ranks: Kneser's bound for eight slots leaves at
most `ρ` labels, and nine copies of `ρ` labels force the target. -/
private theorem physOrder_data {e : ℕ} (he : e ∈ physOrders.map Prod.fst) :
    ∃ ρ : ℕ, (e, ρ) ∈ physOrders ∧ 1 ≤ ρ ∧ (∀ c : ℕ, 8 * c + 2 ≤ e + 8 → c ≤ ρ) ∧
      ∀ q ∈ Nat.divisors e, ¬ q ∣ 60060 → q + 9 < 9 * ((ρ * q + e - 1) / e) + 2 := by
  simp only [physOrders, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨3, by simp [physOrders], by norm_num, fun c hc => by omega, by decide⟩
  · exact ⟨5, by simp [physOrders], by norm_num, fun c hc => by omega, by decide⟩
  · exact ⟨6, by simp [physOrders], by norm_num, fun c hc => by omega, by decide⟩

/-- **The physical row**. Under strict excess on multiples of `60060`, eight slots
through `t ≤ u` within the budget `8 t < 1 + y` of an actual period `y ∈ [l, ŷ]` leave the window
at most `y wordCap / 8` over the orders other than `19`, `36` and `43`, and at most the physical
term at those. -/
theorem physRow_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n : ℕ in U, 60060 ∣ n)
    (hexcess : 1 / 30 < P (7 / 30)) {Y : ℕ → ℕ} {y : ℝ} (hY : IsActualPeriod U S Y y) {t : ℝ}
    (ht : 0 ≤ t) (hbudget : 8 * t < 1 + y) {u l ŷ : ℚ} (hu : t ≤ u) (hl : 0 < l) (hly : l ≤ y)
    (hyŷ : y ≤ ŷ) :
    windowMass P y t ≤ max (y * wordCap 8 true u 0 l 8 0 0 / 8)
      ((physOrders.foldl (fun R x => max R (physTerm u ŷ x.1 x.2)) 0 : ℚ) : ℝ) := by
  have hy := hY.pos
  set M := max (y * wordCap 8 true u 0 l 8 0 0 / 8)
    ((physOrders.foldl (fun R x => max R (physTerm u ŷ x.1 x.2)) 0 : ℚ) : ℝ) with hM
  have hcapM : y * wordCap 8 true u 0 l 8 0 0 ≤ 8 * M := by
    have := le_max_left (y * wordCap 8 true u 0 l 8 0 0 / 8)
      ((physOrders.foldl (fun R x => max R (physTerm u ŷ x.1 x.2)) 0 : ℚ) : ℝ)
    rw [← hM] at this
    linarith
  suffices h8 : (8 : ℕ) * windowMass P y t + (0 : ℕ) * windowMass P y 0 ≤ 8 * M by
    push_cast at h8
    linarith
  refine wordRow_reduce (I := 0) hP hdiv hY (by norm_num) (by norm_num) ht le_rfl
    (by simpa using ht) (by push_cast; linarith) ?_ fun e₀ he₀ hfacts => ?_
  · -- Large orders: at most `1 + 6/144` periods.
    have hcap := (Rat.cast_le (K := ℝ)).mpr (high_le_wordCap 8 true u 0 l 8 0 0)
    push_cast at hcap ⊢
    exact (mul_le_mul_of_nonneg_left hcap hy.le).trans hcapM
  by_cases hphys : e₀ ∈ physOrders.map Prod.fst
  · -- A physical order: use the physical bound.
    obtain ⟨ρ, hmem, hρ1, hrank, hforce⟩ := physOrder_data hphys
    obtain ⟨n₀, he0, -⟩ := hfacts.exists
    have hW := physOrder_le hP hdiv hY ht he0 (by norm_num : 2 ≤ 9)
      (hfacts.mono fun n hn => hn.2.1)
      (hfacts.mono fun n hn => hrank _ (by have := hn.2.2.2.2.1; omega)) hforce
    have hterm : windowMass P y t ≤ (physTerm u ŷ e₀ ρ : ℝ) := by
      refine hW.trans ?_
      rw [physTerm_cast]
      have hρ : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ1
      have he' : (0 : ℝ) < e₀ := by exact_mod_cast he0
      have hyŷ' : y ≤ (ŷ : ℝ) := hyŷ
      push_cast
      refine max_le_max (div_le_div_of_nonneg_right ?_ (by positivity))
        (div_le_div_of_nonneg_right ?_ he'.le)
      · exact mul_le_mul_of_nonneg_left hyŷ' (by linarith)
      · have := mul_le_mul_of_nonneg_left hyŷ' (by linarith : (0 : ℝ) ≤ ρ - 1)
        linarith
    have hfold := (Rat.cast_le (K := ℝ)).mpr
      ((le_foldl_max (fun x => physTerm u ŷ x.1 x.2) physOrders 0).2 _ hmem)
    have := le_max_right (y * wordCap 8 true u 0 l 8 0 0 / 8)
      ((physOrders.foldl (fun R x => max R (physTerm u ŷ x.1 x.2)) 0 : ℚ) : ℝ)
    rw [← hM] at this
    push_cast
    linarith
  · -- Another order: counted by the cap.
    have hc : counted 8 true e₀ = true := by
      have h8 := le_of_mem_orders he₀
      simp only [physOrders, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hphys
      simp [counted, physOrders, h8, hphys]
    have h := fixedOrder_le_wordCap (lower := 8) (skip := true) (v := 0) hP hdiv hexcess hY
      (by norm_num) ht le_rfl hu (by simp) hl hly he₀ hc hfacts
    push_cast at h ⊢
    linarith

end Erdos361.Row0Ranges
