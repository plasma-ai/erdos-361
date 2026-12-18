module

public import Erdos361.Certificates.Wedge.Phase
import Erdos361.UpperBound.General.JoinReflection
public import Erdos361.UpperBound.General.JoinDonor
public import Erdos361.UpperBound.General.PhaseCounting
import Erdos361.UpperBound.Shared.DonorPacking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The phase path at the join

Phase paths bound `P(σ)` when the donor has type `(1, 2)`. The path has `N` vertices: at the
start `r < x_n`, vertex `v` is the class of `n/2 + (-1)^v (r - ⌊v/2⌋ β_n)` modulo `x_n`, and
vertices `2i` and `2i' + 1` with `i' ≤ i ≤ i' + H` are joined by the shift `(i - i') β_n`, which
with the two classes adds up to `n`. `PhasePath.scheme` is the phase-counting scheme at a
general cutoff, and `PhasePath.realized` realizes it on eventually even targets.

At the join, reflection excludes the donor of type `(1,2)`. -/

@[expose] public section

open Filter Topology

namespace Erdos361

open Shared

namespace PhasePath

open PhaseCounting

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The sign `(-1)^v` of vertex `v`. -/
def sign (v : ℕ) : ℤ := if v % 2 = 0 then 1 else -1

/-- The pair rules of a phase path of `N` vertices up to height `H`: vertices `2i` and
`2i' + 1` with `i' ≤ i ≤ i' + H`, joined by the shift `(i - i') β`. -/
noncomputable def pairs (N H : ℕ) (β : ℝ) : List (ℕ × ℕ × ℝ) :=
  (List.range N).flatMap fun i => (List.range N).filterMap fun i' =>
    if i' ≤ i ∧ i ≤ i' + H ∧ 2 * i < N ∧ 2 * i' + 1 < N then
      some (2 * i, 2 * i' + 1, ((i - i' : ℕ) : ℝ) * β)
    else none

/-- The pair rules of a phase path are the triples `(2i, 2i' + 1, (i - i') β)` of its
vertices with `i' ≤ i ≤ i' + H`. -/
theorem mem_pairs {N H : ℕ} {β : ℝ} {r : ℕ × ℕ × ℝ} :
    r ∈ pairs N H β ↔ ∃ i i' : ℕ, i' ≤ i ∧ i ≤ i' + H ∧ 2 * i < N ∧ 2 * i' + 1 < N ∧
      r = (2 * i, 2 * i' + 1, ((i - i' : ℕ) : ℝ) * β) := by
  simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨i, -, i', -, ⟨h₁, h₂, h₃, h₄⟩, rfl⟩
    exact ⟨i, i', h₁, h₂, h₃, h₄, rfl⟩
  · rintro ⟨i, i', h₁, h₂, h₃, h₄, rfl⟩
    exact ⟨i, by omega, i', by omega, ⟨h₁, h₂, h₃, h₄⟩, rfl⟩

/-- **The phase-path scheme** at the cutoff `σ`, for a donor of limiting maximum `β`, with `N`
vertices and pair rules up to height `H`. Vertex `v` has sign `(-1)^v` and origin scale
`1/2 - (-1)^v ⌊v/2⌋ β`, and the start `r < x_n` has parameter `r / n`. The labels are trivial. -/
noncomputable def scheme (σ a β : ℝ) (N H : ℕ) : Scheme 1 where
  cutoff := σ
  scale := a
  rate := 1
  size := N
  sign := sign
  base v := 1 / 2 - sign v * ((v / 2 : ℕ) * β)
  unit := 1
  label _ := 0
  step := 0
  pairs := pairs N H β

/-- The origin `n/2 - (-1)^v ⌊v/2⌋ β_n` of vertex `v` for the target `n`. -/
noncomputable def origin (S : ℕ → AddSubmonoid ℕ) (v n : ℕ) : ℤ :=
  ((n / 2 : ℕ) : ℤ) - sign v * ((v / 2 * (donor (S n) n).sup id : ℕ) : ℤ)

/-- The greatest donor element is a member, or `0`. -/
theorem donorSup_mem (T : AddSubmonoid ℕ) (n : ℕ) : (donor T n).sup id ∈ T := by
  classical
  rcases (donor T n).eq_empty_or_nonempty with h | h
  · rw [h, Finset.sup_empty]
    exact T.zero_mem
  · obtain ⟨z, hz, hsup⟩ := Finset.exists_mem_eq_sup _ h id
    rw [hsup]
    unfold donor at hz
    exact (Finset.mem_filter.mp hz).2

/-- **The phase path is realized** on eventually even targets, by the origins `origin S`,
the start denominators `D_n = n`, and for the pair `(2i, 2i' + 1)` the member
`(i - i') β_n`, which with the two origins adds up to `n`. -/
theorem realized (hP : StandingProfile U S P a) (h2 : ∀ᶠ n in U, 2 ∣ n) {σ β : ℝ}
    (hσ : 0 ≤ σ) (ha : 0 < a)
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) (N H : ℕ) :
    (scheme σ a β N H).Realized U S (origin S) fun n => n where
  cutoff_nonneg := hσ
  scale_pos := ha
  rate_pos := one_pos
  sign v _ := by
    show sign v = 1 ∨ sign v = -1
    unfold sign
    split_ifs <;> simp
  origin v _ := by
    have hlim := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
      ((hβ.const_mul ((v / 2 : ℕ) : ℝ)).const_mul ((sign v : ℤ) : ℝ))
    refine hlim.congr' ?_
    filter_upwards [h2, hP.le_atTop (eventually_gt_atTop 0)] with n hn hpos
    obtain ⟨t, rfl⟩ := hn
    have ht : 2 * t / 2 = t := by omega
    have hn' : (t : ℝ) ≠ 0 := by
      have : 0 < t := by omega
      positivity
    simp only [origin, ht]
    generalize v / 2 = w
    push_cast
    field_simp
  rate := tendsto_const_nhds.congr' (by
    filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    exact (div_self this).symm)
  unit := isUnit_one
  label := Eventually.of_forall fun _ _ _ => Subsingleton.elim _ _
  step := Eventually.of_forall fun _ => Subsingleton.elim _ _
  pair r hr := by
    obtain ⟨i, i', h₁, h₂, h₃, h₄, rfl⟩ := mem_pairs.mp hr
    refine ⟨h₃, h₄, ?_, fun n => (i - i') * (donor (S n) n).sup id, ?_, ?_⟩
    · show sign (2 * i) + sign (2 * i' + 1) = 0
      simp [sign, Nat.add_mod]
    · filter_upwards [h2] with n hn
      refine ⟨Or.inr ?_, ?_⟩
      · simpa [smul_eq_mul] using (S n).nsmul_mem (donorSup_mem (S n) n) (i - i')
      · obtain ⟨t, rfl⟩ := hn
        have ht : 2 * t / 2 = t := by omega
        have hi : 2 * i / 2 = i := by omega
        have hi' : (2 * i' + 1) / 2 = i' := by omega
        have hs : sign (2 * i) = 1 := by simp [sign]
        have hs' : sign (2 * i' + 1) = -1 := by simp [sign, Nat.add_mod]
        convert dvd_zero (leastPositive (S (2 * t)) : ℤ) using 1
        simp only [origin, ht, hi, hi', hs, hs']
        push_cast [Nat.cast_sub h₁]
        ring
    · exact (hβ.const_mul ((i - i' : ℕ) : ℝ)).congr fun n => by
        push_cast
        ring

/-! ## Phase bounds from `Cert11D` -/

open Erdos361.Certificates

private theorem min_le_mul {x lo hi : ℝ} (c : ℝ) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    min (c * lo) (c * hi) ≤ c * x := by
  rcases le_total 0 c with hc | hc
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hlo hc)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hhi hc)

private theorem mul_le_max {x lo hi : ℝ} (c : ℝ) (hlo : lo ≤ x) (hhi : x ≤ hi) :
    c * x ≤ max (c * lo) (c * hi) := by
  rcases le_total 0 c with hc | hc
  · exact (mul_le_mul_of_nonneg_left hhi hc).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left hlo hc).trans (le_max_left _ _)

private theorem sign_cast (v : ℕ) : ((Wedge.Box.sign v : ℚ) : ℝ) = ((sign v : ℤ) : ℝ) := by
  unfold Wedge.Box.sign sign
  split_ifs <;> simp

/-- The lower end of a seat over a box lies below the seat of every point of the box. -/
theorem seatLo_le {B : Wedge.Box} {σ β : ℝ} {N H : ℕ} (ha0 : (B.a0 : ℝ) ≤ a)
    (ha1 : a ≤ B.a1) (hb0 : (B.b0 : ℝ) ≤ β) (hb1 : β ≤ B.b1) (v : ℕ) (i : ℤ) (θ : ℝ) :
    (B.seatLo v i : ℝ) + Wedge.Box.sign v * θ ≤ (scheme σ a β N H).seat v i θ := by
  have h₁ := min_le_mul (i : ℝ) ha0 ha1
  have h₂ : (sign v : ℝ) * ((v / 2 : ℕ) * β) ≤ max ((sign v : ℝ) * ((v / 2 : ℕ) : ℝ) * B.b0)
      ((sign v : ℝ) * ((v / 2 : ℕ) : ℝ) * B.b1) := by
    rw [← mul_assoc]
    exact mul_le_max _ hb0 hb1
  simp only [Wedge.Box.seatLo, Scheme.seat, scheme, one_mul]
  push_cast [Rat.cast_min, Rat.cast_max, sign_cast]
  linarith

/-- The upper end of a seat over a box lies above the seat of every point of the box. -/
theorem seat_le_seatHi {B : Wedge.Box} {σ β : ℝ} {N H : ℕ} (ha0 : (B.a0 : ℝ) ≤ a)
    (ha1 : a ≤ B.a1) (hb0 : (B.b0 : ℝ) ≤ β) (hb1 : β ≤ B.b1) (v : ℕ) (i : ℤ) (θ : ℝ) :
    (scheme σ a β N H).seat v i θ ≤ (B.seatHi v i : ℝ) + Wedge.Box.sign v * θ := by
  have h₁ := mul_le_max (i : ℝ) ha0 ha1
  have h₂ : min ((sign v : ℝ) * ((v / 2 : ℕ) : ℝ) * B.b0) ((sign v : ℝ) * ((v / 2 : ℕ) : ℝ) * B.b1)
      ≤ (sign v : ℝ) * ((v / 2 : ℕ) * β) := by
    rw [← mul_assoc]
    exact min_le_mul _ hb0 hb1
  simp only [Wedge.Box.seatHi, Scheme.seat, scheme, one_mul]
  push_cast [Rat.cast_min, Rat.cast_max, sign_cast]
  linarith

/-- **The host of a box.** For a donor of type `(1, 2)` whose limits `(a, β)` lie in the box and
whose mass is at least the box's mass floor, every limiting scale of members through
`59 n / 140` lies in the box's host: at least `x_n`, at most the cutoff, outside the donor gap
`(β, q)`, and outside the holes left by the words `h D_n + k z_n`. -/
theorem inHost_of_memberLimit (hP : StandingProfile U S P a) (ha₀ : 0 < a) (ha : a < 1 / 4)
    (hp : 0 < P ((1 - 4 * a) / 3)) (hType : DonorType U S 1 2) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) {B : Wedge.Box}
    (ha0 : (B.a0 : ℝ) ≤ a) (ha1 : a ≤ B.a1) (hb1 : β ≤ B.b1) (hb0 : (B.b0 : ℝ) ≤ β)
    (hfloor : (B.massFloor : ℝ) ≤ P ((1 - 4 * a) / 3)) {χ : ZMod 1} {y : ℝ}
    (hy : MemberLimit U S (59 / 140) 1 χ y) : B.InHost y := by
  classical
  obtain ⟨z, hz, hzy⟩ := hy
  obtain ⟨-, -, hlo, -, -⟩ := donorType_bounds hP ha₀ ha hp hType hβ
  push_cast at hlo
  have hcut : ((Wedge.cutoff : ℚ) : ℝ) = 59 / 140 := by norm_num [Wedge.cutoff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Members lie at or above `x_n`.
    have : a ≤ y := le_of_tendsto_of_tendsto hP.scale hzy (by
      filter_upwards [hz] with n hn
      obtain ⟨⟨h1, -⟩, hS⟩ := mem_prefixMembers.mp hn.1
      have : leastPositive (S n) ≤ z n := Nat.sInf_le ⟨h1, hS⟩
      exact div_le_div_of_nonneg_right (by exact_mod_cast this) (Nat.cast_nonneg n))
    linarith
  · -- Members lie at or below the cutoff.
    rw [hcut]
    refine le_of_tendsto hzy ?_
    filter_upwards [hz, hP.le_atTop (eventually_gt_atTop 0)] with n hn hpos
    obtain ⟨⟨-, hE⟩, -⟩ := mem_prefixMembers.mp hn.1
    have hpos' : (0 : ℝ) < n := by exact_mod_cast hpos
    rw [div_le_iff₀ hpos']
    calc (z n : ℝ) ≤ (⌊59 / 140 * (n : ℝ)⌋₊ : ℕ) := by exact_mod_cast hE
      _ ≤ 59 / 140 * n := Nat.floor_le (by positivity)
  · -- The donor leaves no members in `(β, q)`.
    rintro ⟨h₁, h₂⟩
    have hq : ((((1 - 4 * B.a1) / 3 : ℚ)) : ℝ) ≤ (1 - 4 * a) / 3 := by
      push_cast
      linarith
    have hcutoff := donorUpperCutoff_tendsto hP.le_atTop hP.scale ha
    obtain ⟨n, hzn, hlow, hhigh, hb⟩ := (hz.and ((hP.scale.eventually_lt hzy (by
      linarith)).and ((hzy.eventually_lt hcutoff (by linarith)).and
        (hβ.eventually_lt hzy (by linarith))))).exists
    have hn : (0 : ℝ) < n := by
      by_contra hn
      have hn0 : (n : ℝ) = 0 := le_antisymm (not_lt.mp hn) (Nat.cast_nonneg n)
      rw [hn0, div_zero, div_zero] at hlow
      exact lt_irrefl _ hlow
    rw [div_lt_div_iff_of_pos_right hn] at hlow hhigh hb
    have hzD : z n ∈ donor (S n) n := by
      unfold donor
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
        (mem_prefixMembers.mp hzn.1).2⟩
      · exact_mod_cast hlow.le
      · exact_mod_cast hhigh.le
    have := Finset.le_sup (f := id) hzD
    have : (z n : ℝ) ≤ ((donor (S n) n).sup id : ℕ) := by exact_mod_cast this
    linarith
  · -- The words `h D_n + k z_n` do not straddle `n`.
    intro h hh k hk
    rintro ⟨h₁, h₂⟩
    obtain ⟨hh4, -⟩ := Finset.mem_Icc.mp hh
    obtain ⟨hk1, -⟩ := Finset.mem_Icc.mp hk
    have hw := donorWord_omitted hP ha₀ ha hp hType hβ (h := h) (by omega)
      (g := fun n => k * z n) (γ := k * y)
      (hz.mono fun n hn => by simpa using (S n).nsmul_mem (mem_prefixMembers.mp hn.1).2 k)
      ((hzy.const_mul (k : ℝ)).congr fun n => by push_cast; ring)
      (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    simp only [Wedge.Box.holeUpper, Wedge.Box.holeLower] at h₁ h₂
    push_cast at h₁ h₂ hw
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk1
    rw [div_lt_iff₀ hk'] at h₁
    rw [lt_div_iff₀ hk'] at h₂
    have h4 : (0 : ℝ) ≤ h - 4 := by
      have : (4 : ℝ) ≤ h := by exact_mod_cast hh4
      linarith
    have m₁ := mul_le_mul_of_nonneg_left ha1 h4
    have m₂ := mul_le_mul_of_nonneg_left hb0 h4
    rcases hw with hw | hw <;> nlinarith

/-- A seat count feasible for the phase path at a point of the box is feasible for the box. -/
theorem feasible_box {B : Wedge.Box} {β : ℝ} (ha0 : (B.a0 : ℝ) ≤ a) (ha1 : a ≤ B.a1)
    (hb0 : (B.b0 : ℝ) ≤ β) (hb1 : β ≤ B.b1)
    (hhost : ∀ (χ : ZMod 1) y, MemberLimit U S (59 / 140) 1 χ y → B.InHost y) {N : ℕ} {θ : ℝ}
    {c : ℕ → ℕ} (hc : (scheme (59 / 140) a β N 2).Feasible U S 0 θ c) :
    B.Feasible N 2 θ c := by
  obtain ⟨hseat, hpair⟩ := hc
  have hcut : ((Wedge.cutoff : ℚ) : ℝ) = 59 / 140 := by norm_num [Wedge.cutoff]
  refine ⟨fun v hv => ?_, fun i i' h₁ h₂ h₃ h₄ hc₁ hc₂ => ?_⟩
  · rcases hseat v hv with h0 | ⟨i, hlow, hhigh, hmem⟩
    · exact Or.inl h0
    · have hlo := seatLo_le (N := N) (H := 2) (σ := 59 / 140) ha0 ha1 hb0 hb1 v i θ
      have hhi := seat_le_seatHi (N := N) (H := 2) (σ := 59 / 140) ha0 ha1 hb0 hb1 v (i + 1) θ
      refine Or.inr ⟨i, ⟨?_, ?_⟩, fun j hj => ⟨_, hhost _ _ (hmem j hj),
        seatLo_le ha0 ha1 hb0 hb1 v _ θ, seat_le_seatHi ha0 ha1 hb0 hb1 v _ θ⟩⟩
      · rw [hcut]
        exact hlo.trans hlow
      · rw [hcut]
        exact hhigh.trans hhi
  · have hr : ((2 * i, 2 * i' + 1, ((i - i' : ℕ) : ℝ) * β) : ℕ × ℕ × ℝ) ∈
        (scheme (59 / 140) a β N 2).pairs :=
      mem_pairs.mpr ⟨i, i', h₁, h₂, h₃, h₄, rfl⟩
    have h := hpair _ hr hc₁ hc₂
    dsimp only [scheme] at h
    have hC : (0 : ℝ) ≤ ((c (2 * i) + c (2 * i' + 1) : ℕ) : ℝ) - 1 := by
      have : (1 : ℝ) ≤ ((c (2 * i) + c (2 * i' + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ c (2 * i) + c (2 * i' + 1))
      linarith
    have m₁ := mul_le_mul_of_nonneg_left ha0 hC
    have m₂ := mul_le_mul_of_nonneg_left hb1 (Nat.cast_nonneg (α := ℝ) (i - i'))
    have key : (1 : ℝ) ≤ 2 * ((Wedge.cutoff : ℚ) : ℝ) -
        (((c (2 * i) + c (2 * i' + 1) : ℕ) : ℝ) - 1) * B.a0 + ((i - i' : ℕ) : ℝ) * B.b1 := by
      rw [hcut]
      linarith
    exact_mod_cast key

/-- A step function of the box bounds the phase path's feasible totals at every point of the
box. -/
theorem stepBelow_box {B : Wedge.Box} {β : ℝ} (ha0 : (B.a0 : ℝ) ≤ a) (ha1 : a ≤ B.a1)
    (hb0 : (B.b0 : ℝ) ≤ β) (hb1 : β ≤ B.b1)
    (hhost : ∀ (χ : ZMod 1) y, MemberLimit U S (59 / 140) 1 χ y → B.InHost y) {N : ℕ} :
    ∀ {u : ℚ} {segs : List (ℚ × ℕ)}, B.StepBelow N 2 u segs →
      (scheme (59 / 140) a β N 2).StepBelow U S 0 u (segs.map fun s => ((s.1 : ℝ), s.2))
  | u, [], h => by
    show a ≤ 1 * (u : ℝ)
    rw [show u = B.a1 from h, one_mul]
    exact ha1
  | u, (w, z) :: rest, h => by
    obtain ⟨huw, hfin, hrest⟩ := h
    simp only [List.map_cons, Scheme.StepBelow]
    refine ⟨by exact_mod_cast huw, hfin.subset ?_,
      stepBelow_box ha0 ha1 hb0 hb1 hhost hrest⟩
    rintro θ ⟨h₁, h₂, c, hc, hz⟩
    exact ⟨h₁, h₂, c, feasible_box ha0 ha1 hb0 hb1 hhost hc, hz⟩

/-- The integral of a step function on `ℚ` is that of its values in `ℝ`. -/
theorem stepSum_map :
    ∀ (u : ℚ) (segs : List (ℚ × ℕ)),
      PhaseCounting.stepSum u (segs.map fun s => ((s.1 : ℝ), s.2)) = (Wedge.stepSum u segs : ℝ)
  | _, [] => by simp [PhaseCounting.stepSum, Wedge.stepSum]
  | u, (w, z) :: rest => by
    simp only [List.map_cons, PhaseCounting.stepSum, Wedge.stepSum, stepSum_map w rest]
    push_cast
    ring

end PhasePath

open Erdos361.Certificates PhaseCounting

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Reflection excludes type `(1,2)` on the lower part of the join. -/
theorem not_donorType_one_two_phase (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hB : 1 / 10 < P (59 / 140)) (ha₁ : 23 / 196 ≤ a)
    (ha₂ : a ≤ 5 / 42) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) :
    ¬ DonorType U S 1 2 := by
  exact not_donorType_one_two_reflection hP h420 hB (by linarith) (by linarith) hβ

end Erdos361
