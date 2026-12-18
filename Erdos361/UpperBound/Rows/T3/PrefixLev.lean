module

public import Erdos361.UpperBound.Shared.Basic
public import Erdos361.UpperBound.Rows.T3.PrefixTop
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Lev intervals of a positive prefix

A standing profile with positive mass `P(c)` at a cutoff `c ≥ 0` has a positive prefix
`S ∩ [1, c n]` from the least positive member, of scale `a`, to its greatest member, of scale
`a ≤ b ≤ c` (`exists_prefixTop`). Its limiting Lev block (`Shared.levLimitingBlock`) has a
difference step `d`, a translated Lev parameter `j` with `d j P(c) ≤ b - a`, and filled
`k`-fold intervals for `k ≥ 2j` on the lattice `k ρ + d ℤ`. Since the target is omitted, no such
interval contains it. The terminals of rows 14 and 18 and anchors A7 and A8 argue from this.

A word of members whose complement lies in a filled interval of the right class would hit the
target (`word_le`), and a prefix of difference step one has members at odd distance from its
least member (`exists_odd_member`). -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.T3

/-- Repeated sums of members of a submonoid remain in the submonoid. -/
private theorem mem_of_mem_nsmul {S : AddSubmonoid ℕ} {X : Finset ℕ} (hX : ∀ w ∈ X, w ∈ S)
    {k w : ℕ} (hw : w ∈ k • X) : w ∈ S := by
  induction k generalizing w with
  | zero =>
    have hw0 : w = 0 := by simpa using hw
    simp [hw0]
  | succ k ih =>
    rw [succ_nsmul] at hw
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hw
    exact S.add_mem (ih hx) (hX y hy)

/-- **Lev intervals of a positive prefix.** A standing profile with `P(c) > 0` at `c ≥ 0` has a
difference step `d ≥ 1`, a translated Lev parameter `j ≥ 1`, a residue `ρ` modulo `d` and a top
scale `a ≤ b ≤ c` with `d j P(c) ≤ b - a`, such that for every `k ≥ 2j` with targets eventually
on the lattice `k ρ + d ℤ`, the `k`-fold Lev interval does not straddle the target: its lower end
`k a + 2j(b - a) - j(j + 1) d P(c)` is at least `1` or its upper end
`k a + (k - 2j)(b - a) + j(j + 1) d P(c)` is at most `1`. -/
theorem prefixLev {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a c : ℝ}
    (hP : StandingProfile U S P a) (hc : 0 ≤ c) (hm : 0 < P c) :
    ∃ (d j : ℕ) (ρ : ZMod d) (b : ℝ), 1 ≤ d ∧ 1 ≤ j ∧ a ≤ b ∧ b ≤ c ∧
      d * j * P c ≤ b - a ∧ ∀ k : ℕ, 2 * j ≤ k → (∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ) →
        1 ≤ (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P c ∨
        (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * P c ≤ 1 := by
  classical
  obtain ⟨y, b, hab, hbc, -, -, hwLim, hblock⟩ := exists_prefixTop hP hc hm
  let X (n : ℕ) := prefixMembers (S n) ⌊c * n⌋₊
  let x (n : ℕ) := leastPositive (S n)
  have hXcard : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P c)) := hP.tendsto c
  have hpos : ∀ᶠ n in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  obtain ⟨d, j, ρ, hd, hj, -, -, -, hwLo, -, hnsmul, hends⟩ :=
    Shared.levLimitingBlock U X x y (P c) a (b - a) hP.le_atTop hblock hXcard hm hP.scale hwLim
  refine ⟨d, j, ρ, b, hd, hj, hab, hbc, hwLo, fun k hk hρ => ?_⟩
  by_contra! h
  obtain ⟨hlo, hhi⟩ := h
  let Γ (n : ℕ) := d * levEndpoint ((y n - x n) / d) (X n).card
  have hLo := (hends k).1.eventually (gt_mem_nhds hlo)
  have hHi := (hends k).2.eventually (lt_mem_nhds hhi)
  have hEv := ((((hpos.and hP.omits).and hρ).and (hnsmul k hk)).and hLo).and hHi
  obtain ⟨n, ⟨⟨⟨⟨⟨hn, hnS⟩, hnr⟩, hnb⟩, hnlower⟩, hnupper⟩⟩ := hEv.exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : ((k * x n + Γ n : ℕ) : ℝ) / n < 1 := hnlower
  have hZ : 1 < ((k * y n : ℕ) : ℝ) / n - (Γ n : ℝ) / n := hnupper
  rw [div_lt_iff₀ hn', one_mul] at hL
  rw [← sub_div, lt_div_iff₀ hn', one_mul] at hZ
  have hL' : k * x n + Γ n ≤ n := by exact_mod_cast hL.le
  have hZ' : n + Γ n ≤ k * y n := by
    exact_mod_cast (show (n : ℝ) + Γ n ≤ ((k * y n : ℕ) : ℝ) by linarith)
  exact hnS (mem_of_mem_nsmul (fun w hw => (mem_prefixMembers.mp hw).2) (hnb n hnr hL' hZ'))

/-- **The Lev block of a positive prefix.** A standing profile with `P(c) > 0` at `c ≥ 0` has a
difference step `d ≥ 1`, a translated Lev parameter `j ≥ 1`, the residue `ρ` of the least
positive member modulo `d`, and the greatest prefix members `y n`, of scale `a ≤ b ≤ c` with
`P b = P c` and `d j P(c) ≤ b - a ≤ d (j + 1) P(c)`. Eventually the prefix lies in `[x n, y n]`
and has difference step `d` from `x n`. For every `k ≥ 2j`, every integer of class
`k ρ` strictly inside the `k`-fold Lev interval, from `k a + 2j(b - a) - j(j + 1) d P(c)` to
`k a + (k - 2j)(b - a) + j(j + 1) d P(c)`, is eventually a member. This form also keeps
`y n` in the prefix and the limit of the span `y n - x n`, which the limiting Freiman bound
needs. -/
theorem prefixLevBlock_mem {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a c : ℝ}
    (hP : StandingProfile U S P a) (hc : 0 ≤ c) (hm : 0 < P c) :
    ∃ (d j : ℕ) (ρ : ZMod d) (y : ℕ → ℕ) (b : ℝ), 1 ≤ d ∧ 1 ≤ j ∧ a ≤ b ∧ b ≤ c ∧
      P b = P c ∧ d * j * P c ≤ b - a ∧ b - a ≤ d * (j + 1) * P c ∧
      Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b) ∧
      Tendsto (fun n => ((y n - leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (b - a)) ∧
      (∀ᶠ n in U, y n ∈ prefixMembers (S n) ⌊c * n⌋₊ ∧ (leastPositive (S n) : ZMod d) = ρ ∧
        differenceStep (prefixMembers (S n) ⌊c * n⌋₊) (leastPositive (S n)) = d ∧
        leastPositive (S n) ∈ prefixMembers (S n) ⌊c * n⌋₊ ∧
        prefixMembers (S n) ⌊c * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n)) ∧
      ∀ k : ℕ, 2 * j ≤ k → ∀ lo hi : ℝ,
        (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P c < lo →
        hi < (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * P c →
        ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod d) = k * ρ → lo * n ≤ z → (z : ℝ) ≤ hi * n → z ∈ S n := by
  classical
  obtain ⟨y, b, hab, hbc, hPb, hbLim, hwLim, hblock⟩ := exists_prefixTop hP hc hm
  let X (n : ℕ) := prefixMembers (S n) ⌊c * n⌋₊
  let x (n : ℕ) := leastPositive (S n)
  have hXcard : Tendsto (fun n => ((X n).card : ℝ) / n) U (𝓝 (P c)) := hP.tendsto c
  have hpos : ∀ᶠ n in U, 0 < n := hP.le_atTop (eventually_gt_atTop 0)
  obtain ⟨d, j, ρ, hd, hj, -, -, hev, hwLo, hwHi, hnsmul, hends⟩ :=
    Shared.levLimitingBlock U X x y (P c) a (b - a) hP.le_atTop hblock hXcard hm hP.scale hwLim
  refine ⟨d, j, ρ, y, b, hd, hj, hab, hbc, hPb, hwLo, hwHi, hbLim, hwLim, ?_,
    fun k hk lo hi hlo hhi => ?_⟩
  · filter_upwards [hblock, hev] with n hn hn'
    exact ⟨hn.2.1, hn'.2.2, hn'.1, hn.1, hn.2.2⟩
  let Γ (n : ℕ) := d * levEndpoint ((y n - x n) / d) (X n).card
  have hLo := (hends k).1.eventually (gt_mem_nhds hlo)
  have hHi := (hends k).2.eventually (lt_mem_nhds hhi)
  filter_upwards [hpos, hnsmul k hk, hLo, hHi] with n hn hnb hnlower hnupper
  intro z hz hloz hzhi
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : ((k * x n + Γ n : ℕ) : ℝ) / n < lo := hnlower
  have hZ : hi < ((k * y n : ℕ) : ℝ) / n - (Γ n : ℝ) / n := hnupper
  rw [div_lt_iff₀ hn'] at hL
  rw [← sub_div, lt_div_iff₀ hn'] at hZ
  have hL' : k * x n + Γ n ≤ z := by exact_mod_cast (hL.trans_le hloz).le
  have hZ' : z + Γ n ≤ k * y n := by
    exact_mod_cast (show (z : ℝ) + Γ n ≤ ((k * y n : ℕ) : ℝ) by linarith)
  exact mem_of_mem_nsmul (fun w hw => (mem_prefixMembers.mp hw).2) (hnb z hz hL' hZ')

/-- **The Lev block of a positive prefix**, with the greatest prefix members `y n` only known to
be members (`prefixLevBlock_mem`). -/
theorem prefixLevBlock {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a c : ℝ}
    (hP : StandingProfile U S P a) (hc : 0 ≤ c) (hm : 0 < P c) :
    ∃ (d j : ℕ) (ρ : ZMod d) (y : ℕ → ℕ) (b : ℝ), 1 ≤ d ∧ 1 ≤ j ∧ a ≤ b ∧ b ≤ c ∧
      P b = P c ∧ d * j * P c ≤ b - a ∧ b - a ≤ d * (j + 1) * P c ∧
      Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b) ∧
      (∀ᶠ n in U, y n ∈ S n ∧ (leastPositive (S n) : ZMod d) = ρ ∧
        differenceStep (prefixMembers (S n) ⌊c * n⌋₊) (leastPositive (S n)) = d ∧
        leastPositive (S n) ∈ prefixMembers (S n) ⌊c * n⌋₊ ∧
        prefixMembers (S n) ⌊c * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n)) ∧
      ∀ k : ℕ, 2 * j ≤ k → ∀ lo hi : ℝ,
        (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P c < lo →
        hi < (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * P c →
        ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod d) = k * ρ → lo * n ≤ z → (z : ℝ) ≤ hi * n → z ∈ S n := by
  obtain ⟨d, j, ρ, y, b, hd, hj, hab, hbc, hPb, hwLo, hwHi, hbLim, -, hev, hfill⟩ :=
    prefixLevBlock_mem hP hc hm
  exact ⟨d, j, ρ, y, b, hd, hj, hab, hbc, hPb, hwLo, hwHi, hbLim,
    hev.mono fun n hn => ⟨(mem_prefixMembers.mp hn.1).2, hn.2⟩, hfill⟩

/-- **A word through a filled Lev interval.** Suppose every integer of class `k ρ` modulo `d`
strictly inside `(L, R)` is eventually a member, and members `m n` of limiting scale `M < 1`
eventually leave `n - m n` in that class. Since the target is omitted, `1 - M` is not strictly
inside `(L, R)`. -/
theorem word_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a L R M : ℝ}
    {d k : ℕ} {ρ : ZMod d} {m : ℕ → ℕ} (hP : StandingProfile U S P a)
    (hfill : ∀ lo hi : ℝ, L < lo → hi < R → ∀ᶠ n : ℕ in U, ∀ z : ℕ, (z : ZMod d) = k * ρ →
      lo * n ≤ z → (z : ℝ) ≤ hi * n → z ∈ S n)
    (hm : ∀ᶠ n in U, m n ∈ S n ∧ (n : ZMod d) = k * ρ + m n)
    (hM : Tendsto (fun n => (m n : ℝ) / n) U (𝓝 M)) (hM1 : M < 1) :
    1 - M ≤ L ∨ R ≤ 1 - M := by
  by_contra! h
  obtain ⟨hL, hR⟩ := h
  have hIoo := hM.eventually (Ioo_mem_nhds (show 1 - (1 - M + R) / 2 < M by linarith)
    (show M < 1 - (L + (1 - M)) / 2 by linarith))
  have hev := ((((hfill ((L + (1 - M)) / 2) ((1 - M + R) / 2) (by linarith) (by linarith)).and
    hm).and hIoo).and (hM.eventually (gt_mem_nhds hM1))).and
    (hP.omits.and (hP.le_atTop (eventually_gt_atTop 0)))
  obtain ⟨n, ⟨⟨⟨hn, hmS, hres⟩, hlo, hhi⟩, hm1⟩, hnS, hn0⟩ := hev.exists
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [lt_div_iff₀ hn'] at hlo
  rw [div_lt_iff₀ hn'] at hhi hm1
  have hmn : m n ≤ n := by exact_mod_cast (show (m n : ℝ) ≤ n by linarith)
  have hz := hn (n - m n) (by rw [Nat.cast_sub hmn, hres]; ring)
    (by rw [Nat.cast_sub hmn]; linarith) (by rw [Nat.cast_sub hmn]; linarith)
  apply hnS
  have := (S n).add_mem hz hmS
  rwa [Nat.sub_add_cancel hmn] at this

/-- **A member at odd distance.** If the prefix through `c` eventually lies in `[x n, y n]`, with
`y n` of scale `b` and difference step one from the least positive member `x n`, it has members
`v n ≢ x n` modulo 2 of a limiting scale `V ∈ [a, b]`. -/
theorem exists_odd_member {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a b c : ℝ}
    {y : ℕ → ℕ} (hP : StandingProfile U S P a) (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hstep : ∀ᶠ n in U,
      differenceStep (prefixMembers (S n) ⌊c * n⌋₊) (leastPositive (S n)) = 1 ∧
        prefixMembers (S n) ⌊c * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n)) :
    ∃ (v : ℕ → ℕ) (V : ℝ), a ≤ V ∧ V ≤ b ∧ Tendsto (fun n => (v n : ℝ) / n) U (𝓝 V) ∧
      ∀ᶠ n in U, v n ∈ S n ∧ (v n : ZMod 2) = leastPositive (S n) + 1 := by
  classical
  let X (n : ℕ) := prefixMembers (S n) ⌊c * n⌋₊
  let x (n : ℕ) := leastPositive (S n)
  -- Step one leaves a member at odd distance from `x n`.
  have hodd : ∀ᶠ n in U, ∃ z ∈ X n, ¬ 2 ∣ z - x n := by
    filter_upwards [hstep] with n hn
    by_contra! h
    have h2 : 2 ∣ differenceStep (X n) (x n) := Finset.dvd_gcd h
    rw [hn.1] at h2
    norm_num at h2
  let v (n : ℕ) : ℕ := if h : ∃ z ∈ X n, ¬ 2 ∣ z - x n then h.choose else 0
  have hv : ∀ᶠ n in U, v n ∈ X n ∧ ¬ 2 ∣ v n - x n := by
    filter_upwards [hodd] with n hn
    simp only [v, hn, ↓reduceDIte]
    exact hn.choose_spec
  have hvb : ∀ᶠ n in U, x n ≤ v n ∧ v n ≤ y n := by
    filter_upwards [hv, hstep] with n hn hs
    exact Finset.mem_Icc.mp (hs.2 hn.1)
  have hdiv {f g : ℕ → ℕ} (h : ∀ᶠ n in U, f n ≤ g n) :
      ∀ᶠ n in U, (f n : ℝ) / n ≤ (g n : ℝ) / n :=
    h.mono fun n hn => div_le_div_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg n)
  obtain ⟨V, -, -, hV⟩ := Shared.boundedTendsto U (fun n => (v n : ℝ) / n) 0 (b + 1) (by
    filter_upwards [hdiv (hvb.mono fun n hn => hn.2), hy.eventually (gt_mem_nhds (lt_add_one b))]
      with n hn hyn
    exact ⟨by positivity, hn.trans hyn.le⟩)
  refine ⟨v, V, le_of_tendsto_of_tendsto hP.scale hV (hdiv (hvb.mono fun n hn => hn.1)),
    le_of_tendsto_of_tendsto hV hy (hdiv (hvb.mono fun n hn => hn.2)), hV, ?_⟩
  filter_upwards [hv, hvb] with n hn hb
  refine ⟨(mem_prefixMembers.mp hn.1).2, ?_⟩
  have h₁ : ((v n - x n : ℕ) : ZMod 2) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hn.2
  have h₂ : ∀ u : ZMod 2, u ≠ 0 → u = 1 := by decide
  have h₃ := h₂ _ h₁
  rw [Nat.cast_sub hb.1] at h₃
  linear_combination h₃

end Erdos361.T3
