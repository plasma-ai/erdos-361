module

public import Erdos361.Certificates.Cert11A.Donor
public import Erdos361.Certificates.Cert11A.Phase
public import Erdos361.UpperBound.General.JoinPhasePath
import Erdos361.Certificates.Cert11A.Sound
import Erdos361.UpperBound.Shared.DonorPacking
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Labeled phase paths

The ternary and parity paths at the join count starts `r < x_n` with parameter `r / x_n` and
labels: residues modulo `m` scaled by a unit `ι`. Vertex `v` of a path of `N` vertices is the
class of `n/2 + (-1)^v (r - ⌊v/2⌋ β_n)` modulo `x_n`, and neighbours are joined by the shift `0`
or `β_n`, which with their two classes adds up to `n`. `LabeledPath.scheme` is the
phase-counting scheme for a labeled path `Certificates.Cert11A.Path` of the certificate library,
and `LabeledPath.realized` realizes it when `2m` divides the targets and `ι x_n` and `ι β_n` are
eventually constant.

If every limiting member scale of label `χ` lies in the path's host of `χ` on a box containing
`(a, β)`, and the pair rule forbids two occupied neighbours (`2σ + β < 1 + a`), then the
box's bound `Path.Below` gives `P(σ) < T` (`LabeledPath.lt_of_below`). For the path
`Cert11A.donorPath` of a donor of type `(d, 1)`, `LabeledPath.inHost` gives the hosts. -/

@[expose] public section

open Filter Topology

namespace Erdos361

open Shared

namespace LabeledPath

open PhaseCounting Certificates

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The pair rules of a labeled path of `N` vertices: neighbours `v` and `v + 1`, joined by
the shift `0` from an even `v` and `β` from an odd `v`. -/
noncomputable def pairs (N : ℕ) (β : ℝ) : List (ℕ × ℕ × ℝ) :=
  (List.range N).filterMap fun v =>
    if v + 1 < N then some (v, v + 1, if v % 2 = 0 then 0 else β) else none

/-- The pair rules of a labeled path are its neighbours with their shifts. -/
theorem mem_pairs {N : ℕ} {β : ℝ} {r : ℕ × ℕ × ℝ} :
    r ∈ pairs N β ↔ ∃ v, v + 1 < N ∧ r = (v, v + 1, if v % 2 = 0 then 0 else β) := by
  simp only [pairs, List.mem_filterMap, List.mem_range, Option.ite_none_right_eq_some,
    Option.some.injEq]
  constructor
  · rintro ⟨v, -, hv, rfl⟩
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, by omega, hv, rfl⟩

/-- **The scheme of a labeled path** for `a`, a donor of limiting maximum `β` and the unit
`ι`. Vertex `v` has sign `(-1)^v`, origin scale `1/2 - (-1)^v ⌊v/2⌋ β` and origin label
`-(-1)^v ⌊v/2⌋ f`, and the start `r < x_n` has parameter `r / x_n`. -/
noncomputable def scheme (Φ : Cert11A.Path) (a β : ℝ) (ι : ZMod Φ.labels) :
    Scheme Φ.labels where
  cutoff := Φ.cutoff
  scale := a
  rate := a
  size := Φ.size
  sign := PhasePath.sign
  base v := 1 / 2 - PhasePath.sign v * ((v / 2 : ℕ) * β)
  unit := ι
  label v := ((-(PhasePath.sign v * (v / 2 : ℕ)) * Φ.shift : ℤ) : ZMod Φ.labels)
  step := Φ.step
  pairs := pairs Φ.size β

/-- The scheme's signs are the certificate's. -/
theorem sign_eq (v : ℕ) : PhasePath.sign v = Cert11A.sign v := rfl

/-- **The labeled path is realized** when `2m` divides the targets, by the origins of the
phase path, the start denominators `D_n = x_n`, and for neighbours the shift `0` or `β_n`. -/
theorem realized (hP : StandingProfile U S P a) {Φ : Cert11A.Path}
    (hm : ∀ᶠ n in U, 2 * Φ.labels ∣ n) (hσ : 0 ≤ (Φ.cutoff : ℝ)) (ha : 0 < a) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β))
    {ι : ZMod Φ.labels} (hι : IsUnit ι)
    (he : ∀ᶠ n in U, ι * (leastPositive (S n) : ZMod Φ.labels) = Φ.step)
    (hf : ∀ᶠ n in U, ι * (((donor (S n) n).sup id : ℕ) : ZMod Φ.labels) = Φ.shift) :
    (scheme Φ a β ι).Realized U S (PhasePath.origin S) fun n => leastPositive (S n) := by
  have h2 : ∀ᶠ n in U, 2 ∣ n := hm.mono fun n hn => dvd_trans (dvd_mul_right 2 _) hn
  have hR := PhasePath.realized hP h2 hσ ha hβ Φ.size 0
  refine ⟨hσ, ha, ha, hR.sign, hR.origin, hP.scale, hι, ?_, he, ?_⟩
  · filter_upwards [hm, hf] with n hn hfn v _
    obtain ⟨t, rfl⟩ := hn
    have hdiv : 2 * Φ.labels * t / 2 = Φ.labels * t := by
      rw [mul_assoc]
      exact Nat.mul_div_cancel_left _ two_pos
    show ι * ((PhasePath.origin S v (2 * Φ.labels * t) : ℤ) : ZMod Φ.labels) =
      ((-(PhasePath.sign v * (v / 2 : ℕ)) * Φ.shift : ℤ) : ZMod Φ.labels)
    simp only [PhasePath.origin, hdiv]
    generalize v / 2 = w
    push_cast at hfn ⊢
    rw [ZMod.natCast_self]
    linear_combination (-((PhasePath.sign v : ZMod Φ.labels) * (w : ZMod Φ.labels))) * hfn
  · intro r hr
    obtain ⟨v, hv, rfl⟩ := mem_pairs.mp hr
    refine ⟨show v < Φ.size by omega, show v + 1 < Φ.size from hv, ?_,
      fun n => if v % 2 = 0 then 0 else (donor (S n) n).sup id, ?_, ?_⟩
    · show PhasePath.sign v + PhasePath.sign (v + 1) = 0
      simp only [PhasePath.sign]
      split_ifs <;> omega
    · filter_upwards [h2] with n hn
      obtain ⟨t, rfl⟩ := hn
      have ht : 2 * t / 2 = t := by omega
      obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' v
      · have hi : 2 * i / 2 = i := by omega
        have hi' : (2 * i + 1) / 2 = i := by omega
        have hs : PhasePath.sign (2 * i) = 1 := by simp [PhasePath.sign]
        have hs' : PhasePath.sign (2 * i + 1) = -1 := by simp [PhasePath.sign, Nat.add_mod]
        have hev : 2 * i % 2 = 0 := by omega
        simp only [hev, ↓reduceIte]
        refine ⟨by simp, ?_⟩
        convert dvd_zero (leastPositive (S (2 * t)) : ℤ) using 1
        simp only [PhasePath.origin, ht, hi, hi', hs, hs']
        push_cast
        ring
      · have hi : (2 * i + 1) / 2 = i := by omega
        have hi' : (2 * i + 1 + 1) / 2 = i + 1 := by omega
        have hs : PhasePath.sign (2 * i + 1) = -1 := by simp [PhasePath.sign, Nat.add_mod]
        have hs' : PhasePath.sign (2 * i + 1 + 1) = 1 := by
          simp [PhasePath.sign, Nat.add_mod]
        have hodd : (2 * i + 1) % 2 = 1 := by omega
        simp only [hodd, one_ne_zero, ↓reduceIte]
        refine ⟨Or.inr (PhasePath.donorSup_mem (S (2 * t)) (2 * t)), ?_⟩
        convert dvd_zero (leastPositive (S (2 * t)) : ℤ) using 1
        simp only [PhasePath.origin, ht, hi, hi', hs, hs']
        push_cast
        ring
    · by_cases hv2 : v % 2 = 0
      · simp only [hv2, ↓reduceIte, Nat.cast_zero, zero_div]
        exact tendsto_const_nhds
      · simp only [hv2, ↓reduceIte]
        exact hβ

/-- A donor element of difference step `d` is congruent to `x_n` modulo `d`. -/
theorem donor_cast {T : AddSubmonoid ℕ} {n z d : ℕ} (hz : z ∈ donor T n)
    (hd : differenceStep (donor T n) (leastPositive T) = d) :
    (z : ZMod d) = (leastPositive T : ZMod d) := by
  classical
  have hdvd := Finset.gcd_dvd (f := (· - leastPositive T)) hz
  unfold differenceStep at hd
  rw [hd] at hdvd
  have hle : leastPositive T ≤ z := by
    unfold donor at hz
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1).1
  rw [ZMod.natCast_eq_natCast_iff']
  exact ((Nat.modEq_iff_dvd' hle).mpr hdvd).symm

/-- **The hosts of a donor's path.** For a donor of type `(d, 1)` with mass `p > c`, a
limiting member scale of label `χ` lies in the host of `χ` on a box containing `(a, β)`, when
`d ∣ n` and the unit `ι` gives `x_n` the label `e`. Members below `q` are donor elements, of
label `e` and at most `β_n`, and the words `h D_n + k z_n` with `h e + k χ ≡ 0` do not
straddle `n`. -/
theorem inHost (hP : StandingProfile U S P a) (ha₀ : 0 < a) (ha : a < 1 / 4)
    (hp : 0 < P ((1 - 4 * a) / 3)) {d : ℕ} (hType : DonorType U S d 1) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β))
    (hd : ∀ᶠ n in U, d ∣ n) {e : ℕ} (hed : e < d) {ι : ZMod d} (hι : IsUnit ι)
    (he : ∀ᶠ n in U, ι * (leastPositive (S n) : ZMod d) = e) {N : ℕ} {σ c : ℚ}
    (hσ : (0 : ℝ) ≤ σ) {B : Wedge.Box} (ha0 : (B.a0 : ℝ) ≤ a) (ha1 : a ≤ B.a1)
    (hb0 : (B.b0 : ℝ) ≤ β) (hb1 : β ≤ B.b1) (hc : (c : ℝ) < P ((1 - 4 * a) / 3))
    {χ : ZMod d} {y : ℝ} (hy : MemberLimit U S σ ι χ y) :
    (Cert11A.donorPath d N e σ c).InHost B χ.val y := by
  classical
  have : NeZero d := ⟨by omega⟩
  obtain ⟨z, hz, hzy⟩ := hy
  -- Members lie at or above `x_n`.
  have hleast : ∀ᶠ n in U, leastPositive (S n) ≤ z n := hz.mono fun n hn => by
    obtain ⟨⟨h1, -⟩, hS⟩ := mem_prefixMembers.mp hn.1
    exact Nat.sInf_le ⟨h1, hS⟩
  -- A member below `q` is a donor element.
  have hdonor (hq : y < (1 - 4 * a) / 3) : ∀ᶠ n in U, z n ∈ donor (S n) n := by
    filter_upwards [hz, hleast, hzy.eventually_lt (donorUpperCutoff_tendsto hP.le_atTop
      hP.scale ha) hq, hP.le_atTop (eventually_gt_atTop 0)] with n hn hle hlt hpos
    have hpos' : (0 : ℝ) < n := by exact_mod_cast hpos
    rw [div_lt_div_iff_of_pos_right hpos'] at hlt
    unfold donor
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hle, by exact_mod_cast hlt.le⟩,
      (mem_prefixMembers.mp hn.1).2⟩
  refine ⟨?_, ?_, fun code l r hcode => ?_⟩
  · have : a ≤ y := le_of_tendsto_of_tendsto hP.scale hzy (hleast.mono fun n hn =>
      div_le_div_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg n))
    linarith
  · refine le_of_tendsto hzy ?_
    filter_upwards [hz, hP.le_atTop (eventually_gt_atTop 0)] with n hn hpos
    obtain ⟨⟨-, hE⟩, -⟩ := mem_prefixMembers.mp hn.1
    have hpos' : (0 : ℝ) < n := by exact_mod_cast hpos
    rw [div_le_iff₀ hpos']
    calc (z n : ℝ) ≤ (⌊(σ : ℝ) * (n : ℝ)⌋₊ : ℕ) := by exact_mod_cast hE
      _ ≤ σ * n := Nat.floor_le (by positivity)
  rintro ⟨h₁, h₂⟩
  simp only [Cert11A.donorPath, Cert11A.donorHole] at hcode
  by_cases hc0 : code = 0
  · -- The donor gap: members below `q` are donor elements, of label `e` and at most `β_n`.
    simp only [hc0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hcode
    obtain ⟨hl, rfl⟩ := hcode
    have hq : y < (1 - 4 * a) / 3 := by
      push_cast at h₂
      linarith
    by_cases hχ : χ.val = e
    · simp only [hχ, ↓reduceIte] at hl
      subst hl
      have : y ≤ β := le_of_tendsto_of_tendsto hzy hβ ((hdonor hq).mono fun n hn =>
        div_le_div_of_nonneg_right (by exact_mod_cast Finset.le_sup (f := id) hn)
          (Nat.cast_nonneg n))
      linarith
    · obtain ⟨n, hzn, hD, hT, hen⟩ := (hz.and ((hdonor hq).and (hType.and he))).exists
      have : χ = e := by rw [← hzn.2, donor_cast hD hT.1, hen]
      exact hχ (by rw [this, ZMod.val_cast_of_lt hed])
  · -- The words `h D_n + k z_n` with `h e + k χ ≡ 0 (mod d)` do not straddle `n`.
    simp only [hc0, ↓reduceIte] at hcode
    split_ifs at hcode with hcd
    simp only [Option.some.injEq, Prod.mk.injEq] at hcode
    obtain ⟨rfl, rfl⟩ := hcode
    obtain ⟨h, hh⟩ : ∃ h, h = 2 + (code - 1) / 8 := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k, k = 1 + (code - 1) % 8 := ⟨_, rfl⟩
    rw [← hh, ← hk] at h₁ h₂ hcd
    have hk1 : 1 ≤ k := by omega
    have hh2 : 2 ≤ h := by omega
    have hcl : ((h * e + k * χ.val : ℕ) : ZMod d) = 0 :=
      (ZMod.natCast_eq_zero_iff _ d).mpr (Nat.dvd_of_mod_eq_zero hcd.2)
    push_cast at hcl
    rw [ZMod.natCast_zmod_val] at hcl
    have hw := donorWord_omitted hP ha₀ ha hp hType hβ (h := h) (by omega)
      (g := fun n => k * z n) (γ := k * y)
      (hz.mono fun n hn => by simpa using (S n).nsmul_mem (mem_prefixMembers.mp hn.1).2 k)
      ((hzy.const_mul (k : ℝ)).congr fun n => by push_cast; ring) (by
        filter_upwards [hd, hz, he] with n hn hzn hen
        rw [(ZMod.natCast_eq_zero_iff _ d).mpr hn]
        push_cast
        have : ι * (h * (leastPositive (S n) : ZMod d) + k * (z n : ZMod d)) = 0 := by
          linear_combination (h : ZMod d) * hen + (k : ZMod d) * hzn.2 + hcl
        exact (hι.mul_right_eq_zero.mp this).symm)
    simp only [Cert11A.donorUpper, Cert11A.donorLower] at h₁ h₂
    push_cast at h₁ h₂ hw
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk1
    rw [div_lt_iff₀ hk'] at h₁
    rw [lt_div_iff₀ hk'] at h₂
    have h2 : (0 : ℝ) ≤ h - 2 := by
      have : (2 : ℝ) ≤ h := by exact_mod_cast hh2
      linarith
    have m₁ := mul_le_mul_of_nonneg_left ha1 h2
    have m₂ := mul_le_mul_of_nonneg_left hb0 h2
    have m₃ := mul_le_mul_of_nonneg_left hc.le (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    rcases hw with hw | hw <;> nlinarith

variable {Φ : Cert11A.Path} {B : Wedge.Box} {β : ℝ} {ι : ZMod Φ.labels}

/-- The label of a seat of the certificate's path is that of the scheme. -/
theorem label_cast [NeZero Φ.labels] (η : ZMod Φ.labels) (v : ℕ) (i : ℤ) :
    ((Φ.label η.val v i : ℕ) : ZMod Φ.labels) = (scheme Φ a β ι).label v +
      (scheme Φ a β ι).sign v * η + (i : ZMod Φ.labels) * (scheme Φ a β ι).step := by
  have hm : (0 : ℤ) < Φ.labels := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  unfold Cert11A.Path.label
  have hX := Int.toNat_of_nonneg (Int.emod_nonneg (-(Cert11A.sign v * (v / 2 : ℕ)) * Φ.shift +
    Cert11A.sign v * η.val + i * Φ.step) hm.ne')
  have h₁ := congrArg (Int.cast : ℤ → ZMod Φ.labels) hX
  rw [Int.cast_natCast] at h₁
  rw [h₁, ZMod.intCast_mod]
  simp only [scheme, sign_eq]
  push_cast
  rw [ZMod.natCast_zmod_val]

/-- The scheme's seat is the certificate's seat. -/
theorem seat_eq (v : ℕ) (i : ℤ) (θ : ℝ) :
    (scheme Φ a β ι).seat v i θ = Cert11A.seat a β θ v i := by
  simp only [Scheme.seat, scheme, Cert11A.seat, sign_eq]
  ring

/-- A seat count feasible for the scheme is feasible for the certificate's path on a box
whose hosts hold every limiting member scale. -/
theorem feasible_path [NeZero Φ.labels] (ha : 0 < a) (hβ0 : 0 ≤ β)
    (hpair : 2 * (Φ.cutoff : ℝ) + β < 1 + a)
    (hhost : ∀ χ y, MemberLimit U S Φ.cutoff ι χ y → Φ.InHost B χ.val y)
    {η : ZMod Φ.labels} {θ : ℝ} {c : ℕ → ℕ} (hc : (scheme Φ a β ι).Feasible U S η θ c) :
    Φ.Feasible B a β θ η.val c := by
  obtain ⟨hseat, hpairs⟩ := hc
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · rcases hseat v hv with h0 | ⟨i, hlow, hhigh, hmem⟩
    · exact Or.inl h0
    · refine Or.inr ⟨i, ?_, ?_, fun j hj => ?_⟩
      · rw [← seat_eq (ι := ι)]
        exact hlow
      · rw [← seat_eq (ι := ι)]
        exact hhigh
      · have h := hhost _ _ (hmem j hj)
        rw [← label_cast (a := a) (β := β), ZMod.val_natCast,
          Nat.mod_eq_of_lt] at h
        · rwa [← seat_eq (ι := ι)]
        · unfold Cert11A.Path.label
          have hm : (0 : ℤ) < Φ.labels := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
          have := Int.emod_lt_of_pos (-(Cert11A.sign v * (v / 2 : ℕ)) * Φ.shift +
            Cert11A.sign v * η.val + (i - j) * Φ.step) hm
          omega
  · by_contra hboth
    push Not at hboth
    have hr : ((v, v + 1, if v % 2 = 0 then 0 else β) : ℕ × ℕ × ℝ) ∈
        (scheme Φ a β ι).pairs := mem_pairs.mpr ⟨v, hv, rfl⟩
    have h := hpairs _ hr (Nat.pos_of_ne_zero hboth.1) (Nat.pos_of_ne_zero hboth.2)
    dsimp only [scheme] at h
    have hC : (1 : ℝ) ≤ ((c v + c (v + 1) : ℕ) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ ((c v + c (v + 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ c v + c (v + 1))
      linarith
    have hG : (if v % 2 = 0 then (0 : ℝ) else β) ≤ β := by split_ifs <;> linarith
    have := mul_le_mul_of_nonneg_right hC ha.le
    linarith

/-- A step function of the certificate bounds the scheme's feasible totals. -/
theorem stepBelow_path [NeZero Φ.labels] (ha : 0 < a) (hβ0 : 0 ≤ β)
    (hpair : 2 * (Φ.cutoff : ℝ) + β < 1 + a)
    (hhost : ∀ χ y, MemberLimit U S Φ.cutoff ι χ y → Φ.InHost B χ.val y) {η : ZMod Φ.labels} :
    ∀ {u : ℚ} {segs : List (ℚ × ℕ)}, Φ.StepBelow B a β η.val u segs →
      (scheme Φ a β ι).StepBelow U S η u (segs.map fun s => ((s.1 : ℝ), s.2))
  | u, [], h => by
    show a ≤ a * (u : ℝ)
    rw [show u = 1 from h, Rat.cast_one, mul_one]
  | u, (w, z) :: rest, h => by
    obtain ⟨huw, hmax, hrest⟩ := h
    simp only [List.map_cons, Scheme.StepBelow]
    refine ⟨by exact_mod_cast huw, ?_, stepBelow_path ha hβ0 hpair hhost hrest⟩
    refine Set.finite_empty.subset fun θ ⟨h₁, h₂, c, hc, hz⟩ => ?_
    exact absurd (hmax θ h₁ h₂ c (feasible_path ha hβ0 hpair hhost hc)) (not_le.mpr hz)

private theorem sum_val {m : ℕ} [NeZero m] (f : ℕ → ℝ) :
    ∑ η : ZMod m, f η.val = ∑ k ∈ Finset.range m, f k :=
  Finset.sum_nbij (fun η => η.val) (fun η _ => Finset.mem_range.mpr (ZMod.val_lt η))
    (fun _ _ _ _ h => ZMod.val_injective m h)
    (fun k hk => ⟨(k : ZMod m), Finset.mem_coe.mpr (Finset.mem_univ _),
      ZMod.val_cast_of_lt (Finset.mem_range.mp (Finset.mem_coe.mp hk))⟩)
    fun _ _ => rfl

/-- **The bound of a labeled path.** If `2m` divides the targets, `ι x_n` and `ι β_n` are
eventually the path's labels `e` and `f`, the pair rule forbids two occupied neighbours, and
every limiting member scale lies in the host of its label on a box containing `(a, β)`, then
the box's bound `Path.Below B T` gives `P(σ) < T`. -/
theorem lt_of_below (hP : StandingProfile U S P a) [NeZero Φ.labels]
    (hm : ∀ᶠ n in U, 2 * Φ.labels ∣ n) (hσ : 0 ≤ (Φ.cutoff : ℝ)) (ha : 0 < a)
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) (hβ0 : 0 ≤ β)
    (hpair : 2 * (Φ.cutoff : ℝ) + β < 1 + a) (hι : IsUnit ι)
    (he : ∀ᶠ n in U, ι * (leastPositive (S n) : ZMod Φ.labels) = Φ.step)
    (hf : ∀ᶠ n in U, ι * (((donor (S n) n).sup id : ℕ) : ZMod Φ.labels) = Φ.shift)
    (ha0 : (B.a0 : ℝ) ≤ a) (ha1 : a ≤ B.a1) (hb0 : (B.b0 : ℝ) ≤ β) (hb1 : β ≤ B.b1)
    (hhost : ∀ χ y, MemberLimit U S Φ.cutoff ι χ y → Φ.InHost B χ.val y) {T : ℚ}
    (hbelow : Φ.Below B T) : P Φ.cutoff < T := by
  obtain ⟨segs, hsegs, hsum⟩ := hbelow
  have hR := realized hP hm hσ ha hβ hι he hf
  have hmain := Scheme.size_mul_le hP hR (fun η => (segs η.val).map fun s => ((s.1 : ℝ), s.2))
    fun η => by
      have := stepBelow_path (ι := ι) ha hβ0 hpair hhost
        (hsegs η.val (ZMod.val_lt η) a β ha0 ha1 hb0 hb1)
      rwa [Rat.cast_zero] at this
  have hcast (k : ℕ) := PhasePath.stepSum_map 0 (segs k)
  simp only [Rat.cast_zero] at hcast
  simp only [hcast] at hmain
  have hval := sum_val (m := Φ.labels) fun k => ((Wedge.stepSum 0 (segs k) : ℚ) : ℝ)
  rw [hval] at hmain
  change (Φ.size : ℝ) * P Φ.cutoff ≤ a / Φ.labels * _ at hmain
  have hnonneg : (0 : ℝ) ≤ ∑ k ∈ Finset.range Φ.labels, ((Wedge.stepSum 0 (segs k) : ℚ) : ℝ) :=
    Finset.sum_nonneg fun k hk => by
      exact_mod_cast Cert11A.Path.stepSum_nonneg
        (hsegs k (Finset.mem_range.mp hk) a β ha0 ha1 hb0 hb1)
  have hsum' : (B.a1 : ℝ) * ∑ k ∈ Finset.range Φ.labels, ((Wedge.stepSum 0 (segs k) : ℚ) : ℝ) <
      T * Φ.size * Φ.labels := by
    have := (Rat.cast_lt (K := ℝ)).mpr hsum
    push_cast at this
    exact this
  have hmpos : (0 : ℝ) < Φ.labels := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  set tot := ∑ k ∈ Finset.range Φ.labels, ((Wedge.stepSum 0 (segs k) : ℚ) : ℝ)
  have h₁ : (Φ.size : ℝ) * P Φ.cutoff * Φ.labels ≤ a * tot := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hmpos] at hmain
    linarith
  have h₂ : a * tot ≤ B.a1 * tot := mul_le_mul_of_nonneg_right ha1 hnonneg
  have h₃ : ((Φ.size : ℝ) * Φ.labels) * (P Φ.cutoff - T) < 0 := by nlinarith
  have hN : (0 : ℝ) ≤ (Φ.size : ℝ) * Φ.labels := by positivity
  by_contra hge
  push Not at hge
  nlinarith

end LabeledPath

end Erdos361
